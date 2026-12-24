#!/usr/bin/env python3
"""O'Reilly Media Table of Contents (TOC) Extractor.

=============================================================================
SETUP & INSTALLATION (Run these commands in your terminal before running):
=============================================================================
1. Required Python version:
   Python 3.10 or higher

2. Install required libraries:
   pip install curl_cffi beautifulsoup4 patchright

3. (Optional) Only if Google Chrome is NOT installed on your PC:
   python -m patchright install chromium

=============================================================================
HOW TO RUN:
=============================================================================
- Interactive mode (prompts for book title):
  python oreilly_toc.py

- Pass book title directly:
  python oreilly_toc.py "Fundamentals of Data Engineering"

- Save output to a custom JSON file:
  python oreilly_toc.py "AI Engineering" -o ai_engineering.json

- Show detailed step-by-step logs:
  python oreilly_toc.py "Fluent Python" -v

- Use your main Chrome profile if Akamai blocks your IP (close Chrome first):
  python oreilly_toc.py "Designing Data-Intensive Applications" --use-real-chrome
=============================================================================
"""

from __future__ import annotations

import argparse
import base64
import json
import logging
import os
import random
import re
import sys
import time
import urllib.error
import urllib.request
from dataclasses import asdict, dataclass, field
from difflib import SequenceMatcher
from pathlib import Path
from typing import Any, Iterable
from urllib.parse import parse_qs, quote_plus, unquote, urljoin, urlparse

from bs4 import BeautifulSoup

try:
    from curl_cffi import requests as cffi_requests
except ImportError:
    cffi_requests = None

try:
    from patchright.sync_api import Error as PlaywrightError, Page, sync_playwright
except ImportError:
    from playwright.sync_api import Error as PlaywrightError, Page, sync_playwright

BASE_URL = "https://www.oreilly.com"
LEARNING_API_BASE = "https://learning.oreilly.com"
BOOK_URL_PATTERN = re.compile(
    r"https?://(?:www\.)?oreilly\.com/library/view/([a-zA-Z0-9-]+)/(97[89]\d{10}|\d{10,13})(?:/[^\s\"'<>]*)?",
    re.IGNORECASE,
)
ISBN_PATTERN = re.compile(r"\b(97[89]\d{10})\b")
ROMAN_PART_PATTERN = re.compile(
    r"^(?:part\s+)?[IVXLCDM]{1,7}(?:\.|:|\s+-)\s+\S",
    re.IGNORECASE,
)
DEFAULT_PROFILE_DIR = Path.home() / ".oreilly_stealth_profile"
DEFAULT_OUTPUT_FILE = Path("contents.json")
USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
BLOCK_INDICATORS = (
    "access denied",
    "errors.edgesuite.net",
    "reference #",
    "perimeterx",
)

logger = logging.getLogger(__name__)


class OreillyScraperError(Exception):
    """Base exception for O'Reilly TOC extraction errors."""


class BookNotFoundError(OreillyScraperError):
    """Raised when no matching O'Reilly book URL can be resolved."""


class BotBlockedError(OreillyScraperError):
    """Raised when all extraction tiers are blocked or unavailable."""


class TOCExtractionError(OreillyScraperError):
    """Raised when the TOC container cannot be located or parsed."""


@dataclass(slots=True)
class ChapterItem:
    """Represents a Part (Roman numerals) or Chapter/Appendix and its sub-sections."""

    chapter: str
    url: str
    type: str = "chapter"  # "part" for Roman-numeral Parts, "chapter" for Chapters/Preface/Appendices
    sections: list[str] = field(default_factory=list)


@dataclass(slots=True)
class BookTOC:
    """Structured representation of an extracted O'Reilly book TOC."""

    query: str
    book_title: str
    url: str
    chapters_count: int
    contents: list[ChapterItem]

    def to_dict(self) -> dict[str, Any]:
        """Convert the TOC record to a JSON-serializable dictionary."""
        return {
            "query": self.query,
            "book_title": self.book_title,
            "url": self.url,
            "chapters_count": self.chapters_count,
            "contents": [asdict(item) for item in self.contents],
        }


def is_roman_part(title: str) -> bool:
    """Return True if the heading starts with a Roman numeral Part prefix (e.g., 'I. ...')."""
    return bool(ROMAN_PART_PATTERN.match(title.strip()))


def _slugify(text: str) -> str:
    """Convert a book title into a URL-safe slug."""
    slug = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return slug or "book"


def get_system_chrome_profile_dir() -> Path:
    """Return the default OS Google Chrome User Data directory."""
    if sys.platform.startswith("win"):
        local_app_data = os.environ.get("LOCALAPPDATA")
        if local_app_data:
            return Path(local_app_data) / "Google" / "Chrome" / "User Data"
    elif sys.platform == "darwin":
        return Path.home() / "Library" / "Application Support" / "Google" / "Chrome"
    return Path.home() / ".config" / "google-chrome"


def parse_book_url(raw_url: str) -> tuple[str, str, str] | None:
    """Extract (canonical_url, slug, isbn) from an O'Reilly book URL."""
    match = BOOK_URL_PATTERN.search(raw_url.strip())
    if not match:
        return None
    slug, isbn = match.group(1), match.group(2)
    return f"{BASE_URL}/library/view/{slug}/{isbn}/", slug, isbn


def _tokenize(text: str) -> set[str]:
    """Extract lowercase alphanumeric tokens for title relevance scoring."""
    return {tok for tok in re.findall(r"[a-z0-9]+", text.lower()) if len(tok) > 1}


def _title_similarity(query: str, candidate_title: str) -> float:
    """Compute combined token-overlap and fuzzy sequence similarity score."""
    q_norm = re.sub(r"[^a-z0-9]+", " ", query.lower()).strip()
    c_norm = re.sub(r"[^a-z0-9]+", " ", candidate_title.lower()).strip()
    if not q_norm or not c_norm:
        return 0.0

    q_tokens = _tokenize(q_norm)
    c_tokens = _tokenize(c_norm)
    token_score = (len(q_tokens & c_tokens) / len(q_tokens)) if q_tokens else 0.0
    seq_score = SequenceMatcher(None, q_norm, c_norm).ratio()
    return (0.65 * token_score) + (0.35 * seq_score)


def _decode_redirect_href(href: str) -> list[str]:
    """Extract plain and redirect/base64-encoded target URLs from a search result href."""
    results = [href]
    unquoted = unquote(unquote(href))
    if unquoted != href:
        results.append(unquoted)

    try:
        parsed = urlparse(href)
        params = parse_qs(parsed.query)
        for key in ("uddg", "u", "url", "q"):
            for val in params.get(key, []):
                results.append(unquote(val))
                if key == "u" and val.startswith("a1") and len(val) > 2:
                    b64_part = val[2:]
                    padded = b64_part + "=" * (-len(b64_part) % 4)
                    try:
                        decoded = base64.urlsafe_b64decode(padded).decode(
                            "utf-8", errors="ignore"
                        )
                        if decoded:
                            results.append(decoded)
                    except Exception:
                        pass
    except Exception:
        pass

    return results


def _select_best_book_url(candidates: Iterable[str], book_title: str) -> str:
    """Rank candidate O'Reilly book URLs by relevance to the requested title."""
    unique_urls: list[str] = []
    seen: set[str] = set()
    for candidate in candidates:
        parsed = parse_book_url(candidate)
        if parsed and parsed[0] not in seen:
            seen.add(parsed[0])
            unique_urls.append(parsed[0])

    if not unique_urls:
        return ""

    def score(url: str) -> tuple[float, int]:
        parsed = parse_book_url(url)
        slug = parsed[1].replace("-", " ") if parsed else ""
        return (_title_similarity(book_title, slug), -unique_urls.index(url))

    return max(unique_urls, key=score)


def _http_get_text(
    url: str, headers: dict[str, str] | None = None, timeout: int = 20
) -> tuple[int, str]:
    """Perform an HTTP GET using curl_cffi Chrome impersonation or urllib fallback."""
    req_headers = {
        "User-Agent": USER_AGENT,
        "Accept-Language": "en-US,en;q=0.9",
    }
    if headers:
        req_headers.update(headers)

    if cffi_requests is not None:
        resp = cffi_requests.get(
            url,
            headers=req_headers,
            impersonate="chrome",
            timeout=timeout,
        )
        return resp.status_code, resp.text

    req = urllib.request.Request(url, headers=req_headers)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, resp.read().decode("utf-8", errors="ignore")
    except urllib.error.HTTPError as exc:
        return exc.code, exc.read().decode("utf-8", errors="ignore")


def _is_bot_blocked(text: str, status_code: int | None) -> bool:
    """Check whether an HTTP response indicates an Akamai or PerimeterX block."""
    if status_code == 403:
        return True
    lowered = text.lower()
    return any(indicator in lowered for indicator in BLOCK_INDICATORS)


def _verify_isbn_on_oreilly(isbn: str, timeout: int = 10) -> tuple[str, str] | None:
    """Verify whether an ISBN-13 exists on O'Reilly Learning API and return (title, web_url)."""
    meta_url = f"{LEARNING_API_BASE}/api/v2/epubs/urn:orm:book:{isbn}/"
    try:
        status, body = _http_get_text(
            meta_url,
            headers={"Accept": "application/json"},
            timeout=timeout,
        )
        if status != 200 or _is_bot_blocked(body, status):
            return None
        data = json.loads(body)
        if not isinstance(data, dict):
            return None
        title = str(data.get("title") or "").strip()
        raw_web_url = str(data.get("web_url") or "").strip()
        if raw_web_url:
            full_url = urljoin(BASE_URL, raw_web_url)
            parsed = parse_book_url(full_url)
            if parsed:
                return title, parsed[0]
        if title:
            return title, f"{BASE_URL}/library/view/{_slugify(title)}/{isbn}/"
    except Exception:
        return None
    return None


# ---------------------------------------------------------------------------
# Multi-Source Book & ISBN-13 Resolver (Immune to Search Engine Rate-Limits)
# ---------------------------------------------------------------------------

def _resolve_via_oreilly_catalog_api(
    search_terms: str, timeout: int = 15
) -> tuple[str, str, str] | None:
    """Query O'Reilly Learning's public catalog search API directly."""
    encoded = quote_plus(search_terms)
    endpoints = (
        f"{LEARNING_API_BASE}/api/v2/search/?query={encoded}&formats=book&limit=10",
        f"{LEARNING_API_BASE}/api/v2/search/?query={encoded}&limit=10",
    )
    for endpoint in endpoints:
        try:
            logger.info("Querying O'Reilly Catalog API: %s", endpoint)
            status, body = _http_get_text(
                endpoint,
                headers={"Accept": "application/json"},
                timeout=timeout,
            )
            if status != 200 or _is_bot_blocked(body, status):
                continue
            payload = json.loads(body)
        except Exception as exc:
            logger.debug("O'Reilly catalog search failed (%s): %s", endpoint, exc)
            continue

        results = payload.get("results") if isinstance(payload, dict) else None
        if not isinstance(results, list) or not results:
            continue

        scored_candidates: list[tuple[float, str, str, str]] = []
        for idx, item in enumerate(results):
            if not isinstance(item, dict):
                continue
            title = str(item.get("title") or "").strip()
            raw_url = str(item.get("web_url") or item.get("url") or "").strip()
            isbn_val = str(
                item.get("isbn") or item.get("archive_id") or item.get("identifier") or ""
            ).strip()

            isbn_match = ISBN_PATTERN.search(isbn_val) or ISBN_PATTERN.search(raw_url)
            if not isbn_match:
                continue
            isbn = isbn_match.group(1)

            if raw_url:
                parsed = parse_book_url(urljoin(BASE_URL, raw_url))
                if parsed:
                    canonical_url, slug, _ = parsed
                else:
                    slug = _slugify(title)
                    canonical_url = f"{BASE_URL}/library/view/{slug}/{isbn}/"
            else:
                slug = _slugify(title)
                canonical_url = f"{BASE_URL}/library/view/{slug}/{isbn}/"

            sim = _title_similarity(search_terms, title) - (idx * 0.01)
            scored_candidates.append((sim, canonical_url, slug, isbn))

        if scored_candidates:
            scored_candidates.sort(key=lambda x: x[0], reverse=True)
            _, best_url, best_slug, best_isbn = scored_candidates[0]
            return best_url, best_slug, best_isbn

    return None


def _resolve_via_bibliographic_apis(
    search_terms: str, timeout: int = 15
) -> tuple[str, str, str] | None:
    """Resolve typo-tolerant book title to ISBN-13 via Open Library and Google Books APIs."""
    encoded = quote_plus(search_terms)
    candidate_isbns: list[tuple[float, str, str]] = []
    seen_isbns: set[str] = set()

    # 1. Open Library Search API
    ol_urls = (
        f"https://openlibrary.org/search.json?q={encoded}&publisher=O%27Reilly&limit=8",
        f"https://openlibrary.org/search.json?q={encoded}&limit=8",
    )
    for ol_url in ol_urls:
        try:
            status, body = _http_get_text(
                ol_url, headers={"Accept": "application/json"}, timeout=timeout
            )
            if status != 200:
                continue
            data = json.loads(body)
            docs = data.get("docs") if isinstance(data, dict) else None
            if not isinstance(docs, list):
                continue
            for doc in docs:
                if not isinstance(doc, dict):
                    continue
                title = str(doc.get("title") or "").strip()
                isbns = doc.get("isbn") or []
                if not isinstance(isbns, list):
                    continue
                sim = _title_similarity(search_terms, title)
                for raw_isbn in isbns:
                    m = ISBN_PATTERN.match(str(raw_isbn).strip())
                    if m and m.group(1) not in seen_isbns:
                        seen_isbns.add(m.group(1))
                        candidate_isbns.append((sim, m.group(1), title))
            if candidate_isbns:
                break
        except Exception as exc:
            logger.debug("Open Library search failed: %s", exc)

    # 2. Google Books API (fuzzy spell-correction for typos)
    gb_urls = (
        f"https://www.googleapis.com/books/v1/volumes?q={encoded}+inpublisher:oreilly&maxResults=8",
        f"https://www.googleapis.com/books/v1/volumes?q={encoded}&maxResults=8",
    )
    for gb_url in gb_urls:
        try:
            status, body = _http_get_text(
                gb_url, headers={"Accept": "application/json"}, timeout=timeout
            )
            if status != 200:
                continue
            data = json.loads(body)
            items = data.get("items") if isinstance(data, dict) else None
            if not isinstance(items, list):
                continue
            for item in items:
                vol = item.get("volumeInfo") if isinstance(item, dict) else None
                if not isinstance(vol, dict):
                    continue
                title = str(vol.get("title") or "").strip()
                sim = _title_similarity(search_terms, title)
                for ident in vol.get("industryIdentifiers") or []:
                    if not isinstance(ident, dict):
                        continue
                    m = ISBN_PATTERN.match(str(ident.get("identifier") or "").strip())
                    if m and m.group(1) not in seen_isbns:
                        seen_isbns.add(m.group(1))
                        candidate_isbns.append((sim, m.group(1), title))
            if candidate_isbns:
                break
        except Exception as exc:
            logger.debug("Google Books search failed: %s", exc)

    candidate_isbns.sort(key=lambda x: x[0], reverse=True)
    for _, isbn, fallback_title in candidate_isbns[:10]:
        verified = _verify_isbn_on_oreilly(isbn, timeout=8)
        if verified:
            verified_title, verified_url = verified
            parsed = parse_book_url(verified_url)
            if parsed:
                return parsed
            slug = _slugify(verified_title or fallback_title)
            return f"{BASE_URL}/library/view/{slug}/{isbn}/", slug, isbn

    return None


def _resolve_via_browser_search(
    search_terms: str, profile_dir: Path, timeout_ms: int = 25_000
) -> tuple[str, str, str] | None:
    """Last-resort rendered browser search if APIs and HTTP search engines fail."""
    search_query = quote_plus(f"site:oreilly.com/library/view {search_terms}")
    search_urls = (
        f"https://duckduckgo.com/?q={search_query}",
        f"https://www.bing.com/search?q={search_query}",
        f"https://search.brave.com/search?q={search_query}",
    )
    profile_dir.mkdir(parents=True, exist_ok=True)
    try:
        with sync_playwright() as playwright:
            context = playwright.chromium.launch_persistent_context(
                channel="chrome",
                user_data_dir=str(profile_dir),
                headless=False,
                chromium_sandbox=True,
                viewport={"width": 1280, "height": 820},
            )
            try:
                page = context.pages[0] if context.pages else context.new_page()
                for search_url in search_urls:
                    try:
                        page.goto(search_url, wait_until="domcontentloaded", timeout=timeout_ms)
                        page.wait_for_timeout(2500)
                        hrefs: list[str] = page.eval_on_selector_all(
                            "a[href]", "els => els.map(el => el.href)"
                        )
                        candidates: list[str] = []
                        for href in hrefs:
                            if href:
                                candidates.extend(_decode_redirect_href(href))
                        best_url = _select_best_book_url(candidates, search_terms)
                        if best_url:
                            parsed = parse_book_url(best_url)
                            if parsed:
                                return parsed
                    except PlaywrightError:
                        continue
            finally:
                context.close()
    except Exception as exc:
        logger.debug("Browser search fallback failed: %s", exc)
    return None


def resolve_book_url(
    book_title: str,
    profile_dir: Path = DEFAULT_PROFILE_DIR,
    timeout: int = 18,
) -> tuple[str, str, str]:
    """Resolve (canonical_book_url, slug, isbn) for the given book title, ISBN, or URL."""
    cleaned_input = book_title.strip()
    if not cleaned_input:
        raise BookNotFoundError("Book title cannot be empty.")

    # Direct O'Reilly URL input
    if cleaned_input.startswith(("http://", "https://")):
        parsed = parse_book_url(cleaned_input)
        if not parsed:
            raise BookNotFoundError(
                f"Provided URL does not match O'Reilly's book pattern: {cleaned_input}"
            )
        return parsed

    # Direct 13-digit ISBN input
    isbn_only = ISBN_PATTERN.fullmatch(cleaned_input.replace("-", ""))
    if isbn_only:
        isbn = isbn_only.group(1)
        verified = _verify_isbn_on_oreilly(isbn)
        if verified:
            parsed = parse_book_url(verified[1])
            if parsed:
                return parsed
        return f"{BASE_URL}/library/view/book/{isbn}/", "book", isbn

    search_terms = re.sub(r"[-_]+", " ", cleaned_input).strip()

    # 1. O'Reilly Learning Catalog Search API (fast, immune to search engine rate-limits)
    resolved = _resolve_via_oreilly_catalog_api(search_terms, timeout=timeout)
    if resolved:
        return resolved

    # 2. Typo-tolerant Bibliographic APIs (Open Library + Google Books -> ISBN verification)
    resolved = _resolve_via_bibliographic_apis(search_terms, timeout=timeout)
    if resolved:
        return resolved

    # 3. HTTP Search Engines (Bing / DuckDuckGo / Brave)
    search_query = quote_plus(f"site:oreilly.com/library/view {search_terms}")
    endpoints = (
        f"https://www.bing.com/search?q={search_query}",
        f"https://html.duckduckgo.com/html/?q={search_query}",
        f"https://lite.duckduckgo.com/lite/?q={search_query}",
        f"https://search.brave.com/search?q={search_query}",
    )
    for endpoint in endpoints:
        try:
            logger.info("Searching via: %s", endpoint)
            _, raw_html = _http_get_text(endpoint, timeout=timeout)
            soup = BeautifulSoup(raw_html, "html.parser")
            candidates: list[str] = []
            for a_tag in soup.find_all("a", href=True):
                candidates.extend(_decode_redirect_href(a_tag["href"]))

            decoded_html = unquote(unquote(raw_html))
            candidates.extend(m.group(0) for m in BOOK_URL_PATTERN.finditer(decoded_html))

            best_url = _select_best_book_url(candidates, search_terms)
            if best_url:
                parsed = parse_book_url(best_url)
                if parsed:
                    return parsed
        except Exception as exc:
            logger.debug("Search request failed (%s): %s", endpoint, exc)
            continue

    # 4. Rendered Browser Search Fallback
    resolved = _resolve_via_browser_search(search_terms, profile_dir=profile_dir)
    if resolved:
        return resolved

    raise BookNotFoundError(
        f"Could not locate an O'Reilly Media book URL for '{cleaned_input}'."
    )


# ---------------------------------------------------------------------------
# Tier 1: O'Reilly Learning Public Catalog / EPUB TOC API (by ISBN-13)
# ---------------------------------------------------------------------------

def _collect_descendant_titles(nodes: list[Any]) -> list[str]:
    """Recursively collect all sub-section titles inside a chapter node in order."""
    titles: list[str] = []
    for node in nodes:
        if not isinstance(node, dict):
            continue
        title = str(node.get("title") or node.get("label") or "").strip()
        if title and title not in titles:
            titles.append(title)
        children = node.get("children") or node.get("items") or []
        if isinstance(children, list) and children:
            for sub in _collect_descendant_titles(children):
                if sub not in titles:
                    titles.append(sub)
    return titles


def _parse_api_toc_nodes(nodes: list[dict[str, Any]], book_url: str) -> list[ChapterItem]:
    """Convert O'Reilly API TOC tree into top-level Parts and Chapters.

    Only Roman-numeral Parts (e.g., 'I. Foundation and Building Blocks') expand
    their children into top-level chapters; every chapter keeps all of its
    nested sub-headings inside its own `sections` list.
    """
    items: list[ChapterItem] = []

    for node in nodes:
        if not isinstance(node, dict):
            continue
        title = str(node.get("title") or node.get("label") or "").strip()
        if not title:
            continue
        raw_href = str(node.get("web_url") or node.get("href") or node.get("url") or "")
        node_url = urljoin(BASE_URL, raw_href) if raw_href else book_url
        children = node.get("children") or node.get("items") or []

        if is_roman_part(title) and isinstance(children, list) and children:
            items.append(
                ChapterItem(
                    chapter=title,
                    url=node_url,
                    type="part",
                    sections=[],
                )
            )
            items.extend(_parse_api_toc_nodes(children, book_url))
        else:
            sections = (
                _collect_descendant_titles(children)
                if isinstance(children, list)
                else []
            )
            items.append(
                ChapterItem(
                    chapter=title,
                    url=node_url,
                    type="part" if is_roman_part(title) else "chapter",
                    sections=sections,
                )
            )

    return items


def fetch_toc_from_oreilly_api(
    isbn: str, book_url: str, fallback_title: str, timeout: int = 15
) -> BookTOC | None:
    """Try fetching structured book metadata and full TOC from O'Reilly API endpoints."""
    api_urls = (
        f"{LEARNING_API_BASE}/api/v2/epubs/urn:orm:book:{isbn}/table-of-contents/",
        f"{LEARNING_API_BASE}/api/v2/book/{isbn}/",
        f"{LEARNING_API_BASE}/api/v1/book/{isbn}/toc/",
        f"{LEARNING_API_BASE}/api/v1/book/{isbn}/",
    )
    resolved_title = fallback_title

    try:
        meta_status, meta_body = _http_get_text(
            f"{LEARNING_API_BASE}/api/v2/epubs/urn:orm:book:{isbn}/",
            headers={"Accept": "application/json"},
            timeout=10,
        )
        if meta_status == 200 and not _is_bot_blocked(meta_body, meta_status):
            meta_json = json.loads(meta_body)
            if isinstance(meta_json, dict) and meta_json.get("title"):
                resolved_title = str(meta_json["title"]).strip()
    except Exception:
        pass

    for api_url in api_urls:
        try:
            status, body = _http_get_text(
                api_url,
                headers={"Accept": "application/json"},
                timeout=timeout,
            )
            if status != 200 or _is_bot_blocked(body, status):
                continue
            payload = json.loads(body)
        except Exception as exc:
            logger.debug("O'Reilly API attempt failed (%s): %s", api_url, exc)
            continue

        if isinstance(payload, dict):
            if payload.get("title"):
                resolved_title = str(payload["title"]).strip()
            toc_nodes = (
                payload.get("table_of_contents")
                or payload.get("toc")
                or payload.get("chapters")
                or payload.get("results")
            )
            if isinstance(toc_nodes, list):
                chapters = _parse_api_toc_nodes(toc_nodes, book_url)
                if chapters:
                    logger.info("Extracted TOC via O'Reilly API: %s", api_url)
                    return BookTOC(
                        query=fallback_title,
                        book_title=resolved_title,
                        url=book_url,
                        chapters_count=len(chapters),
                        contents=chapters,
                    )
        elif isinstance(payload, list):
            chapters = _parse_api_toc_nodes(payload, book_url)
            if chapters:
                logger.info("Extracted TOC via O'Reilly TOC list API: %s", api_url)
                return BookTOC(
                    query=fallback_title,
                    book_title=resolved_title,
                    url=book_url,
                    chapters_count=len(chapters),
                    contents=chapters,
                )

    return None


# ---------------------------------------------------------------------------
# Tier 2: Direct HTML Fetch + DOM Parser
# ---------------------------------------------------------------------------

def parse_toc_html(toc_html: str, book_url: str) -> list[ChapterItem]:
    """Parse Parts, Chapters, links, and all sub-sections from O'Reilly's TOC <ul> HTML."""
    soup = BeautifulSoup(toc_html, "html.parser")
    root = soup.find("ul") or soup
    chapters: list[ChapterItem] = []

    for li in root.find_all("li", recursive=False):
        link = li.select_one(":scope > div > h3 a[href]") or li.find("a", href=True)
        if not link:
            continue

        summary_span = link.find(
            "span", class_=re.compile(r"MuiAccordionSummary-content")
        )
        chapter_title = (
            summary_span.get_text(" ", strip=True)
            if summary_span
            else link.get_text(" ", strip=True)
        )
        if not chapter_title:
            continue

        chapter_url = urljoin(BASE_URL, link["href"])
        details_container = li.find(
            "div", class_=re.compile(r"MuiAccordionDetails-root|MuiCollapse-root")
        )
        sections: list[str] = []
        if details_container:
            sub_links = details_container.find_all("a")
            if sub_links:
                for a_el in sub_links:
                    txt = a_el.get_text(" ", strip=True)
                    if txt and txt not in sections:
                        sections.append(txt)
            else:
                for span in details_container.find_all("span"):
                    txt = span.get_text(" ", strip=True)
                    if txt and txt not in sections:
                        sections.append(txt)

        chapters.append(
            ChapterItem(
                chapter=chapter_title,
                url=chapter_url,
                type="part" if is_roman_part(chapter_title) else "chapter",
                sections=sections,
            )
        )

    return chapters


def fetch_toc_direct_http(
    book_url: str, fallback_title: str, timeout: int = 20
) -> BookTOC | None:
    """Attempt direct HTML fetch using Chrome TLS impersonation."""
    try:
        status, html_text = _http_get_text(
            book_url,
            headers={"Referer": f"{BASE_URL}/"},
            timeout=timeout,
        )
    except Exception as exc:
        logger.debug("Direct HTTP fetch failed: %s", exc)
        return None

    if _is_bot_blocked(html_text, status):
        return None

    soup = BeautifulSoup(html_text, "html.parser")
    h1 = soup.find("h1")
    resolved_title = h1.get_text(" ", strip=True) if h1 else fallback_title
    toc_container = soup.find(attrs={"data-testid": "table-of-contents"})
    if not toc_container:
        return None

    chapters = parse_toc_html(str(toc_container), book_url)
    if not chapters:
        return None

    return BookTOC(
        query=fallback_title,
        book_title=resolved_title,
        url=book_url,
        chapters_count=len(chapters),
        contents=chapters,
    )


# ---------------------------------------------------------------------------
# Tier 3: Open Library Bibliographic TOC API (by ISBN-13, Zero CDN Blocking)
# ---------------------------------------------------------------------------

def fetch_toc_from_openlibrary(
    isbn: str, book_url: str, fallback_title: str, timeout: int = 15
) -> BookTOC | None:
    """Fetch structured Table of Contents by ISBN-13 from Open Library's open API."""
    api_url = f"https://openlibrary.org/api/books?bibkeys=ISBN:{isbn}&format=json&jscmd=data"
    try:
        status, body = _http_get_text(
            api_url,
            headers={"Accept": "application/json"},
            timeout=timeout,
        )
        if status != 200:
            return None
        data = json.loads(body)
    except Exception as exc:
        logger.debug("Open Library API failed: %s", exc)
        return None

    record = data.get(f"ISBN:{isbn}")
    if not isinstance(record, dict):
        return None

    resolved_title = str(record.get("title") or fallback_title).strip()
    toc_entries = record.get("table_of_contents")
    if not isinstance(toc_entries, list) or not toc_entries:
        return None

    has_roman_parts = any(
        is_roman_part(
            f"{e.get('label', '')}. {e.get('title', '')}".strip(". ")
            if isinstance(e, dict)
            else ""
        )
        for e in toc_entries
    )

    chapters: list[ChapterItem] = []
    for entry in toc_entries:
        if not isinstance(entry, dict):
            continue
        title = str(entry.get("title") or "").strip()
        label = str(entry.get("label") or "").strip()
        level = int(entry.get("level") or 1)
        if not title:
            continue

        full_heading = (
            f"{label}. {title}" if label and not title.startswith(label) else title
        )

        if has_roman_parts:
            if level == 1 or is_roman_part(full_heading):
                chapters.append(
                    ChapterItem(
                        chapter=full_heading,
                        url=book_url,
                        type="part" if is_roman_part(full_heading) else "chapter",
                        sections=[],
                    )
                )
            elif level == 2:
                chapters.append(
                    ChapterItem(
                        chapter=full_heading,
                        url=book_url,
                        type="chapter",
                        sections=[],
                    )
                )
            elif chapters:
                chapters[-1].sections.append(full_heading)
        else:
            if level >= 2 and chapters:
                chapters[-1].sections.append(full_heading)
            else:
                chapters.append(
                    ChapterItem(
                        chapter=full_heading,
                        url=book_url,
                        type="chapter",
                        sections=[],
                    )
                )

    if not chapters:
        return None

    logger.info("Extracted TOC via Open Library ISBN API.")
    return BookTOC(
        query=fallback_title,
        book_title=resolved_title,
        url=book_url,
        chapters_count=len(chapters),
        contents=chapters,
    )


# ---------------------------------------------------------------------------
# Tier 4: Remote Rendered Markdown Reader Fallback (r.jina.ai)
# ---------------------------------------------------------------------------

def fetch_toc_via_remote_reader(
    book_url: str, fallback_title: str, timeout: int = 25
) -> BookTOC | None:
    """Retrieve rendered page Markdown via r.jina.ai when direct IP access is blocked."""
    reader_url = f"https://r.jina.ai/{book_url}"
    try:
        status, markdown_text = _http_get_text(
            reader_url,
            headers={"Accept": "text/plain,text/markdown,*/*"},
            timeout=timeout,
        )
    except Exception as exc:
        logger.debug("Remote reader fallback failed: %s", exc)
        return None

    if _is_bot_blocked(markdown_text, status):
        return None

    title_match = re.search(r"^Title:\s*(.+)$", markdown_text, re.MULTILINE)
    resolved_title = (
        title_match.group(1).replace(" [Book]", "").strip()
        if title_match
        else fallback_title
    )

    toc_section_match = re.search(
        r"(?:^|\n)(?:#{1,3}\s*Table of contents|Table of contents\s*\n[-=]{3,})\s*\n(.+)",
        markdown_text,
        re.IGNORECASE | re.DOTALL,
    )
    if not toc_section_match:
        return None

    toc_block = toc_section_match.group(1)
    chapters: list[ChapterItem] = []
    link_item_re = re.compile(r"^(\s*)[*-]\s+\[([^\]]+)\]\((https?://[^)]+)\)")

    for line in toc_block.splitlines():
        if line.startswith("#") and chapters:
            break
        m = link_item_re.match(line)
        if not m:
            continue
        indent, label, href = m.group(1), m.group(2).strip(), m.group(3).strip()
        if "/library/view/" not in href:
            continue
        if len(indent) >= 1 and chapters:
            chapters[-1].sections.append(label)
        else:
            chapters.append(
                ChapterItem(
                    chapter=label,
                    url=href,
                    type="part" if is_roman_part(label) else "chapter",
                    sections=[],
                )
            )

    if not chapters:
        return None

    logger.info("Extracted TOC via remote rendered reader.")
    return BookTOC(
        query=fallback_title,
        book_title=resolved_title,
        url=book_url,
        chapters_count=len(chapters),
        contents=chapters,
    )


# ---------------------------------------------------------------------------
# Tier 5: Sandboxed Patchright Browser Fallback (Expands Show More & Accordions)
# ---------------------------------------------------------------------------

def _wait_for_akamai_cookie(context, page: Page, max_wait_sec: float = 10.0) -> bool:
    """Generate natural mouse telemetry and wait until Akamai's _abck cookie verifies (~0~)."""
    deadline = time.monotonic() + max_wait_sec
    while time.monotonic() < deadline:
        try:
            page.mouse.move(random.randint(150, 950), random.randint(150, 650))
        except PlaywrightError:
            pass
        page.wait_for_timeout(800)

        for cookie in context.cookies():
            if cookie.get("name") == "_abck" and "~0~" in cookie.get("value", ""):
                return True
    return False


def _expand_all_toc_items(toc_locator, page: Page, max_show_more: int = 10) -> None:
    """Click 'Show more' and expand every collapsed chapter accordion in the TOC."""
    show_more_pattern = re.compile(r"show more", re.IGNORECASE)
    for _ in range(max_show_more):
        button = toc_locator.locator("button", has_text=show_more_pattern)
        if button.count() == 0:
            break
        try:
            if not button.first.is_visible():
                break
            button.first.evaluate("el => el.click()")
            page.wait_for_timeout(800)
        except PlaywrightError:
            break

    collapsed_toggles = toc_locator.locator('[aria-expanded="false"]')
    count = collapsed_toggles.count()
    for idx in range(count):
        try:
            toggle = collapsed_toggles.nth(idx)
            if toggle.is_visible():
                toggle.evaluate("el => el.click()")
                page.wait_for_timeout(120)
        except PlaywrightError:
            continue

    if count > 0:
        page.wait_for_timeout(600)


def fetch_toc_via_browser(
    book_url: str,
    fallback_title: str,
    profile_dir: Path,
    timeout_ms: int = 35_000,
) -> BookTOC:
    """Open O'Reilly in a sandboxed Chrome profile, expand all items, and extract TOC."""
    profile_dir.mkdir(parents=True, exist_ok=True)

    with sync_playwright() as playwright:
        launch_kwargs: dict[str, Any] = {
            "user_data_dir": str(profile_dir),
            "headless": False,
            "chromium_sandbox": True,
            "viewport": {"width": 1280, "height": 820},
        }
        try:
            context = playwright.chromium.launch_persistent_context(
                channel="chrome",
                **launch_kwargs,
            )
        except PlaywrightError as exc:
            raise OreillyScraperError(
                f"Failed to launch Chrome with profile '{profile_dir}'. "
                "If using --use-real-chrome, close all open Chrome windows first."
            ) from exc

        try:
            page = context.pages[0] if context.pages else context.new_page()

            page.goto(BASE_URL, wait_until="domcontentloaded", timeout=timeout_ms)
            _wait_for_akamai_cookie(context, page, max_wait_sec=8.0)

            response = page.goto(
                book_url,
                referer=f"{BASE_URL}/",
                wait_until="domcontentloaded",
                timeout=timeout_ms,
            )
            status_code = response.status if response else None

            while _is_bot_blocked(page.content(), status_code):
                print(
                    f"\n[!] Akamai CDN blocked your current IP for: {book_url}\n"
                    "    Switch to a Mobile Hotspot or VPN, then press Enter to retry (or Ctrl+C to cancel)..."
                )
                input()
                page.goto(BASE_URL, wait_until="domcontentloaded", timeout=timeout_ms)
                _wait_for_akamai_cookie(context, page, max_wait_sec=8.0)
                response = page.goto(
                    book_url,
                    referer=f"{BASE_URL}/",
                    wait_until="domcontentloaded",
                    timeout=timeout_ms,
                )
                status_code = response.status if response else None

            toc_container = page.locator('[data-testid="table-of-contents"]')
            try:
                toc_container.wait_for(state="visible", timeout=timeout_ms)
            except PlaywrightError as exc:
                raise TOCExtractionError(
                    f"Timed out waiting for Table of Contents on {book_url}."
                ) from exc

            _expand_all_toc_items(toc_container, page)

            heading = page.locator("h1").first
            resolved_title = (
                heading.inner_text().strip()
                if page.locator("h1").count() > 0
                else fallback_title
            )

            toc_list = toc_container.locator("ul").first
            if toc_list.count() == 0:
                raise TOCExtractionError(
                    f"No <ul> list found inside [data-testid='table-of-contents'] on {book_url}."
                )

            ul_html = toc_list.inner_html()
        finally:
            context.close()

    chapters = parse_toc_html(ul_html, book_url)
    if not chapters:
        raise TOCExtractionError(
            f"Table of Contents container was found on {book_url}, but no chapters were extracted."
        )

    return BookTOC(
        query=fallback_title,
        book_title=resolved_title,
        url=book_url,
        chapters_count=len(chapters),
        contents=chapters,
    )


def extract_oreilly_toc(
    book_title: str,
    profile_dir: Path = DEFAULT_PROFILE_DIR,
) -> BookTOC:
    """Resolve an O'Reilly book and extract its complete nested TOC."""
    book_url, _, isbn = resolve_book_url(book_title, profile_dir=profile_dir)
    logger.info("Resolved URL: %s (ISBN: %s)", book_url, isbn)

    # Tier 1: O'Reilly Learning EPUB/Book TOC API by ISBN-13 (includes full nested subsections)
    toc = fetch_toc_from_oreilly_api(isbn, book_url, book_title)
    if toc:
        return toc

    # Tier 2: Direct HTTP fetch with Chrome TLS impersonation
    toc = fetch_toc_direct_http(book_url, book_title)
    if toc:
        return toc

    # Tier 3: Open Library ISBN TOC API
    toc = fetch_toc_from_openlibrary(isbn, book_url, book_title)
    if toc:
        return toc

    # Tier 4: Remote rendered Markdown proxy
    toc = fetch_toc_via_remote_reader(book_url, book_title)
    if toc:
        return toc

    # Tier 5: Local sandboxed browser with full accordion expansion
    return fetch_toc_via_browser(book_url, book_title, profile_dir=profile_dir)


def format_toc_console(toc: BookTOC) -> str:
    """Format the extracted TOC preserving Roman-numeral Parts, Chapters, and Sub-sections."""
    lines: list[str] = []
    for item in toc.contents:
        if item.type == "part":
            lines.append(f"\n[{item.chapter}]")
        else:
            lines.append(f"{item.chapter}")
        for section in item.sections:
            lines.append(f"    - {section}")
    return "\n".join(lines).lstrip()


def save_toc_json(toc: BookTOC, output_path: Path) -> None:
    """Write the extracted TOC data to a UTF-8 JSON file."""
    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(
        json.dumps(toc.to_dict(), ensure_ascii=False, indent=2),
        encoding="utf-8",
    )


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse optional CLI arguments."""
    parser = argparse.ArgumentParser(
        description="Extract the complete Table of Contents for a book on O'Reilly Media."
    )
    parser.add_argument(
        "book_title",
        nargs="?",
        help="Book title or direct O'Reilly book URL. Prompts interactively if omitted.",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT_FILE,
        help=f"Path to save the JSON output (default: {DEFAULT_OUTPUT_FILE}).",
    )
    parser.add_argument(
        "--profile-dir",
        type=Path,
        default=DEFAULT_PROFILE_DIR,
        help=f"Persistent Chrome profile directory (default: {DEFAULT_PROFILE_DIR}).",
    )
    parser.add_argument(
        "--use-real-chrome",
        action="store_true",
        help="Use your main OS Chrome profile (close all open Chrome windows first).",
    )
    parser.add_argument(
        "-v",
        "--verbose",
        action="store_true",
        help="Enable verbose debug logging.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    """CLI entry point."""
    args = parse_args(argv)
    logging.basicConfig(
        level=logging.DEBUG if args.verbose else logging.WARNING,
        format="%(levelname)s: %(message)s",
    )

    book_title = (args.book_title or input("Enter book title: ")).strip()
    if not book_title:
        print("Error: Please enter a valid book title.", file=sys.stderr)
        return 1

    profile_dir = (
        get_system_chrome_profile_dir() if args.use_real_chrome else args.profile_dir
    )

    try:
        toc = extract_oreilly_toc(book_title, profile_dir=profile_dir)
    except OreillyScraperError as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print("\nOperation cancelled by user.", file=sys.stderr)
        return 130

    print(f"\nBook: {toc.book_title}")
    print(f"URL : {toc.url}\n")
    print(format_toc_console(toc))

    if args.output:
        save_toc_json(toc, args.output)
        print(f"\nSaved JSON output to {args.output}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
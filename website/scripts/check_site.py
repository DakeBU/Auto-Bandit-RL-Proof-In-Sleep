#!/usr/bin/env python3
"""Check the generated BanditRLlib site, ABRL mappings, and publication contract."""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
from collections import Counter, defaultdict
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

try:
    from .check_books import check_books
except ImportError:
    from check_books import check_books


SCRIPT_DIR = Path(__file__).resolve().parent
SITE_DIR = SCRIPT_DIR.parent
ROOT = SITE_DIR.parent
DEFAULT_OUTPUT = SITE_DIR / "_site"
PAPER_TITLE = (
    "ABRL: A Target-Faithful Autoformalization Harness and Lean 4 Library "
    "for Bandit and Reinforcement Learning Theory"
)
EXPECTED_AUTHORS = ["Dake Bu", "Ji Cheng", "Bo Xue", "Atsushi Nitanda", "Hau-San Wong", "Qingfu Zhang"]
PRIMARY_TEXTBOOK_TITLE = "Bandit Algorithms"
PRIMARY_TEXTBOOK_URL = "https://tor-lattimore.com/downloads/book/book.pdf"
GITHUB_REPO = "https://github.com/DakeBU/Auto-Bandit-RL-Proof-In-Sleep"
PUBLIC_SITE_URL = "https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep"


def normalized_text_sha256(path: Path) -> str:
    """Hash source text without platform-specific Git line endings."""
    payload = path.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
    return hashlib.sha256(payload).hexdigest()


def expand_graph_edges(shard: dict) -> list[dict]:
    """Decode local positions before comparing endpoints with the full graph."""
    schema = shard.get("schema_version", 1)
    edges = shard.get("edges")
    if type(schema) is not int or schema not in (1, 2) or not isinstance(edges, list):
        raise ValueError("invalid graph slice schema or edges")
    if schema == 1:
        if any(not isinstance(edge, dict) for edge in edges):
            raise ValueError("invalid graph edge")
        return edges
    ids = [node["id"] for node in shard["nodes"]]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate graph slice node")
    result = []
    for row in edges:
        if (not isinstance(row, list) or len(row) != 3
                or any(type(i) is not int or not 0 <= i < len(ids) for i in row[:2])
                or not isinstance(row[2], str) or not row[2]):
            raise ValueError("invalid indexed graph edge")
        result.append({"source": ids[row[0]], "target": ids[row[1]], "relation": row[2]})
    return result


def expand_graph_search_entry(entry: object, schema: int, prefixes: object) -> list:
    """Restore the full node id before duplicate, coverage and shard checks."""
    lengths = (5, 6) if schema == 5 else (6,) if schema == 1 else (4, 6)
    if not isinstance(entry, list) or len(entry) not in lengths or not isinstance(entry[0], str) or not entry[0]:
        raise ValueError("malformed entry")
    if len(entry) == 5:
        index = entry[4]
        if not isinstance(prefixes, list) or type(index) is not int or not 0 <= index < len(prefixes):
            raise ValueError("invalid prefix index")
        prefix = prefixes[index]
        if not isinstance(prefix, str) or not prefix.startswith(("declaration:", "module:")):
            raise ValueError("invalid prefix")
        return [prefix + entry[0], *entry[1:4]]
    return entry


class LinkCollector(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.links: list[tuple[str, str]] = []
        self.ids: set[str] = set()
        self.id_counts: Counter[str] = Counter()
        self.mermaid_count = 0
        self.diagram_region_count = 0
        self.accessible_diagram_region_count = 0
        self.command_block_count = 0
        self.accessible_command_block_count = 0
        self.mathjax_count = 0
        self.source_link_count = 0
        self.source_links: list[str] = []
        self.proof_calls: list[tuple[str, str]] = []
        self.benchmark_source_links: list[dict[str, str]] = []
        self.site_sidebar_count = 0
        self.nav_group_count = 0
        self.nav_group_ids: list[str] = []
        self.side_nav_count = 0
        self.side_nav_toggle_count = 0
        self.book_nav_link_count = 0
        self.book_chapter_card_count = 0
        self.spine_nav_link_count = 0
        self.spine_chapter_card_count = 0
        self.primary_textbook_banner_count = 0
        self.contributor_card_count = 0
        self.theorem_panel_count = 0
        self.math_statement_count = 0
        self.math_scroll_label_count = 0
        self.math_static_focus_count = 0
        self.math_fallback_count = 0
        self.math_fallback_note_count = 0
        self.math_tex_count = 0
        self.teaching_grid_count = 0
        self.lean_code_count = 0
        self.source_guide_count = 0
        self.notation_primer_count = 0
        self.algorithm_flow_count = 0
        self.algorithm_pseudocode_count = 0
        self.proof_bridge_count = 0
        self.worked_example_count = 0
        self.source_extension_count = 0
        self.diagram_scroll_hint_count = 0
        self.table_scroll_hint_count = 0
        self.milestone_evidence_summary_labels: list[str] = []
        self.source_theorem_card_count = 0
        self.source_boundary_count = 0
        self.chapter_compass_count = 0
        self.learning_route_count = 0
        self.wiki_case_count = 0
        self.wiki_family_card_count = 0
        self.wiki_paper_card_count = 0
        self.wiki_source_port_count = 0
        self.wiki_theorem_surface_count = 0
        self.wiki_paper_case_link_count = 0
        self.wiki_literature_badge_count = 0
        self.wiki_source_badge_count = 0
        self.wiki_lean_badge_count = 0
        self.frontier_case_count = 0
        self.frontier_named_leaf_count = 0
        self.snapshot_card_count = 0
        self.canonical_urls: list[str] = []
        self.og_urls: list[str] = []
        self.og_titles: list[str] = []
        self.twitter_titles: list[str] = []
        self.nested_math_errors = 0
        self.math_tex_sources: list[str] = []
        self._stack: list[tuple[str, set[str]]] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = {key: value or "" for key, value in attrs}
        if values.get("id"):
            self.ids.add(values["id"])
            self.id_counts[values["id"]] += 1
        classes = set(values.get("class", "").split())
        if "math-statement" in classes:
            self.math_statement_count += 1
            if values.get("data-scroll-label"):
                self.math_scroll_label_count += 1
            if values.get("tabindex") or values.get("role") == "region":
                self.math_static_focus_count += 1
        if "math-fallback" in classes:
            self.math_fallback_count += 1
        if "math-fallback-note" in classes:
            self.math_fallback_note_count += 1
        if "math-tex" in classes:
            self.math_tex_count += 1
            self.math_tex_sources.append("")
        if "theorem-panel" in classes:
            self.theorem_panel_count += 1
        if "teaching-grid" in classes:
            self.teaching_grid_count += 1
        if "lean-code" in classes:
            self.lean_code_count += 1
        if "source-guide" in classes:
            self.source_guide_count += 1
        if "notation-primer" in classes:
            self.notation_primer_count += 1
        if "algorithm-flow" in classes:
            self.algorithm_flow_count += 1
        if "algorithm-pseudocode" in classes:
            self.algorithm_pseudocode_count += 1
        if "proof-bridge" in classes:
            self.proof_bridge_count += 1
        if "worked-example" in classes:
            self.worked_example_count += 1
        if "source-extension" in classes:
            self.source_extension_count += 1
        if "data-diagram-scroll-hint" in values:
            self.diagram_scroll_hint_count += 1
        if "data-table-scroll-hint" in values:
            self.table_scroll_hint_count += 1
        if "data-milestone-evidence-summary" in values:
            self.milestone_evidence_summary_labels.append(values.get("aria-label", ""))
        if "source-theorem-card" in classes:
            self.source_theorem_card_count += 1
        if "source-boundary" in classes:
            self.source_boundary_count += 1
        if "data-chapter-compass" in values:
            self.chapter_compass_count += 1
        if "data-learning-route" in values:
            self.learning_route_count += 1
        if "wiki-case-card" in classes:
            self.wiki_case_count += 1
        if "wiki-family-card" in classes:
            self.wiki_family_card_count += 1
        if "wiki-paper-card" in classes:
            self.wiki_paper_card_count += 1
        if "wiki-source-port-card" in classes:
            self.wiki_source_port_count += 1
        if "wiki-theorem-surface" in classes:
            self.wiki_theorem_surface_count += 1
        if "wiki-paper-case-link" in classes:
            self.wiki_paper_case_link_count += 1
        if values.get("data-wiki-literature-status"):
            self.wiki_literature_badge_count += 1
        if values.get("data-wiki-source-status"):
            self.wiki_source_badge_count += 1
        if values.get("data-wiki-lean-status"):
            self.wiki_lean_badge_count += 1
        if "frontier-case-card" in classes:
            self.frontier_case_count += 1
        if "frontier-named-leaf" in classes and "data-frontier-leaf" in values:
            self.frontier_named_leaf_count += 1
        if "snapshot-card" in classes:
            self.snapshot_card_count += 1
        if tag == "link" and values.get("rel") == "canonical":
            self.canonical_urls.append(values.get("href", ""))
        if tag == "meta" and values.get("property") == "og:url":
            self.og_urls.append(values.get("content", ""))
        if tag == "meta" and values.get("property") == "og:title":
            self.og_titles.append(values.get("content", ""))
        if tag == "meta" and values.get("name") == "twitter:title":
            self.twitter_titles.append(values.get("content", ""))
        if any("math-statement" in parent_classes for _parent_tag, parent_classes in self._stack):
            if "teaching-grid" in classes or "lean-code" in classes:
                self.nested_math_errors += 1
        if "mermaid" in classes:
            self.mermaid_count += 1
        if "diagram" in classes:
            self.diagram_region_count += 1
            if values.get("tabindex") == "0" and values.get("role") == "region" and values.get("aria-label"):
                self.accessible_diagram_region_count += 1
        if "command-block" in classes:
            self.command_block_count += 1
            if tag == "pre" and values.get("tabindex") == "0" and values.get("role") == "region" and values.get("aria-label"):
                self.accessible_command_block_count += 1
        if "site-sidebar" in classes:
            self.site_sidebar_count += 1
        if "data-nav-group" in values:
            self.nav_group_count += 1
            self.nav_group_ids.append(values["data-nav-group"])
        if "data-page-toc" in values:
            self.side_nav_count += 1
        if "data-toc-toggle" in values:
            self.side_nav_toggle_count += 1
        if "book-nav-link" in classes:
            self.book_nav_link_count += 1
        if "book-chapter-card" in classes:
            self.book_chapter_card_count += 1
        if "spine-nav-link" in classes:
            self.spine_nav_link_count += 1
        if "spine-chapter-card" in classes:
            self.spine_chapter_card_count += 1
        if "primary-textbook-banner" in classes:
            self.primary_textbook_banner_count += 1
        if "contributor-card" in classes:
            self.contributor_card_count += 1
        for attr in ("href", "src"):
            if values.get(attr):
                self.links.append((attr, values[attr]))
        if "vendor/mathjax@3.2.2/tex-mml-chtml.js" in values.get("src", ""):
            self.mathjax_count += 1
        if tag == "a" and (
            ("/blob/" in values.get("href", "") and "/BanditRLProof" in values.get("href", ""))
            or "/source-access/" in values.get("href", "")
        ):
            if any(key.startswith("data-benchmark-") for key in values):
                self.benchmark_source_links.append(values)
            elif 'data-proof-call' in values:
                self.proof_calls.append((values['data-proof-call'], values['href']))
            else:
                self.source_link_count += 1
                self.source_links.append(values["href"])
        if tag not in {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}:
            self._stack.append((tag, classes))

    def handle_endtag(self, tag: str) -> None:
        for index in range(len(self._stack) - 1, -1, -1):
            if self._stack[index][0] == tag:
                del self._stack[index:]
                break

    def handle_data(self, data: str) -> None:
        if self.math_tex_sources and any("math-tex" in classes for _tag, classes in self._stack):
            self.math_tex_sources[-1] += data


def check_graph_exact_statement_payloads(output: Path, shard_paths: list[Path]) -> list[str]:
    errors: list[str] = []
    root = output / "lean-graph"
    try:
        canonical = {node["id"]: node.get("statement", "")
                     for node in json.loads((root / "graph.json").read_text(encoding="utf-8"))["nodes"]}
        references: dict[str, set[str]] = {}
        for path in shard_paths:
            for node in json.loads(path.read_text(encoding="utf-8")).get("nodes", []):
                if "statement_source" not in node:
                    continue
                source = node["statement_source"]
                if (not isinstance(source, str) or
                        not re.fullmatch(r"statements/[0-9a-f]{32}\.json", source) or
                        "statement" in node or not str(node.get("id", "")).startswith("declaration:")):
                    errors.append("Invalid deferred exact statement reference")
                    continue
                references.setdefault(source, set()).add(node["id"])
        actual = {path.relative_to(root).as_posix() for path in (root / "statements").glob("*.json")}
        if actual != set(references):
            errors.append("Exact statement payload files do not match references")
        for source, ids in references.items():
            path = root / source
            if not path.exists():
                continue
            if path.stat().st_size > 1_200_000:
                errors.append("Exact statement payload exceeds 1.2 MB")
            payload = json.loads(path.read_text(encoding="utf-8"))
            if not isinstance(payload, dict):
                raise ValueError("Exact statement payload must be an object")
            statements = payload.get("statements")
            if type(payload.get("schema_version")) is not int or payload["schema_version"] != 1 or not isinstance(statements, dict) or set(statements) != ids:
                errors.append("Exact statement payload declaration IDs do not match references")
                continue
            for node_id, statement in statements.items():
                if (not isinstance(statement, str) or not statement or node_id not in canonical or
                        statement != canonical[node_id]):
                    errors.append("Exact statement payload differs from canonical declaration")
    except (OSError, ValueError, KeyError, TypeError) as error:
        errors.append(f"Invalid exact statement payload: {error}")
    return errors


def parse_pages(output: Path) -> dict[Path, LinkCollector]:
    parsed: dict[Path, LinkCollector] = {}
    for path in sorted(output.rglob("*.html")):
        collector = LinkCollector()
        collector.feed(path.read_text(encoding="utf-8"))
        parsed[path.resolve()] = collector
    return parsed


def is_external(value: str) -> bool:
    split = urlsplit(value)
    return split.scheme in {"http", "https", "mailto", "tel", "data", "javascript"} or value.startswith("//")


def check_proof_calls(calls: list[tuple[str, str]], commit: str) -> list[str]:
    """Check proof-body line links separately from the one header link per declaration."""
    try:
        from .proof_paths import READER_MODULES, STEPS
        from .build_site import scan_module
    except ImportError:
        from proof_paths import READER_MODULES, STEPS
        from build_site import scan_module
    expected = {f'{key}/{p}' for key, s in STEPS.items() for p in s.uses}
    if len(calls) != len(expected) or {key for key, _ in calls} != expected:
        return ['proof-finder: missing, duplicate or unknown call sites']
    declarations = {d['full_name']: d for m in READER_MODULES
                    for d in scan_module(ROOT / 'BanditRLProof' / (m.replace('.', '/') + '.lean'))['declarations']}
    errors = []
    for key, url in calls:
        consumer, premise = key.split('/')
        decl = declarations[STEPS[consumer].full_name]
        prefix = f"{GITHUB_REPO}/blob/{commit}/{decl['file']}#L"
        match = re.fullmatch(re.escape(prefix) + r'([1-9]\d*)', url)
        line = int(match[1]) if match else 0
        lines = (ROOT / decl['file']).read_text(encoding='utf-8').splitlines()
        name = STEPS[premise].name.rsplit('.', 1)[-1]
        if not (decl['line'] < line <= len(lines)
                and all(not s or s[0].isspace() for s in lines[decl['line']:line])
                and re.search(r'\b' + re.escape(name) + r'\b', lines[line - 1].split('--')[0])):
            errors.append('proof-finder: invalid commit, file, theorem or premise at ' + key)
    return errors


def check_internal_links(output: Path, pages: dict[Path, LinkCollector]) -> list[str]:
    errors: list[str] = []
    output_resolved = output.resolve()
    milestone_ids: set[str] = set()
    milestone_data_path = output / "implementation-map" / "milestone-data.json"
    if milestone_data_path.exists():
        milestone_payload = json.loads(milestone_data_path.read_text(encoding="utf-8"))
        milestone_ids = {str(item.get("id", "")) for item in milestone_payload.get("items", [])}
    for page, collector in pages.items():
        for attr, value in collector.links:
            if is_external(value):
                continue
            split = urlsplit(value)
            raw_path = unquote(split.path)
            if not raw_path:
                target = page
            elif raw_path.startswith("/"):
                target = output_resolved / raw_path.lstrip("/")
            else:
                target = (page.parent / raw_path).resolve()
            if target.is_dir():
                target = target / "index.html"
            try:
                target.relative_to(output_resolved)
            except ValueError:
                errors.append(f"{page.relative_to(output)}: {attr} escapes output root: {value}")
                continue
            if not target.exists():
                errors.append(f"{page.relative_to(output)}: missing {attr} target {value}")
                continue
            if split.fragment and target.suffix.lower() == ".html":
                target_collector = pages.get(target.resolve())
                if target_collector is None:
                    errors.append(f"{page.relative_to(output)}: unparsed HTML target {value}")
                elif (
                    unquote(split.fragment) not in target_collector.ids
                    and not (
                        target.resolve()
                        == (output / "implementation-map" / "index.html").resolve()
                        and unquote(split.fragment) in milestone_ids
                    )
                ):
                    errors.append(
                        f"{page.relative_to(output)}: missing anchor #{split.fragment} in {target.relative_to(output)}"
                    )
    return errors


def check_markdown_links(path: Path) -> list[str]:
    errors: list[str] = []
    text = path.read_text(encoding="utf-8")
    for match in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        value = match.group(1).strip()
        if is_external(value) or value.startswith("#"):
            continue
        value = value.split("#", 1)[0]
        if not value:
            continue
        target = (path.parent / value).resolve()
        if not target.exists():
            errors.append(f"{path.relative_to(ROOT)}: missing Markdown target {match.group(1)}")
    return errors


def check_readme_presentation() -> list[str]:
    """Keep the compact, decorated README entry points requested for the project."""
    errors: list[str] = []
    text = (ROOT / "README.md").read_text(encoding="utf-8")
    for line in text.splitlines():
        match = re.match(r"^(#{1,6})\s+(.+)$", line)
        if match and not re.match(r"[^\x00-\x7F]", match.group(2)):
            errors.append(f"README heading lacks a decorative item: {line}")
    collapsed_sections = {
        "## 🌐 BanditRLlib website": "Website features and local build",
        "## 🧪 Live Formalization": "Local experimental workspace and status boundaries",
        "## 🚀 Quick start": "Installation, checks, commands, and repository map",
    }
    for heading, summary in collapsed_sections.items():
        pattern = re.escape(heading) + r"\s+<details>\s+<summary>" + re.escape(summary) + r"</summary>"
        if re.search(pattern, text) is None:
            errors.append(f"README section is not compactly collapsed: {heading}")
    return errors


def expected_canonical_url(output: Path, page: Path) -> str:
    relative = page.relative_to(output).as_posix()
    if relative == "index.html":
        return f"{PUBLIC_SITE_URL}/"
    if relative.endswith("/index.html"):
        return f"{PUBLIC_SITE_URL}/{relative[:-10]}"
    return f"{PUBLIC_SITE_URL}/{relative}"


def check_page_metadata(output: Path, pages: dict[Path, LinkCollector]) -> list[str]:
    errors: list[str] = []
    for page, collector in pages.items():
        expected = expected_canonical_url(output, page)
        if collector.canonical_urls != [expected]:
            errors.append(
                f"{page.relative_to(output)}: canonical URL must be exactly {expected}"
            )
        if collector.og_urls != [expected]:
            errors.append(f"{page.relative_to(output)}: og:url must match its canonical URL")
        if len(collector.og_titles) != 1 or len(collector.twitter_titles) != 1:
            errors.append(f"{page.relative_to(output)}: social title metadata is incomplete")
        elif collector.og_titles != collector.twitter_titles:
            errors.append(f"{page.relative_to(output)}: Open Graph and Twitter titles disagree")
    return errors


def check_current_evidence_surfaces(
    output: Path,
    pages: dict[Path, LinkCollector],
) -> list[str]:
    """Verify that public progress surfaces remain generated from current ledgers."""
    errors: list[str] = []
    ch13_path = output / "textbook-spine" / "chapter-13-basic-ideas" / "index.html"
    if ch13_path.exists():
        ch13_text = ch13_path.read_text(encoding="utf-8")
        for declaration in (
            "BanditRLProof.MOSS.canonicalGapExpectedRegret_le",
            "BanditRLProof.LowerBounds.subgaussianMinimax_sandwich",
            "BanditRLProof.LowerBounds.moss_nearMinimax",
        ):
            if declaration not in ch13_text:
                errors.append(f"Chapter 13 missing compiled MOSS correspondence: {declaration}")
        for stale in (
            "still lacks a compiled MOSS",
            "no expected-regret upper theorem yet",
            "MOSS peeling and regret integration remain open",
        ):
            if stale in ch13_text:
                errors.append(f"Chapter 13 contains stale proof boundary: {stale}")
    ch14_path = output / "textbook-spine" / "chapter-14-information-theory" / "index.html"
    if ch14_path.exists():
        ch14_text = ch14_path.read_text(encoding="utf-8")
        for required in (
            "BanditRLProof.LowerBounds.exists_prefixCode_of_uniquelyDecodable",
            "BanditRLProof.LowerBounds.arithmeticBlockCode_payload_interval",
            "BanditRLProof.LowerBounds.commonDensityOverlap_le_testingError",
            "power-of-two",
            "nonempty",
            "exact-real",
            "finite-alphabet-only",
            "unrounded",
        ):
            if required not in ch14_text:
                errors.append(f"Chapter 14 missing acceptance declaration/qualification: {required}")
        for stale in (
            "Whole-chapter status remains partial pending",
            "Whole-chapter promotion still requires final aggregate",
        ):
            if stale in ch14_text:
                errors.append(f"Chapter 14 contains stale acceptance boundary: {stale}")
    comparison_path = ROOT / "runs" / "harness-comparison" / "latest.json"
    comparison_diagram_path = ROOT / "runs" / "harness-comparison" / "latest.mmd"
    gpt_review_path = ROOT / "runs" / "harness-comparison" / "latest.gpt-review.json"
    gpt_review_diagram_path = ROOT / "runs" / "harness-comparison" / "latest.gpt-review.mmd"
    if not comparison_path.exists():
        return ["missing runs/harness-comparison/latest.json"]
    if not comparison_diagram_path.exists():
        return ["missing runs/harness-comparison/latest.mmd"]
    comparison = json.loads(comparison_path.read_text(encoding="utf-8"))
    if not gpt_review_path.exists() or not gpt_review_diagram_path.exists():
        errors.append("current GPT harness advisory JSON and Mermaid artifacts are required")
        gpt_review = {}
    else:
        gpt_review = json.loads(gpt_review_path.read_text(encoding="utf-8"))
        expected_digest = normalized_text_sha256(comparison_path)
        if gpt_review.get("analysis_sha256") != expected_digest:
            errors.append("GPT harness advisory is stale relative to latest.json")
        review = gpt_review.get("review", {})
        if (
            comparison.get("decision", {}).get("status") == "insufficient-evidence"
            and review.get("recommended_default") != "retain-current-default"
        ):
            errors.append("GPT harness advisory selects a winner without matched evidence")
    decision = comparison.get("decision", {})
    matched_count = len(comparison.get("matched_experiments", []))
    minimum_count = comparison.get("minimum_matched_experiments")
    matching_contract = comparison.get("metric_policy", {}).get(
        "matching_contract", []
    )
    for required in (
        "same frozen route-packet hash",
        "separate reviewer-owned verdict for each execution attempt",
    ):
        if required not in matching_contract:
            errors.append(
                f"harness comparison matching contract is missing {required!r}"
            )

    index_path = (output / "index.html").resolve()
    index_source = index_path.read_text(encoding="utf-8") if index_path.exists() else ""
    index_collector = pages.get(index_path)
    if index_collector is None or index_collector.snapshot_card_count != 4:
        errors.append("homepage must contain exactly four generated current-evidence cards")
    for required in (
        "Current evidence snapshot",
        f"{matched_count}/{minimum_count}",
        str(decision.get("next_experiment_harness", "")),
        "SGB Theorem-2 follow-on",
    ):
        if required not in index_source:
            errors.append(f"homepage current-evidence snapshot is missing {required!r}")
    audience_index = index_source.find('id="three-roles"')
    textbook_index = index_source.find('id="primary-textbook"')
    snapshot_index = index_source.find('id="current-snapshot"')
    if (
        audience_index < 0
        or textbook_index < 0
        or snapshot_index < 0
        or not audience_index < textbook_index < snapshot_index
    ):
        errors.append(
            "homepage must expose audience paths, then the primary textbook, "
            "before the evidence snapshot"
        )

    workflow_path = output / "workflow" / "index.html"
    workflow_source = workflow_path.read_text(encoding="utf-8") if workflow_path.exists() else ""
    for required in (
        'id="comparison-evidence"',
        str(decision.get("status", "")).replace("-", " ").title(),
        f"{matched_count} of {minimum_count} required",
        str(decision.get("recommended_default", "")),
        str(decision.get("next_experiment_harness", "")),
        "hierarchical",
        "master-worker",
        "latest.json",
        "latest.mmd",
        "latest.prompt.md",
        "harness_self_comparison.md",
        "What the harness has actually tried",
        "Observed log coverage",
        "cannot enter the matched table",
        "no matched experiment has entered the comparison table",
        "hashed route packet",
        "reviewer-owned verdict",
        'id="gpt-diagnosis"',
        "GPT diagnosis and candidate internal harness",
        "Hypothesis only · not adopted",
        "Open parsed advisory JSON",
        "model-proposed Mermaid source",
        'id="gpt-harness-diagram"',
    ):
        if required not in workflow_source:
            errors.append(f"workflow comparison ledger is missing {required!r}")

    site_css = (output / "static" / "site.css").read_text(encoding="utf-8")
    for required in (
        ".current-snapshot",
        ".comparison-decision",
        ".harness-attempt-panel",
        ".harness-observed-grid",
        ".gpt-review-grid",
        ".gpt-review-actions",
        ".gpt-harness-diagram",
        ".status.prototype",
        ".declaration-content .lean-code",
        ".code-toolbar",
        ".lean-code.wrap-lines",
        ".lean-code.scroll-lines",
        ".table-scroll-hint",
        ".command-scroll-hint",
        ".command-toolbar",
    ):
        if required not in site_css:
            errors.append(f"site.css is missing evidence/overflow support: {required}")

    website_readme = (SITE_DIR / "README.md").read_text(encoding="utf-8")
    for stale in (
        "visible-marginal/native-prefix identification",
        "native visible law\nremain unproved",
    ):
        if stale in website_readme:
            errors.append(f"website README retains stale SGB boundary: {stale}")
    return errors


def check_diagram_sources() -> list[str]:
    errors: list[str] = []
    allowed_starts = ("flowchart", "graph", "sequenceDiagram", "pie", "classDiagram", "stateDiagram")
    for path in sorted((SITE_DIR / "diagrams").glob("*.mmd")):
        source = path.read_text(encoding="utf-8").strip()
        if not source.startswith(allowed_starts):
            errors.append(f"{path.relative_to(ROOT)}: unrecognized Mermaid diagram start")
        if "{{" in source and path.name != "progress.mmd":
            errors.append(f"{path.relative_to(ROOT)}: unresolved template marker")
    return errors


def check_workflow() -> list[str]:
    path = ROOT / ".github" / "workflows" / "documentation.yml"
    if not path.exists():
        return ["missing .github/workflows/documentation.yml"]
    text = path.read_text(encoding="utf-8")
    required = [
        "python3 tools/bandit.py check",
        "python3 website/scripts/build_site.py",
        "--lean-verified",
        "--public-snapshot-base-url https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep",
        "--expect-public-base-url https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep",
        "python3 website/scripts/check_site.py",
        "actions/configure-pages@",
        "actions/upload-pages-artifact@",
        "actions/deploy-pages@",
        "path: website/_site",
    ]
    errors = [f"documentation workflow missing: {item}" for item in required if item not in text]
    branch_build_guard = 'if [[ "${{ github.ref }}" == "refs/heads/main" ]]'
    branch_publish_guard = (
        "if: github.ref == 'refs/heads/main' && "
        "github.event_name != 'pull_request'"
    )
    if branch_build_guard in text:
        errors.append("documentation workflow must test public source mode on PRs as well as main")
    if text.count(branch_publish_guard) != 2:
        errors.append("documentation workflow must guard upload and deploy to main")
    return errors


def check_ide_server() -> list[str]:
    path = SITE_DIR / "scripts" / "ide_server.py"
    formalizer_path = ROOT / "tools" / "bandit_formalizer.py"
    if not path.exists():
        return ["missing website/scripts/ide_server.py"]
    if not formalizer_path.exists():
        return ["missing tools/bandit_formalizer.py"]
    text = path.read_text(encoding="utf-8") + "\n" + formalizer_path.read_text(encoding="utf-8")
    required = [
        'default="127.0.0.1"',
        '"/api/compile"',
        '"/api/formalize"',
        '"lake", "env", "lean"',
        "TemporaryDirectory",
        "loopback-only",
        "ABRL_FORMALIZER_API_KEY",
    ]
    return [f"IDE server missing safety/compile contract: {item}" for item in required if item not in text]


def check_branding_and_formalizer(output: Path, manifest: dict[str, object]) -> list[str]:
    errors: list[str] = []
    index_path = output / "index.html"
    ide_path = output / "ide" / "index.html"
    combined = "\n".join(
        path.read_text(encoding="utf-8") for path in (index_path, ide_path) if path.exists()
    )
    for required in ("BanditRLlib", PAPER_TITLE, "BanditRLProof"):
        if required not in combined:
            errors.append(f"public identity text missing: {required}")
    if manifest.get("author_count") != len(EXPECTED_AUTHORS):
        errors.append(f"author_count must be {len(EXPECTED_AUTHORS)}")
    contributors = json.loads((SITE_DIR / "content" / "contributors.json").read_text(encoding="utf-8"))
    actual_authors = [entry.get("name") for entry in contributors.get("authors", [])]
    if actual_authors != EXPECTED_AUTHORS:
        errors.append("author order does not match the ABRL paper")
    schema = json.loads((output / "community" / "contribution.schema.json").read_text(encoding="utf-8"))
    properties = schema.get("properties", {})
    lean_properties = properties.get("lean", {}).get("properties", {})
    for field in ("banditrl_reused", "mathlib_candidates", "lml_candidates"):
        if field not in lean_properties:
            errors.append(f"community schema missing formalization field: {field}")
    if "unresolved_proof_obligations" not in properties:
        errors.append("community schema missing formalization field: unresolved_proof_obligations")
    ide_js = (output / "static" / "ide.js").read_text(encoding="utf-8")
    if "ABRL_FORMALIZER_API_KEY" in ide_js or re.search(r"(?:api[_-]?key|authorization)\s*[:=]", ide_js, re.I):
        errors.append("static IDE JavaScript appears to contain a provider credential interface")
    if "data-ide-formalize" not in combined or "data-candidate-obligations" not in combined:
        errors.append("Live Formalization candidate UI is incomplete")
    if "optional model API behind that local service" not in combined:
        errors.append("Live Formalization hero does not state the loopback-only model boundary")
    return errors


def check_community_contract(output: Path, manifest: dict[str, object]) -> list[str]:
    errors: list[str] = []
    schema_path = output / "community" / "contribution.schema.json"
    registry_path = output / "community" / "registry.json"
    validator_path = output / "scripts" / "build_community_registry.py"
    workflow_path = output / ".github" / "workflows" / "community-pages.yml"
    for path in (schema_path, registry_path, validator_path, workflow_path):
        if not path.exists():
            errors.append(f"missing public community artifact: {path.relative_to(output)}")
    if not schema_path.exists() or not registry_path.exists():
        return errors
    try:
        schema = json.loads(schema_path.read_text(encoding="utf-8"))
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as error:
        errors.append(f"invalid community JSON: {error}")
        return errors
    if schema.get("properties", {}).get("schema_version", {}).get("const") != "1.1":
        errors.append("community schema does not declare schema_version 1.1")
    entries = registry.get("entries")
    if not isinstance(entries, list):
        errors.append("community registry entries must be an array")
    elif len(entries) != manifest.get("community_entry_count"):
        errors.append(
            f"community registry count {len(entries)} != manifest community_entry_count "
            f"{manifest.get('community_entry_count')}"
        )
    return errors


def declaration_has_expected_badge(source: str, anchor: str, verified: bool) -> bool:
    """Check this declaration's summary, never a later declaration's badge."""
    summary = re.search(
        rf'<details class="declaration" id="{re.escape(anchor)}">\s*<summary>(.*?)</summary>',
        source, re.DOTALL,
    )
    status, label = ("compiled", "Compiled") if verified else ("source", "Source indexed")
    return bool(summary and f'<span class="status {status}">{label}</span>' in summary.group(1))


def expected_book_chapters(books: list[dict], book_id: str, chapter_slugs: set[str]) -> set[str]:
    book = next(book for book in books if book["id"] == book_id)
    return {ref.removeprefix("teaching:") for ref in book["chapter_refs"]
            if ref.startswith("teaching:") and ref.removeprefix("teaching:") in chapter_slugs}


def expected_navigation_groups(books: list[dict], chapter_slugs: set[str]) -> set[str]:
    groups = {"start", "bench", "books", "bandit-book", "research", "library", "formalize", "community"}
    owners: dict[str, str] = {}
    for book in books:
        if book.get("status") == "source-mapped":
            for ref in book["chapter_refs"]:
                if ref.startswith("teaching:") and ref.removeprefix("teaching:") in chapter_slugs:
                    owners.setdefault(ref, book["id"])
    groups.update(owner + "-book" for owner in set(owners.values()) if owner != "bandit")
    return groups



def check_benchmark_source_bindings(collector, page_path, cores):
    """Frozen QA evidence is not a current-library declaration certificate."""
    rows = collector.benchmark_source_links
    expected = {c['core_id']: c for c in cores if page_path == 'banditrlbench/non-lean/index.html'
                or (page_path == 'banditrlbench/lean/index.html' and c['lean']['reference_status'] != 'planned')}
    if page_path not in ('banditrlbench/non-lean/index.html', 'banditrlbench/lean/index.html'):
        expected = {}
    errors = []
    if sorted(row.get('data-benchmark-core', '') for row in rows) != sorted(expected):
        errors.append(f'{page_path}: missing, duplicate or misplaced frozen benchmark evidence')
    for row in rows:
        core = expected.get(row.get('data-benchmark-core'))
        if core is None:
            continue
        url = f"{GITHUB_REPO}/blob/{core['source_commit']}/{core['source_file']}"
        if (row.get('href') != url or row.get('data-benchmark-contract') != core['contract_hash']
                or row.get('data-benchmark-snapshot') != core['source_commit']):
            errors.append(f"{page_path}: frozen source binding mismatch for {core['core_id']}")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--allow-unverified", action="store_true")
    parser.add_argument(
        "--expect-public-base-url",
        default="",
        help="require exact public-deployment metadata and commit-pinned source links",
    )
    args = parser.parse_args()
    output = args.output.resolve()
    if not output.exists():
        raise SystemExit(f"site output does not exist: {output}")

    errors: list[str] = []
    home = (output / "index.html").read_text(encoding="utf-8")
    for marker in ("BanditRLlib · BanditRLBench", 'id="library-and-benchmark"',
                   'href="banditrlbench/index.html"',
                   'href="banditrlbench/non-lean/index.html"',
                   'href="banditrlbench/lean/index.html"'):
        if marker not in home:
            errors.append(f"homepage benchmark entry missing: {marker}")
    for route in ("banditrlbench/index.html", "banditrlbench/non-lean/index.html",
                  "banditrlbench/lean/index.html"):
        if not (output / route).is_file():
            errors.append(f"benchmark reader missing: {route}")
    from colt_frontier import PAGE, load as load_colt, packet as colt_packet
    atlas = output / PAGE
    if not atlas.exists() or 'href="banditrlwiki/colt/index.html">COLT problem atlas</a>' not in home:
        errors.append("Missing COLT atlas or homepage entry")
    else:
        records = load_colt()
        page = atlas.read_text(encoding="utf-8")
        for problem in records["problems"]:
            key = problem["id"]
            task = atlas.with_name(key + ".json")
            if (page.count(f'id="{key}"') != 1 or f'href="{key}.json"' not in page
                    or not task.is_file() or json.loads(task.read_text(encoding="utf-8")) != colt_packet(records, key)):
                errors.append(f"Missing or stale COLT problem or packet {key}")
    manifest_path = output / "site-manifest.json"
    if not manifest_path.exists():
        errors.append("missing site-manifest.json")
        manifest = {}
    else:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not args.allow_unverified and not manifest.get("lean_verified"):
        errors.append("site was not built with --lean-verified")
    expected_public_base_url = args.expect_public_base_url.rstrip("/")
    if expected_public_base_url:
        if manifest.get("public_snapshot") is not True:
            errors.append("site manifest is not marked as a public snapshot")
        if manifest.get("public_base_url") != expected_public_base_url:
            errors.append(
                "site manifest public_base_url differs from --expect-public-base-url"
            )
        if manifest.get("source_dirty") is not False:
            errors.append("public snapshot must be built from a clean source tree")
        if re.fullmatch(r"[0-9a-f]{40}", str(manifest.get("source_commit", ""))) is None:
            errors.append("public snapshot source_commit is not a full Git commit")

    pages = parse_pages(output)
    errors.extend(check_internal_links(output, pages))
    errors.extend(check_books(output))
    errors.extend(check_page_metadata(output, pages))
    errors.extend(check_markdown_links(ROOT / "README.md"))
    errors.extend(check_markdown_links(SITE_DIR / "README.md"))
    errors.extend(check_readme_presentation())
    errors.extend(check_diagram_sources())
    errors.extend(check_workflow())
    errors.extend(check_ide_server())
    errors.extend(check_community_contract(output, manifest))
    errors.extend(check_branding_and_formalizer(output, manifest))
    errors.extend(check_current_evidence_surfaces(output, pages))

    expected_pages = {
        output / "index.html",
        output / "implementation-map" / "index.html",
        output / "declarations" / "index.html",
        output / "ide" / "index.html",
        output / "community" / "index.html",
        output / "contributors" / "index.html",
        output / "installation" / "index.html",
        output / "learning" / "index.html",
        output / "textbook-spine" / "index.html",
        output / "roadmap" / "index.html",
        output / "lean-graph" / "index.html",
        output / "banditrlwiki" / "index.html",
        output / "banditrlwiki" / "frontier" / "index.html",
        output / "banditrlwiki" / "papers" / "index.html",
        output / "banditrlwiki" / "progress" / "index.html",
        output / "proof-graph-laboratory" / "index.html",
        output / "workflow" / "index.html",
        output / "attribution" / "index.html",
        output / "source-access" / "index.html",
    }
    for expected in expected_pages:
        if not expected.exists():
            errors.append(f"missing required page: {expected.relative_to(output)}")

    roadmap_path = output / "roadmap" / "index.html"
    if roadmap_path.exists():
        roadmap_source = roadmap_path.read_text(encoding="utf-8")
        if roadmap_source.count('class="roadmap-focus-card"') != 6:
            errors.append("roadmap/index.html: expected six compact current-frontier cards")
        if roadmap_source.count('class="roadmap-route-notes"') != 6:
            errors.append("roadmap/index.html: every current-frontier card must collapse its full route narrative")
        if roadmap_source.count('class="roadmap-evidence-link"') != 6:
            errors.append("roadmap/index.html: every current-frontier card must link to canonical evidence")
        if 'class="status-ledger"' in roadmap_source:
            errors.append("roadmap/index.html: must not duplicate the complete milestone ledger")
        if '<details class="inventory-disclosure" open' in roadmap_source:
            errors.append("roadmap/index.html: historical route registry must be collapsed initially")
        if f"Search all {manifest.get('milestone_count')} milestones" not in roadmap_source:
            errors.append("roadmap/index.html: missing the canonical Implementation Map handoff")

    implementation_path = output / "implementation-map" / "index.html"
    if implementation_path.exists():
        implementation_source = implementation_path.read_text(encoding="utf-8")
        if '<details class="inventory-disclosure dependency-disclosure" open' in implementation_source:
            errors.append("implementation-map/index.html: dependency atlas must be collapsed initially")
        if "Open six editable theorem-dependency maps" not in implementation_source:
            errors.append("implementation-map/index.html: missing the progressive dependency-atlas disclosure")

    catalog_path = output / "declarations" / "index.html"
    if catalog_path.exists():
        catalog_source = catalog_path.read_text(encoding="utf-8")
        if catalog_source.find('id="filters"') > catalog_source.find('id="catalog-map"'):
            errors.append("declarations/index.html: search controls must precede the explanatory diagram")
        if 'data-catalog-page-size="20"' not in catalog_source:
            errors.append("declarations/index.html: missing the generated 20-row catalog page-size contract")
        for label in ("Declaration", "Kind", "Chapter", "Module", "Status", "Source"):
            if f'data-label="{label}"' not in catalog_source:
                errors.append(f"declarations/index.html: mobile catalog cards lack {label!r} labels")

    proof_lab_path = output / "proof-graph-laboratory" / "index.html"
    if proof_lab_path.exists():
        proof_lab = proof_lab_path.read_text(encoding="utf-8")
        required_boundaries = [
            "environment-extracted",
            "not a kernel trace or an elaborator trace",
            "Static GitHub Pages does not load a Lean environment",
            "Raw new-node count is excluded",
            "Merely restating a Tsallis-INF derivation does not qualify",
            "LB(s) &lt;= OPT_remaining(s)",
            "Chapters 13–17",
        ]
        for boundary in required_boundaries:
            if boundary not in proof_lab:
                errors.append(f"proof-graph-laboratory/index.html: missing evidence boundary {boundary!r}")
        if manifest.get("proof_graph_root_count") != 3:
            errors.append("site manifest must record exactly three frozen proof-graph benchmark roots")
        if manifest.get("cng_candidate_status") != "partial":
            errors.append("site manifest must keep the CNG candidate status partial")
        if manifest.get("cng_structural_discovery_established") is not False:
            errors.append("site manifest must not claim CNG structural discovery")

    lean_graph_path = output / "lean-graph" / "index.html"
    lean_graph_data_path = output / "lean-graph" / "graph.json"
    lean_graph_overview_path = output / "lean-graph" / "overview.json"
    lean_graph_search_path = output / "lean-graph" / "search-index.json"
    lean_graph_views_path = output / "lean-graph" / "views"
    lean_graph_modules_path = output / "lean-graph" / "modules"
    lean_graph_script_path = output / "static" / "lean-graph.js"
    for required_path in (
        lean_graph_data_path,
        lean_graph_overview_path,
        lean_graph_search_path,
        lean_graph_views_path / "book.json",
        lean_graph_views_path / "spine.json",
        lean_graph_views_path / "milestones.json",
        lean_graph_script_path,
    ):
        if not required_path.exists():
            errors.append(f"missing Lean Graph artifact: {required_path.relative_to(output)}")
    search_node_ids: set[str] = set()
    search_fields: dict[str, tuple[str, str]] = {}
    if lean_graph_path.exists():
        lean_graph_html = lean_graph_path.read_text(encoding="utf-8")
        for required_text in (
            "Underlying Lean Graph of BanditRLlib",
            "progressive disclosure",
            "not a kernel trace",
            "Whole-chapter status and individual compiled declarations remain separate",
            "Choose a readable branch first",
            "Open interactive canvas",
            "JavaScript is optional for reading",
            "never fetched automatically",
            "Auto-Sampling-Theory-In-Sleep/lean-foundations.html",
        ):
            if required_text not in lean_graph_html:
                errors.append(f"lean-graph/index.html: missing graph boundary {required_text!r}")
        if 'data-graph-overview-source="overview.json"' not in lean_graph_html:
            errors.append("lean-graph/index.html: missing the lightweight overview graph source")
        if 'data-graph-search-source="search-index.json"' not in lean_graph_html:
            errors.append("lean-graph/index.html: missing the compact search-index source")
        if 'data-graph-source="graph.json"' in lean_graph_html:
            errors.append("lean-graph/index.html: full graph must not be an automatic browser source")
        for required_source in (
            'data-graph-view-source="views/book.json"',
            'data-graph-view-source="views/spine.json"',
            'data-graph-view-source="views/milestones.json"',
        ):
            if required_source not in lean_graph_html:
                errors.append(f"lean-graph/index.html: missing sliced view source {required_source}")
    if lean_graph_script_path.exists():
        lean_graph_script = lean_graph_script_path.read_text(encoding="utf-8")
        for required_script in (
            "loadGraphSlice",
            "ensureSearchData",
            "graphSearchSource",
            "graphViewSource",
        ):
            if required_script not in lean_graph_script:
                errors.append(f"static/lean-graph.js: missing sliced-loading support {required_script}")
        if "dataset.graphSource" in lean_graph_script:
            errors.append("static/lean-graph.js must not fetch the full graph automatically")
    if lean_graph_overview_path.exists():
        try:
            lean_graph_overview = json.loads(lean_graph_overview_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as error:
            errors.append(f"lean-graph/overview.json: invalid JSON: {error}")
            lean_graph_overview = {}
        overview_nodes = lean_graph_overview.get("nodes", [])
        overview_ids = {node.get("id") for node in overview_nodes if isinstance(node, dict)}
        expected_overview_ids = {
            "library:banditrl",
            "group:book-map",
            "group:textbook-spine",
            "group:milestones",
            "group:proof-laboratory",
        }
        if overview_ids != expected_overview_ids:
            errors.append("lean-graph/overview.json: expected exactly the five initial overview nodes")
        if lean_graph_overview_path.stat().st_size >= 500_000:
            errors.append("lean-graph/overview.json: initial graph payload must remain below 500 KB")
        for edge in lean_graph_overview.get("edges", []):
            if edge.get("source") not in overview_ids or edge.get("target") not in overview_ids:
                errors.append("lean-graph/overview.json: edge references a deferred node")
                break
    graph_shard_paths = [lean_graph_overview_path]
    graph_shard_paths.extend(sorted((output / "lean-graph" / "scopes").rglob("*.json")))
    if lean_graph_views_path.exists():
        graph_shard_paths.extend(sorted(lean_graph_views_path.glob("*.json")))
    if lean_graph_modules_path.exists():
        graph_shard_paths.extend(sorted(lean_graph_modules_path.glob("*.json")))
    graph_shard_paths = [path for path in graph_shard_paths if path.exists()]
    if manifest.get("lean_graph_shard_count") != len(graph_shard_paths):
        errors.append("manifest lean_graph_shard_count does not match generated graph slices")
    actual_max_shard_bytes = max((path.stat().st_size for path in graph_shard_paths), default=0)
    if actual_max_shard_bytes > 1_200_000:
        errors.append("Lean Graph branch slices must remain at or below 1.2 MB uncompressed")
    if manifest.get("lean_graph_max_shard_bytes") != actual_max_shard_bytes:
        errors.append("manifest lean_graph_max_shard_bytes does not match generated graph slices")
    graph_shard_node_ids = {}
    indexed_views = {}
    for shard_path in graph_shard_paths:
        try:
            shard = json.loads(shard_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as error:
            errors.append(f"{shard_path.relative_to(output)}: invalid JSON: {error}")
            continue
        shard_node_ids = {
            node.get("id") for node in shard.get("nodes", []) if isinstance(node, dict)
        }
        graph_shard_node_ids[shard_path.relative_to(output / "lean-graph").as_posix()] = shard_node_ids
        for view, view_ids in shard.get("views", {}).items():
            if not set(view_ids).issubset(shard_node_ids):
                errors.append(
                    f"{shard_path.relative_to(output)}: view {view} references a missing node"
                )
        try:
            shard_edges = expand_graph_edges(shard)
        except (KeyError, TypeError, ValueError) as exc:
            errors.append(f"{shard_path.relative_to(output)}: {exc}")
            continue
        if shard.get("schema_version") == 2:
            indexed_views[shard_path] = (shard_node_ids, shard_edges)
        for edge in shard_edges:
            if edge.get("source") not in shard_node_ids or edge.get("target") not in shard_node_ids:
                errors.append(f"{shard_path.relative_to(output)}: edge references a missing node")
                break
    errors.extend(check_graph_exact_statement_payloads(output, graph_shard_paths))
    if lean_graph_search_path.exists():
        try:
            lean_graph_search = json.loads(lean_graph_search_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as error:
            errors.append(f"lean-graph/search-index.json: invalid JSON: {error}")
            lean_graph_search = {}
        if lean_graph_search_path.stat().st_size > 1_500_000:
            errors.append("lean-graph/search-index.json must remain below 1.5 MB uncompressed")
        if manifest.get("lean_graph_search_index_bytes") != lean_graph_search_path.stat().st_size:
            errors.append("manifest lean_graph_search_index_bytes does not match search-index.json")
        search_shards = lean_graph_search.get("shards", [])
        for shard in search_shards:
            if not (output / "lean-graph" / shard).exists():
                errors.append(f"lean-graph/search-index.json references missing shard {shard}")
        search_schema = lean_graph_search.get("schema_version", 1)
        if search_schema not in (1, 2, 3, 4, 5):
            errors.append("lean-graph/search-index.json has an unsupported schema version")
        search_prefixes = lean_graph_search.get("prefixes", [])
        search_statuses = lean_graph_search.get("statuses", [])
        if search_schema in (3, 4, 5) and (not isinstance(search_statuses, list) or not search_statuses
                                   or not all(isinstance(status, str) and status for status in search_statuses)):
            errors.append("lean-graph/search-index.json has an invalid status dictionary")
            search_statuses = []
        search_kinds = lean_graph_search.get("kinds", [])
        if search_schema in (4, 5) and (not isinstance(search_kinds, list) or not search_kinds
                                   or not all(isinstance(kind, str) and kind for kind in search_kinds)):
            errors.append("lean-graph/search-index.json has an invalid kind dictionary")
            search_kinds = []
        for raw_entry in lean_graph_search.get("entries", []):
            try:
                entry = expand_graph_search_entry(raw_entry, search_schema, search_prefixes)
            except ValueError as error:
                errors.append(f"lean-graph/search-index.json contains an invalid entry ({error})")
                break
            if len(entry) == 4 and not str(entry[0]).startswith(("declaration:", "module:")):
                errors.append("lean-graph/search-index.json omits a non-derived node label")
                break
            if search_schema in (3, 4, 5) and (type(entry[2]) is not int or not 0 <= entry[2] < len(search_statuses)):
                errors.append("lean-graph/search-index.json contains an invalid status index")
                break
            if search_schema in (4, 5) and (type(entry[1]) is not int or not 0 <= entry[1] < len(search_kinds)):
                errors.append("lean-graph/search-index.json contains an invalid kind index")
                break
            if not isinstance(entry[0], str) or entry[0] in search_node_ids:
                errors.append("lean-graph/search-index.json contains an invalid or duplicate node id")
                break
            search_fields[entry[0]] = (
                search_kinds[entry[1]] if search_schema in (4, 5) else entry[1],
                search_statuses[entry[2]] if search_schema in (3, 4, 5) else entry[2],
            )
            search_node_ids.add(entry[0])
            if type(entry[3]) is not int or not 0 <= entry[3] < len(search_shards):
                errors.append("lean-graph/search-index.json contains an invalid shard index")
                break
            indexed_shard = search_shards[entry[3]]
            if entry[0] not in graph_shard_node_ids.get(indexed_shard, set()):
                errors.append(
                    "lean-graph/search-index.json maps "
                    f"{entry[0]} to a shard that does not contain the node"
                )
                break
    if lean_graph_data_path.exists():
        try:
            lean_graph = json.loads(lean_graph_data_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as error:
            errors.append(f"lean-graph/graph.json: invalid JSON: {error}")
            lean_graph = {}
        graph_nodes = lean_graph.get("nodes", [])
        graph_edges = lean_graph.get("edges", [])
        for path, (members, decoded) in indexed_views.items():
            expected = [edge for edge in graph_edges
                        if edge["source"] in members and edge["target"] in members]
            if decoded != expected:
                errors.append(f"{path.relative_to(output)}: edges differ from full graph")
        graph_node_ids = [node.get("id") for node in graph_nodes if isinstance(node, dict)]
        graph_node_id_set = set(graph_node_ids)
        if len(graph_node_ids) != len(graph_node_id_set):
            errors.append("lean-graph/graph.json: duplicate node ids")
        if search_node_ids != graph_node_id_set:
            errors.append("lean-graph/search-index.json does not cover the full graph node set")
        for node in graph_nodes:
            if isinstance(node, dict) and search_fields.get(node.get("id")) != (node.get("kind"), node.get("status")):
                errors.append(f"lean-graph/search-index.json metadata differs for {node.get('id')}")
                break
        if lean_graph.get("root") not in graph_node_id_set:
            errors.append("lean-graph/graph.json: root does not name a graph node")
        for required_node in (
            "library:banditrl",
            "group:book-map",
            "group:textbook-spine",
            "group:milestones",
            "group:proof-laboratory",
        ):
            if required_node not in graph_node_id_set:
                errors.append(f"lean-graph/graph.json: missing required node {required_node}")
        for edge in graph_edges:
            if edge.get("source") not in graph_node_id_set or edge.get("target") not in graph_node_id_set:
                errors.append("lean-graph/graph.json: edge references a missing node")
                break
        if manifest.get("lean_graph_node_count") != len(graph_nodes):
            errors.append("manifest lean_graph_node_count does not match lean-graph/graph.json")
        if manifest.get("lean_graph_edge_count") != len(graph_edges):
            errors.append("manifest lean_graph_edge_count does not match lean-graph/graph.json")
        declaration_node_count = sum(
            1 for node in graph_nodes if isinstance(node, dict) and node.get("kind") in {
                "definition", "abbreviation", "structure", "typeclass", "inductive type",
                "theorem", "lemma", "axiom", "opaque declaration"
            }
        )
        if declaration_node_count != manifest.get("declaration_count"):
            errors.append("Lean Graph declaration nodes do not match the generated declaration inventory")

    wiki_source_path = SITE_DIR / "content" / "banditrlwiki.json"
    wiki_script_path = output / "static" / "banditrlwiki.js"
    if not wiki_source_path.exists():
        errors.append("missing website/content/banditrlwiki.json")
        wiki = {"families": [], "cases": []}
    else:
        wiki = json.loads(wiki_source_path.read_text(encoding="utf-8"))
    milestone_source = json.loads(
        (SITE_DIR / "content" / "results.json").read_text(encoding="utf-8")
    )
    milestone_by_id = {
        milestone.get("id"): milestone for milestone in milestone_source.get("results", [])
    }
    if not wiki_script_path.exists():
        errors.append("missing generated BanditRLwiki interaction script")
    wiki_families = wiki.get("families", [])
    wiki_cases = wiki.get("cases", [])
    wiki_active_source_audits = wiki.get("active_source_audits", [])
    family_ids = [family.get("id") for family in wiki_families]
    case_ids = [case.get("id") for case in wiki_cases]
    if len(family_ids) != len(set(family_ids)):
        errors.append("BanditRLwiki family ids are not unique")
    if len(case_ids) != len(set(case_ids)):
        errors.append("BanditRLwiki case ids are not unique")
    if manifest.get("banditrlwiki_family_count") != len(wiki_families):
        errors.append("manifest BanditRLwiki family count does not match source data")
    if manifest.get("banditrlwiki_case_count") != len(wiki_cases):
        errors.append("manifest BanditRLwiki case count does not match source data")
    if manifest.get("banditrlwiki_active_source_audit_count") != len(wiki_active_source_audits):
        errors.append("manifest BanditRLwiki active-source-audit count does not match source data")
    active_source_audit_ids = [audit.get("id") for audit in wiki_active_source_audits]
    if len(active_source_audit_ids) != len(set(active_source_audit_ids)):
        errors.append("BanditRLwiki active source-audit ids are not unique")
    for audit in wiki_active_source_audits:
        required = (
            "id", "title", "paper_title", "authors", "year", "url", "milestone_id", "lean_status",
            "compiled_declaration_count", "scope", "boundary", "representative_declarations",
        )
        if not all(audit.get(key) for key in required):
            errors.append(f"BanditRLwiki active source audit {audit.get('id')} is incomplete")
        if audit.get("lean_status") != "partial":
            errors.append(f"BanditRLwiki active source audit {audit.get('id')} must remain partial")
        if not isinstance(audit.get("compiled_declaration_count"), int) or audit.get("compiled_declaration_count", 0) <= 0:
            errors.append(f"BanditRLwiki active source audit {audit.get('id')} has an invalid declaration count")
        milestone_ids = [audit.get("milestone_id")]
        if audit.get("follow_on_milestone_id"):
            milestone_ids.append(audit["follow_on_milestone_id"])
        milestones = [milestone_by_id.get(milestone_id) for milestone_id in milestone_ids]
        missing_milestones = [
            milestone_id
            for milestone_id, milestone in zip(milestone_ids, milestones)
            if milestone is None
        ]
        if missing_milestones:
            errors.append(
                f"BanditRLwiki active source audit {audit.get('id')} names missing milestones "
                f"{missing_milestones}"
            )
        else:
            milestone_declarations: set[str] = set()
            for milestone in milestones:
                milestone_declarations.update(milestone.get("declarations", []))
                if milestone.get("status") != audit.get("lean_status"):
                    errors.append(
                        f"BanditRLwiki active source audit {audit.get('id')} status drifts from "
                        f"milestone {milestone.get('id')}"
                    )
            if len(milestone_declarations) != audit.get("compiled_declaration_count"):
                errors.append(
                    f"BanditRLwiki active source audit {audit.get('id')} declaration count drifts "
                    "from its milestone set"
                )
            if not set(audit.get("representative_declarations", [])).issubset(milestone_declarations):
                errors.append(
                    f"BanditRLwiki active source audit {audit.get('id')} cites a declaration "
                    "outside its milestone set"
                )
        if "not" not in audit.get("boundary", "").lower() and "remain" not in audit.get("boundary", "").lower():
            errors.append(f"BanditRLwiki active source audit {audit.get('id')} does not state its nonclaim")
        if "�" in json.dumps(audit, ensure_ascii=False):
            errors.append(f"BanditRLwiki active source audit {audit.get('id')} contains a Unicode replacement character")
    literature_status_counts = Counter(
        case.get("comparison", {}).get("status") for case in wiki_cases
    )
    lean_status_counts = Counter(case.get("lean", {}).get("status") for case in wiki_cases)
    if manifest.get("banditrlwiki_literature_status_counts") != dict(sorted(literature_status_counts.items())):
        errors.append("manifest BanditRLwiki literature-status ledger does not match source data")
    if manifest.get("banditrlwiki_lean_status_counts") != dict(sorted(lean_status_counts.items())):
        errors.append("manifest BanditRLwiki Lean-status ledger does not match source data")
    literature_open_cases = [
        case for case in wiki_cases if case.get("frontier", {}).get("literature_open")
    ]
    formalization_open_cases = [
        case for case in wiki_cases if case.get("frontier", {}).get("formalization_open")
    ]
    formalization_leaf_ids = [
        leaf_id
        for case in formalization_open_cases
        for leaf_id in case.get("frontier", {}).get("leaf_ids", [])
    ]
    source_audit_cases = [
        case for case in wiki_cases
        if case.get("comparison", {}).get("status") == "source-audit-pending"
    ]
    paper_urls: set[str] = set()
    paper_case_pairs: set[tuple[str, str]] = set()
    paper_titles_by_url: dict[str, str] = {}
    theorem_surface_count = 0
    for case in wiki_cases:
        for side in ("upper", "lower"):
            for record in case.get(side, []):
                theorem_surface_count += 1
                url = record.get("url", "")
                paper_urls.add(url)
                paper_case_pairs.add((url, case.get("id", "")))
                required = ("paper_title", "result_title", "url", "theorem", "math", "plain")
                if not all(record.get(key) for key in required):
                    errors.append(
                        f"BanditRLwiki case {case.get('id')} has an incomplete {side} theorem surface"
                    )
                if "title" in record:
                    errors.append(
                        f"BanditRLwiki case {case.get('id')} does not separate paper_title/result_title"
                    )
                paper_title = record.get("paper_title", "")
                known_title = paper_titles_by_url.setdefault(url, paper_title)
                if known_title != paper_title:
                    errors.append(f"BanditRLwiki source {url} has inconsistent paper titles")
                if case.get("source_status") == "exact-source-theorem" and not re.search(
                    r"\b(?:Theorem|Lemma|Corollary)\s+[0-9]", record.get("theorem", "")
                ):
                    errors.append(
                        f"BanditRLwiki exact-source case {case.get('id')} lacks a numbered theorem locator"
                    )
    if manifest.get("banditrlwiki_literature_open_count") != len(literature_open_cases):
        errors.append("manifest BanditRLwiki literature-open count does not match source data")
    if manifest.get("banditrlwiki_formalization_open_case_count") != len(formalization_open_cases):
        errors.append("manifest BanditRLwiki formalization-open case count does not match source data")
    if manifest.get("banditrlwiki_formalization_leaf_count") != len(formalization_leaf_ids):
        errors.append("manifest BanditRLwiki named-leaf count does not match source data")
    if manifest.get("banditrlwiki_paper_count") != len(paper_urls):
        errors.append("manifest BanditRLwiki paper count does not match unique primary URLs")
    if manifest.get("banditrlwiki_theorem_surface_count") != theorem_surface_count:
        errors.append("manifest BanditRLwiki theorem-surface count does not match source data")
    if manifest.get("banditrlwiki_paper_case_link_count") != len(paper_case_pairs):
        errors.append("manifest BanditRLwiki paper/case link count does not match source data")
    if len(formalization_leaf_ids) != len(set(formalization_leaf_ids)):
        errors.append("BanditRLwiki named frontier leaf ids are not unique")
    for case in wiki_cases:
        literature_status = case.get("comparison", {}).get("status")
        lean_status = case.get("lean", {}).get("status")
        if literature_status == "literature-open" and not case.get("frontier", {}).get("literature_open"):
            errors.append(f"BanditRLwiki case {case.get('id')} merges literature-open with another status")
        if literature_status == "source-audit-pending" and case.get("frontier", {}).get("literature_open"):
            errors.append(f"BanditRLwiki case {case.get('id')} treats a pending audit as literature-open")
        if lean_status == "compiled" and not case.get("lean", {}).get("declarations"):
            errors.append(f"BanditRLwiki case {case.get('id')} marks Lean compiled without declarations")
        if case.get("frontier", {}).get("formalization_open") and not case.get("frontier", {}).get("leaf_ids"):
            errors.append(f"BanditRLwiki case {case.get('id')} is open without named frontier leaves")
        for leaf_id in case.get("frontier", {}).get("leaf_ids", []):
            if not re.fullmatch(r"[A-Z0-9][A-Z0-9-]*", leaf_id):
                errors.append(f"BanditRLwiki case {case.get('id')} has malformed leaf id {leaf_id}")
        if "�" in json.dumps(case, ensure_ascii=False):
            errors.append(f"BanditRLwiki case {case.get('id')} contains a Unicode replacement character")
    wiki_index_path = output / "banditrlwiki" / "index.html"
    wiki_frontier_path = output / "banditrlwiki" / "frontier" / "index.html"
    research_projects = wiki.get("active_research_projects", [])
    topics_index_path = output / "banditrlwiki" / "frontier-topics" / "index.html"
    for research_page in (wiki_index_path, wiki_frontier_path, topics_index_path):
        if not research_page.exists():
            if research_projects and research_page == topics_index_path:
                errors.append("missing generated BanditRLwiki Frontier topics interface")
            continue  # Existing page-presence gate reports missing pages.
        research_source = research_page.read_text(encoding="utf-8")
        if research_source.count("data-wiki-research-project") != len(research_projects):
            errors.append(f"{research_page}: research launch count differs from canonical data")
        for project in research_projects:
            if project.get("status") != "research-started" or not project.get("boundary"):
                errors.append("research launch must expose started status and unproved boundary")
    for project in research_projects:
        topic_path = output / project["topic_path"]
        if not topic_path.exists():
            errors.append("missing generated research topic progress page")
            continue
        topic_source = topic_path.read_text(encoding="utf-8")
        if re.search(r"[\u4e00-\u9fff]", topic_source):
            errors.append("research topic publication must be English")
        topic_collector = pages.get(topic_path.resolve())
        hrefs = {value for attr, value in topic_collector.links if attr == "href"} if topic_collector else set()
        for key in ("checkpoint_url", "handoff_url", "quantum_url", "tracking_url"):
            if project[key] not in hrefs:
                errors.append(f"{topic_path}: missing research {key}")
        for row in project["progress"]:
            for key in ("milestone", "status", "boundary"):
                if html.escape(row[key]) not in topic_source:
                    errors.append(f"{topic_path}: missing explicit progress {key}")
    wiki_papers_path = output / "banditrlwiki" / "papers" / "index.html"
    wiki_index_collector = pages.get(wiki_index_path.resolve())
    if wiki_index_collector:
        if wiki_index_collector.wiki_case_count != len(wiki_cases):
            errors.append("BanditRLwiki overview case-card count does not match source data")
        if wiki_index_collector.wiki_family_card_count != len(wiki_families):
            errors.append("BanditRLwiki overview family-card count does not match source data")
        if wiki_index_collector.wiki_source_port_count != len(wiki_active_source_audits):
            errors.append("BanditRLwiki overview active-source-port count does not match source data")
        for label, count in (
            ("literature", wiki_index_collector.wiki_literature_badge_count),
            ("source", wiki_index_collector.wiki_source_badge_count),
            ("Lean", wiki_index_collector.wiki_lean_badge_count),
        ):
            if count != len(wiki_cases):
                errors.append(
                    f"BanditRLwiki overview has {count} {label} badges for {len(wiki_cases)} cases"
                )
        wiki_index_source = wiki_index_path.read_text(encoding="utf-8")
        for boundary in (
            "Read three statuses, never one blended badge",
            "Open does not mean missing from this list.",
            "Published optimality, theorem-level source audit, and local Lean compilation",
        ):
            if boundary not in wiki_index_source:
                errors.append(f"BanditRLwiki overview is missing status boundary {boundary!r}")
    if wiki_frontier_path.exists():
        frontier_source = wiki_frontier_path.read_text(encoding="utf-8")
        for boundary in (
            "A mathematical literature gap is not the same as a missing source audit",
            "They are not labeled literature-open.",
            "The mathematics may already be known",
            "remain outside the minimax ledger",
        ):
            if boundary not in frontier_source:
                errors.append(f"BanditRLwiki frontier is missing status boundary {boundary!r}")
        literature_section = frontier_source.split(
            '<section id="literature-frontier">', 1
        )[-1].split('<section id="source-audit-queue">', 1)[0]
        source_queue_section = frontier_source.split(
            '<section id="source-audit-queue">', 1
        )[-1].split('<section id="formalization-frontier">', 1)[0]
        for case in source_audit_cases:
            if case["id"] in literature_section:
                errors.append(f"pending source audit {case['id']} appears in literature-open section")
            if case["id"] not in source_queue_section:
                errors.append(f"pending source audit {case['id']} is absent from source-audit queue")
        frontier_collector = pages.get(wiki_frontier_path.resolve())
        expected_frontier_cards = (
            len(literature_open_cases) + len(source_audit_cases) + len(formalization_open_cases)
        )
        if frontier_collector:
            if frontier_collector.frontier_case_count != expected_frontier_cards:
                errors.append("BanditRLwiki frontier case-card count does not match independent ledgers")
            if frontier_collector.frontier_named_leaf_count != len(formalization_leaf_ids):
                errors.append("BanditRLwiki rendered named-leaf count does not match source data")
            if frontier_collector.wiki_source_port_count != len(wiki_active_source_audits):
                errors.append("BanditRLwiki frontier active-source-port count does not match source data")
            for leaf_id in formalization_leaf_ids:
                if f"leaf-{leaf_id.lower()}" not in frontier_collector.ids:
                    errors.append(f"BanditRLwiki frontier is missing named leaf anchor {leaf_id}")
        if "static/banditrlwiki.js?v=" not in frontier_source:
            errors.append("BanditRLwiki frontier is missing hash-reveal interaction script")
    if wiki_papers_path.exists():
        paper_collector = pages.get(wiki_papers_path.resolve())
        if paper_collector:
            if paper_collector.wiki_paper_card_count != manifest.get("banditrlwiki_paper_count"):
                errors.append("BanditRLwiki paper-card count does not match manifest")
            if paper_collector.wiki_theorem_surface_count != theorem_surface_count:
                errors.append("BanditRLwiki paper index drops or duplicates theorem surfaces")
            if paper_collector.wiki_paper_case_link_count != len(paper_case_pairs):
                errors.append("BanditRLwiki paper index duplicates or drops paper/case links")
        paper_source = wiki_papers_path.read_text(encoding="utf-8")
        for case in wiki_cases:
            if case["id"] not in paper_source:
                errors.append(f"BanditRLwiki paper index does not link back to case {case['id']}")
    setting_pages = list((output / "banditrlwiki" / "settings").glob("*/index.html"))
    case_pages = list((output / "banditrlwiki" / "cases").glob("*/index.html"))
    if len(setting_pages) != len(wiki_families):
        errors.append("BanditRLwiki setting-page count does not match source data")
    if len(case_pages) != len(wiki_cases):
        errors.append("BanditRLwiki case-page count does not match source data")
    for wiki_page in list((output / "banditrlwiki").rglob("*.html")):
        collector = pages.get(wiki_page.resolve())
        if collector is None:
            continue
        relative = wiki_page.relative_to(output)
        duplicate_ids = [value for value, count in collector.id_counts.items() if count > 1]
        if duplicate_ids:
            errors.append(f"{relative}: duplicate HTML ids {duplicate_ids}")
        if collector.math_statement_count != collector.math_fallback_count or collector.math_statement_count != collector.math_tex_count:
            errors.append(f"{relative}: every Wiki formula needs one fallback and one MathJax source")
        if "�" in wiki_page.read_text(encoding="utf-8"):
            errors.append(f"{relative}: contains a Unicode replacement character")
    attribution_path = output / "attribution" / "index.html"
    if attribution_path.exists():
        attribution_source = attribution_path.read_text(encoding="utf-8")
        for boundary in (
            "example-cases/samplewiki.html",
            "example-cases/samplewiki/frontier.html",
            "did not expose a repository license file",
            "No Samplinglib source file, graph or theorem data",
        ):
            if boundary not in attribution_source:
                errors.append(f"attribution/index.html: missing Samplinglib boundary {boundary!r}")

    chapter_source = json.loads(
        (SITE_DIR / "content" / "chapters.json").read_text(encoding="utf-8")
    )["chapters"]
    expected_chapter_count = len(chapter_source)
    readings_source = json.loads(
        (SITE_DIR / "content" / "readings.json").read_text(encoding="utf-8")
    ).get("readings", [])
    chapter_slugs = {chapter.get("slug") for chapter in chapter_source}
    reading_slugs = {reading.get("slug") for reading in readings_source}
    if reading_slugs != chapter_slugs:
        errors.append("readings.json must contain exactly one crosswalk for every Book Map chapter")
    for reading in readings_source:
        teaching_route = reading.get("teaching_route")
        if (
            not isinstance(teaching_route, list)
            or not 1 <= len(teaching_route) <= 7
            or any(not isinstance(name, str) or not name.strip() for name in teaching_route)
            or len(teaching_route) != len(set(teaching_route))
        ):
            errors.append(
                f"readings.json: {reading.get('slug')} needs one to seven unique teaching-route declarations"
            )
        notation = reading.get("notation")
        if not isinstance(notation, list) or not 3 <= len(notation) <= 4:
            errors.append(
                f"readings.json: {reading.get('slug')} needs three or four notation-primer entries"
            )
            continue
        if any(
            not isinstance(item, dict) or not str(item.get("term", "")).strip()
            or not str(item.get("meaning", "")).strip()
            for item in notation
        ):
            errors.append(f"readings.json: {reading.get('slug')} has an incomplete notation entry")
        worked_example = reading.get("worked_example")
        if worked_example:
            steps = worked_example.get("steps")
            if (
                not all(str(worked_example.get(key, "")).strip() for key in ("title", "intro", "takeaway", "boundary"))
                or not isinstance(steps, list)
                or not 3 <= len(steps) <= 9
                or any(
                    not isinstance(step, dict)
                    or not all(str(step.get(key, "")).strip() for key in ("title", "detail", "math", "fallback"))
                    for step in steps
                )
            ):
                errors.append(f"readings.json: {reading.get('slug')} has an incomplete worked example")
    textbook_spine = json.loads(
        (SITE_DIR / "content" / "textbook_spine.json").read_text(encoding="utf-8")
    )
    expected_spine_count = len(textbook_spine["chapters"])
    if manifest.get("textbook_spine_chapter_count") != expected_spine_count:
        errors.append("manifest textbook_spine_chapter_count does not match textbook_spine.json")
    if not (output / "static" / "favicon.svg").exists():
        errors.append("missing generated SVG favicon")
    books_config = json.loads((SITE_DIR / "content" / "books.json").read_text(encoding="utf-8"))
    chapter_slugs = {chapter["slug"] for chapter in json.loads(
        (SITE_DIR / "content" / "chapters.json").read_text(encoding="utf-8"))["chapters"]}
    expected_nav_groups = expected_navigation_groups(books_config["books"], chapter_slugs)
    expected_bandit_chapter_count = len(expected_book_chapters(books_config["books"], "bandit", chapter_slugs))
    for page, collector in pages.items():
        page_source = page.read_text(encoding="utf-8")
        if 'rel="icon"' not in page_source:
            errors.append(f"{page.relative_to(output)}: missing favicon link")
        for mojibake in ("�", "Ã", "Â", "â€", " â ", "ï»¿", "ᵓ"):
            if mojibake in page_source:
                errors.append(f"{page.relative_to(output)}: contains likely mojibake marker {mojibake!r}")
        if (collector.nav_group_count != len(expected_nav_groups)
                or set(collector.nav_group_ids) != expected_nav_groups):
            errors.append(
                f"{page.relative_to(output)}: expected navigation groups {sorted(expected_nav_groups)}, "
                f"found {collector.nav_group_ids}"
            )
        if 'aria-keyshortcuts="/"' not in page_source:
            errors.append(f"{page.relative_to(output)}: global search is missing its keyboard shortcut")
        if 'data-nav-group-active="false" open' in page_source:
            errors.append(f"{page.relative_to(output)}: inactive sidebar groups must default to collapsed")
        if collector.side_nav_count != collector.side_nav_toggle_count:
            errors.append(f"{page.relative_to(output)}: page TOC is missing its accessible mobile toggle")
        if collector.math_statement_count != collector.math_fallback_note_count:
            errors.append(
                f"{page.relative_to(output)}: every mathematical statement needs one renderer-failure note"
            )
        if collector.math_statement_count != collector.math_scroll_label_count:
            errors.append(
                f"{page.relative_to(output)}: every mathematical statement needs a contextual scroll label"
            )
        if collector.math_static_focus_count:
            errors.append(
                f"{page.relative_to(output)}: mathematical statements must become keyboard-scroll regions only when they overflow"
            )
        if collector.site_sidebar_count != 1:
            errors.append(
                f"{page.relative_to(output)}: expected one site sidebar, found {collector.site_sidebar_count}"
            )
        if collector.book_nav_link_count != expected_chapter_count:
            errors.append(
                f"{page.relative_to(output)}: book navigation has {collector.book_nav_link_count} chapter links, "
                f"expected {expected_chapter_count}"
            )
        if collector.spine_nav_link_count != expected_spine_count:
            errors.append(
                f"{page.relative_to(output)}: textbook spine navigation has "
                f"{collector.spine_nav_link_count} chapter links, expected {expected_spine_count}"
            )

    for relative in (Path("index.html"), Path("learning/index.html")):
        collector = pages.get((output / relative).resolve())
        if collector and collector.book_chapter_card_count != expected_bandit_chapter_count:
            errors.append(
                f"{relative}: book map has {collector.book_chapter_card_count} chapter cards, "
                f"expected {expected_bandit_chapter_count} for the Bandit Book"
            )
        if collector and collector.primary_textbook_banner_count != 1:
            errors.append(
                f"{relative}: expected one prominent primary-textbook banner, "
                f"found {collector.primary_textbook_banner_count}"
            )
        page_source = (output / relative).read_text(encoding="utf-8")
        textbook_metadata = (
            PRIMARY_TEXTBOOK_TITLE,
            PRIMARY_TEXTBOOK_URL,
            "Cambridge University Press, 2020",
            "10.1017/9781108571401",
        )
        if any(item not in page_source for item in textbook_metadata):
            errors.append(f"{relative}: primary textbook identity, edition, DOI, or free-edition link is missing")
        coverage_expectations = (
            'class="textbook-coverage"',
            "10 source-mapped routes",
            "9 canonical cores compiled",
            f"{sum(chapter.get('status') == 'compiled' for chapter in textbook_spine['chapters'])} of {len(textbook_spine['chapters'])} chapter contracts compiled",
            "Required scope only, not every exercise. Ch.17 uses explicitly corrected source statements.",
            "Not claimed complete",
        )
        for expectation in coverage_expectations:
            if expectation not in page_source:
                errors.append(f"{relative}: textbook coverage ledger is missing {expectation!r}")
        if collector and collector.spine_chapter_card_count != expected_spine_count:
            errors.append(
                f"{relative}: textbook spine has {collector.spine_chapter_card_count} chapter cards, "
                f"expected {expected_spine_count}"
            )
        if collector and collector.learning_route_count != 5:
            errors.append(
                f"{relative}: expected five mathematical learning routes, found {collector.learning_route_count}"
            )

    command_block_expectations = {
        Path("index.html"): 2,
        Path("installation/index.html"): 3,
    }
    for relative, expected in command_block_expectations.items():
        collector = pages.get((output / relative).resolve())
        if collector and collector.command_block_count != expected:
            errors.append(
                f"{relative}: found {collector.command_block_count} command blocks, expected {expected}"
            )
        if collector and collector.accessible_command_block_count != collector.command_block_count:
            errors.append(f"{relative}: every command block must be a labelled keyboard-scroll region")

    implementation_page = pages.get((output / "implementation-map" / "index.html").resolve())
    if implementation_page:
        labels = implementation_page.milestone_evidence_summary_labels
        if not labels or any(not label for label in labels) or len(set(labels)) != len(labels):
            errors.append(
                "implementation-map/index.html: visible milestone evidence summaries need distinct accessible names"
            )

    contributor_page = pages.get((output / "contributors" / "index.html").resolve())
    expected_contributors = manifest.get("contributor_count", 0)
    if contributor_page and contributor_page.contributor_card_count != expected_contributors + 1:
        errors.append(
            f"contributors/index.html: found {contributor_page.contributor_card_count} contributor cards, "
            f"expected {expected_contributors} contributors plus one invitation card"
        )

    module_pages = list((output / "modules").glob("*/index.html"))
    chapter_pages = list((output / "chapters").glob("*/index.html"))
    spine_pages = list((output / "textbook-spine").glob("*/index.html"))
    if len(module_pages) != manifest.get("module_count"):
        errors.append(
            f"module-page count {len(module_pages)} != manifest module_count {manifest.get('module_count')}"
        )
    for module_page in module_pages:
        module_html = module_page.read_text(encoding="utf-8")
        title_start = module_html.find('<h1 class="page-title identifier-title">')
        title_end = module_html.find("</h1>", title_start)
        if title_start < 0 or title_end < 0 or "<wbr>" not in module_html[title_start:title_end]:
            errors.append(f"{module_page.relative_to(output)}: module title lacks identifier wrap points")
        lede_match = re.search(r'<p class="lede">(.*?)</p>', module_html, re.DOTALL)
        if lede_match and (lede_match.group(1).lstrip().startswith("#") or "`" in lede_match.group(1)):
            errors.append(f"{module_page.relative_to(output)}: module lede leaks Markdown syntax")
    if len(chapter_pages) != expected_chapter_count:
        errors.append("chapter-page count does not match chapters.json")
    if len(spine_pages) != expected_spine_count:
        errors.append("textbook-spine chapter-page count does not match textbook_spine.json")
    chapter_source_theorems = 0
    chapter_source_boundaries = 0
    algorithm_pseudocode_chapters = {
        "online-foundations",
        "online-osd",
        "online-guessing-osd",
        "online-osd-policy",
        "online-linearization",
        "online-optimal-step",
        "online-unit-scaling",
        "etc",
        "ucb",
        "oful",
        "thompson",
        "exp3",
        "tsallis",
        "finite-horizon-rl",
        "frontier",
    }
    worked_example_chapters = chapter_slugs
    readings_by_slug = {reading.get("slug"): reading for reading in readings_source}
    for chapter_slug in worked_example_chapters:
        if not readings_by_slug.get(chapter_slug, {}).get("worked_example"):
            errors.append(f"readings.json: {chapter_slug} requires a worked example")
    for chapter_page in chapter_pages:
        collector = pages.get(chapter_page.resolve())
        if collector is None:
            continue
        relative = chapter_page.relative_to(output)
        page_source = chapter_page.read_text(encoding="utf-8")
        chapter_slug = chapter_page.parent.name
        teaching_route = readings_by_slug.get(chapter_slug, {}).get("teaching_route", [])
        visible_source = page_source.split(
            '<details class="inventory-disclosure teaching-disclosure">', 1
        )[0]
        visible_panel_count = visible_source.count('<article class="theorem-panel')
        if visible_panel_count != len(teaching_route):
            errors.append(
                f"{relative}: visible theorem panels {visible_panel_count} != teaching route {len(teaching_route)}"
            )
        if page_source.count('class="chapter-pager chapter-pager-primary"') != 1:
            errors.append(f"{relative}: expected one primary Book Map sequence pager")
        if page_source.count('class="chapter-pager chapter-pager-secondary"') != 1:
            errors.append(f"{relative}: expected one secondary Book Map sequence pager")
        if page_source.count('aria-label="Continue after the teaching route"') != 1:
            errors.append(f"{relative}: primary chapter navigation lacks its teaching-route label")
        if page_source.count('aria-label="Chapter navigation at end"') != 1:
            errors.append(f"{relative}: secondary chapter navigation lacks its end-of-page label")
        if page_source.count('class="chapter-ledger-disclosure"') != 1:
            errors.append(f"{relative}: expected one progressive chapter status ledger")
        if collector.chapter_compass_count != 1:
            errors.append(f"{relative}: expected one source-and-Lean chapter compass")
        if page_source.count('class="chapter-scope-note"') != 1 or "How to read the status" not in page_source:
            errors.append(f"{relative}: chapter status needs one canonical-route scope explanation")
        if collector.source_guide_count != 1:
            errors.append(f"{relative}: expected one textbook source guide")
        if collector.notation_primer_count != 1:
            errors.append(f"{relative}: expected one notation primer")
        if collector.source_theorem_card_count < 1 and collector.source_boundary_count != 1:
            errors.append(f"{relative}: expected at least one source theorem or one explicit source boundary")
        if collector.source_theorem_card_count and collector.source_boundary_count:
            errors.append(f"{relative}: source theorem cards and a no-theorem boundary cannot coexist")
        if page_source.count('class="source-theorem-contract"') != collector.source_theorem_card_count:
            errors.append(f"{relative}: every source theorem needs one complete source contract")
        page_reading = readings_by_slug.get(chapter_slug, {})
        page_theorems = ([page_reading["source_theorem"]] if page_reading.get("source_theorem") else []) + page_reading.get("source_theorems", [])
        provenances = [item.get("statement_provenance", "source-restatement") for item in page_theorems]
        if any(value not in ("source-restatement", "derived-instantiation", "derived-support") for value in provenances):
            errors.append(f"{relative}: unknown source statement provenance")
        original_count = provenances.count("source-restatement")
        context_count = len(provenances) - original_count
        if (len(provenances) != collector.source_theorem_card_count
                or page_source.count("Original at ") != original_count
                or page_source.count("Source context at ") != context_count):
            errors.append(f"{relative}: every statement needs a page-specific link matching its source provenance")
        if page_source.count("#page=") < collector.source_theorem_card_count + 1:
            errors.append(f"{relative}: source guide links are not page-specific")
        if collector.algorithm_flow_count != 1:
            errors.append(f"{relative}: expected one algorithm or proof flow")
        expected_pseudocode = 1 if chapter_slug in algorithm_pseudocode_chapters else 0
        if collector.algorithm_pseudocode_count != expected_pseudocode:
            errors.append(
                f"{relative}: found {collector.algorithm_pseudocode_count} explicit pseudocode blocks, "
                f"expected {expected_pseudocode}"
            )
        if page_source.count('id="algorithm-pseudocode"') != expected_pseudocode:
            errors.append(f"{relative}: explicit pseudocode needs one stable deep-link target")
        expected_proof_bridge = 1 if readings_by_slug.get(chapter_slug, {}).get("proof_bridge") else 0
        if collector.proof_bridge_count != expected_proof_bridge:
            errors.append(
                f"{relative}: found {collector.proof_bridge_count} proof bridges, "
                f"expected {expected_proof_bridge}"
            )
        if page_source.count('id="proof-bridge"') != expected_proof_bridge:
            errors.append(f"{relative}: proof bridge needs one stable deep-link target")
        expected_worked_example = 1 if readings_by_slug.get(chapter_slug, {}).get("worked_example") else 0
        if collector.worked_example_count != expected_worked_example:
            errors.append(
                f"{relative}: found {collector.worked_example_count} worked examples, "
                f"expected {expected_worked_example}"
            )
        if page_source.count('id="worked-example"') != expected_worked_example:
            errors.append(f"{relative}: worked example needs one stable deep-link target")
        if chapter_slug == "foundations":
            if collector.source_extension_count != 1:
                errors.append(f"{relative}: expected one collapsed advanced source extension")
            if '<details class="source-extension" open' in page_source:
                errors.append(f"{relative}: advanced source extension must be collapsed initially")
            if "Advanced lower-bound extension" not in page_source:
                errors.append(f"{relative}: advanced source extension lacks a readable label")
        elif collector.source_extension_count:
            errors.append(f"{relative}: unexpected advanced source extension")
        if collector.math_statement_count != collector.math_fallback_count or collector.math_statement_count != collector.math_tex_count:
            errors.append(
                f"{relative}: every mathematical statement needs one readable fallback and one escaped MathJax source"
            )
        if page_source.count('class="overflow-hint"') != collector.math_statement_count:
            errors.append(f"{relative}: every mathematical statement needs one mobile overflow hint")
        if collector.nested_math_errors:
            errors.append(f"{relative}: a mathematical statement swallowed teaching or Lean content")
        if collector.theorem_panel_count != collector.teaching_grid_count:
            errors.append(f"{relative}: theorem panel/teaching-grid structure mismatch")
        if page_source.count('class="technical-reading"') != collector.theorem_panel_count:
            errors.append(f"{relative}: every theorem panel needs one progressive technical disclosure")
        if collector.lean_code_count < collector.theorem_panel_count:
            errors.append(f"{relative}: theorem panel is missing an exact Lean statement")
        source_theorem_count = int(bool(readings_by_slug.get(chapter_slug, {}).get("source_theorem"))) + len(
            readings_by_slug.get(chapter_slug, {}).get("source_theorems", [])
        )
        if source_theorem_count > 1:
            if page_source.count('class="source-theorem-disclosure"') != source_theorem_count:
                errors.append(f"{relative}: multi-route source theorem disclosures are incomplete")
            if page_source.count('class="source-route-intro"') != 1:
                errors.append(f"{relative}: multi-route source guide lacks its compact orientation")
        for source in collector.math_tex_sources:
            if not source.strip():
                errors.append(f"{relative}: empty MathJax source")
                continue
            if source.count(r"\(") != source.count(r"\)") or source.count(r"\[") != source.count(r"\]"):
                errors.append(f"{relative}: unbalanced MathJax delimiters in {source[:120]!r}")
            if not (r"\(" in source or r"\[" in source):
                errors.append(f"{relative}: mathematical source lacks explicit delimiters")
        chapter_source_theorems += collector.source_theorem_card_count
        chapter_source_boundaries += collector.source_boundary_count

    ucb_page = output / "chapters" / "ucb" / "index.html"
    if ucb_page.exists():
        ucb_source = ucb_page.read_text(encoding="utf-8")
        for required in (
            "Source theorem contract",
            "Algorithm parameters",
            "Regret notion",
            "Closest local match to the source theorem",
            "Compiled extension",
            "Why an optimistic choice becomes a regret bound",
            "Reading boundary",
            "Textbook Algorithm 3: UCB(δ)",
            "least-encoded arm in argmax",
            "Source/Lean boundary",
            "Why UCB may deliberately choose the arm with the lower empirical mean",
            "The numbers illustrate one UCB(δ) decision",
        ):
            if required not in ucb_source:
                errors.append(f"chapters/ucb/index.html: missing source-to-Lean guide {required!r}")
        if ucb_source.count('class="proof-bridge-step"') != 4:
            errors.append("chapters/ucb/index.html: expected four source-to-Lean proof-bridge steps")
        if ucb_source.count('class="worked-example-step"') != 3:
            errors.append("chapters/ucb/index.html: expected three worked-example steps")
        if 'href="#worked-example"' not in ucb_source:
            errors.append("chapters/ucb/index.html: worked example is missing from the page table of contents")
        if 'href="#proof-bridge"' not in ucb_source:
            errors.append("chapters/ucb/index.html: proof bridge is missing from the page table of contents")
        closest_name = (
            "integral_real_pseudoRegret_selectedPolicySuccessorGeneratedUCBRegretAction_"
            "le_textbookGapSum_finiteArmSubgaussianLaws_without_proxy_positivity"
        )
        anytime_name = "lintegral_ofReal_pseudoRegret_selectedPolicySuccessorTelescoping_le_trajMeasure"
        if ucb_source.find(closest_name) > ucb_source.find(anytime_name):
            errors.append("chapters/ucb/index.html: closest textbook UCB route must precede extensions")

    for chapter_slug, title in (
        ("foundations", "Regroup one six-round action trace by arm"),
        ("probability", "Spend one confidence budget across six events"),
        ("etc", "Follow one two-arm explore–then–commit run"),
        ("oful", "Why an unexplored direction can beat a better estimate"),
        ("thompson", "Read one Thompson decision as probability matching"),
        ("exp3", "One EXP3 update from a single observed loss"),
        ("tsallis", "See estimator noise and gap credit in one round"),
        ("finite-horizon-rl", "One optimistic Bellman backup in a tiny MDP"),
        ("frontier", "Follow one theorem route without promoting an open terminal"),
    ):
        example_page = output / "chapters" / chapter_slug / "index.html"
        if not example_page.exists():
            continue
        example_source = example_page.read_text(encoding="utf-8")
        if title not in example_source:
            errors.append(f"chapters/{chapter_slug}/index.html: missing required worked example")
        if example_source.count('class="worked-example-step"') != 3:
            errors.append(f"chapters/{chapter_slug}/index.html: expected three worked-example steps")
        if 'href="#worked-example"' not in example_source:
            errors.append(f"chapters/{chapter_slug}/index.html: worked example is missing from the page table of contents")

    frontier_chapter_page = output / "chapters" / "frontier" / "index.html"
    if frontier_chapter_page.exists():
        frontier_chapter_source = frontier_chapter_page.read_text(encoding="utf-8")
        source_guide = frontier_chapter_source.split('<section id="source-guide"', 1)[-1].split(
            '<section id="teaching-notes">', 1
        )[0]
        route_statuses = re.findall(
            r'<summary>.*?<span class="status ([^"]+)">([^<]+)</span>.*?</summary>',
            source_guide,
            re.DOTALL,
        )
        expected_route_statuses = [
            ("partial", "Partial source port"),
            ("compiled", "Compiled local terminal"),
            ("compiled", "Compiled local terminal"),
            ("blocked", "Terminal blocked"),
            ("blocked", "Terminal blocked"),
        ]
        if route_statuses != expected_route_statuses:
            errors.append(
                "chapters/frontier/index.html: source-route summaries must expose compiled, partial, and blocked terminal status"
            )

    for chapter_slug, flow_label in (
        ("foundations", "Bookkeeping flow"),
        ("probability", "Proof flow"),
        ("ucb", "Algorithm flow"),
    ):
        flow_page = output / "chapters" / chapter_slug / "index.html"
        if flow_page.exists() and f'href="#algorithm">{flow_label}</a>' not in flow_page.read_text(encoding="utf-8"):
            errors.append(
                f"chapters/{chapter_slug}/index.html: page navigation must call its ordered flow {flow_label!r}"
            )

    milestone_path = output / "implementation-map" / "milestone-data.json"
    module_data_path = output / "implementation-map" / "module-data.json"
    implementation_path = output / "implementation-map" / "index.html"
    if milestone_path.exists() and implementation_path.exists():
        milestone_payload = json.loads(milestone_path.read_text(encoding="utf-8"))
        milestone_items = milestone_payload.get("items", [])
        if len(milestone_items) != manifest.get("milestone_count"):
            errors.append("milestone-data.json count does not match manifest milestone_count")
        implementation_source = implementation_path.read_text(encoding="utf-8")
        initial_rows = implementation_source.count("data-milestone-row")
        page_size = milestone_payload.get("page_size")
        if initial_rows != min(page_size, len(milestone_items)):
            errors.append("Implementation Map initial milestone DOM does not match its page size")
        milestone_labels = []
        for item in milestone_items:
            match = re.search(
                r'data-milestone-evidence-summary aria-label="([^"]+)"',
                str(item.get("html", "")),
            )
            milestone_labels.append(match.group(1) if match else "")
        if (
            len(milestone_labels) != len(milestone_items)
            or any(not label for label in milestone_labels)
            or len(set(milestone_labels)) != len(milestone_labels)
        ):
            errors.append("milestone-data.json: every milestone evidence summary needs a distinct accessible name")
        for required in ("data-milestone-more", "milestone-data.json"):
            if required not in implementation_source:
                errors.append(f"Implementation Map lacks progressive milestone support: {required}")
        source_status_counts = Counter(
            item.get("status") for item in milestone_source.get("results", [])
        )
        for status in ("compiled", "partial", "blocked", "planned"):
            expected_total = f"<strong>{source_status_counts.get(status, 0)}</strong> routes"
            if expected_total not in implementation_source:
                errors.append(
                    f"Implementation Map status overview is missing {status} total {expected_total!r}"
                )
        if 'data-milestone-open aria-pressed="false" hidden' not in implementation_source:
            errors.append("Implementation Map is missing its progressive open-work filter")
        if implementation_source.find('id="milestones"') > implementation_source.find('id="status-key"'):
            errors.append("Implementation Map search must precede the status vocabulary")
        for label in ("Milestone", "Chapter", "Status", "Meaning and evidence"):
            if f'data-label="{label}"' not in implementation_source:
                errors.append(f"Implementation Map mobile cards lack {label!r} labels")
    else:
        errors.append("Implementation Map progressive milestone ledger is missing")
    if module_data_path.exists() and implementation_path.exists():
        module_payload = json.loads(module_data_path.read_text(encoding="utf-8"))
        module_items = module_payload.get("items", [])
        if len(module_items) != manifest.get("module_count"):
            errors.append("module-data.json count does not match manifest module_count")
        implementation_source = implementation_path.read_text(encoding="utf-8")
        initial_module_rows = implementation_source.count("data-module-row")
        module_page_size = module_payload.get("page_size")
        if initial_module_rows != min(module_page_size, len(module_items)):
            errors.append("Implementation Map initial module DOM does not match its page size")
        for required in ("data-module-more", "module-data.json"):
            if required not in implementation_source:
                errors.append(f"Implementation Map lacks progressive module support: {required}")
    else:
        errors.append("Implementation Map progressive module inventory is missing")
    if chapter_source_theorems != manifest.get("source_theorem_count"):
        errors.append(
            f"source theorem cards {chapter_source_theorems} != manifest source_theorem_count "
            f"{manifest.get('source_theorem_count')}"
        )
    if chapter_source_boundaries > expected_chapter_count:
        errors.append("source-boundary count exceeds the number of Book Map chapters")
    if manifest.get("reading_count") != expected_chapter_count:
        errors.append("manifest reading_count does not cover all Book Map chapters")
    for spine_page in spine_pages:
        collector = pages.get(spine_page.resolve())
        if collector is None:
            continue
        relative = spine_page.relative_to(output)
        page_source = spine_page.read_text(encoding="utf-8")
        if page_source.count('class="chapter-pager"') != 1:
            errors.append(f"{relative}: expected one Part IV sequence pager")
        if collector.algorithm_flow_count != 1:
            errors.append(f"{relative}: expected one maintainable proof or algorithm flow")
        if "Open Chapter " not in page_source or "#page=" not in page_source:
            errors.append(f"{relative}: Part IV source map lacks a page-specific textbook link")
        if collector.math_statement_count < 1:
            errors.append(f"{relative}: expected at least one mathematical statement")
        if collector.math_statement_count != collector.math_fallback_count or collector.math_statement_count != collector.math_tex_count:
            errors.append(
                f"{relative}: every spine mathematical statement needs one fallback and one MathJax source"
            )
        if page_source.count('class="overflow-hint"') != collector.math_statement_count:
            errors.append(f"{relative}: every spine mathematical statement needs one mobile overflow hint")
        if collector.nested_math_errors:
            errors.append(f"{relative}: a spine mathematical statement swallowed Lean or teaching content")
        for required in (PRIMARY_TEXTBOOK_TITLE, PRIMARY_TEXTBOOK_URL, "10.1017/9781108571401"):
            if required not in page_source:
                errors.append(f"{relative}: missing canonical textbook metadata {required}")
        sidebar_source = page_source.split('<nav class="sidebar-nav"', 1)[1].split('</nav>', 1)[0]
        if sidebar_source.count('aria-current="page"') != 1:
            errors.append(f"{relative}: Part IV navigation must expose exactly one current page")
    if manifest.get("max_module_slug_length", 10_000) > 96:
        errors.append("generated module URL exceeds the 96-character slug contract")

    search_path = output / "search-index.json"
    search_items = json.loads(search_path.read_text(encoding="utf-8")) if search_path.exists() else []
    if len(search_items) != manifest.get("declaration_count"):
        errors.append(
            f"search-index count {len(search_items)} != declaration_count {manifest.get('declaration_count')}"
        )
    for item in search_items:
        target_value = item["url"]
        split = urlsplit(target_value)
        target = output / split.path
        if not target.exists():
            errors.append(f"search index points to missing page: {target_value}")
            continue
        collector = pages.get(target.resolve())
        if collector is None or split.fragment not in collector.ids:
            errors.append(f"search index points to missing declaration anchor: {target_value}")

    catalog_data_path = output / "catalog-data.json"
    catalog_data = {}
    if not catalog_data_path.exists():
        errors.append("missing catalog-data.json")
    else:
        try:
            catalog_data = json.loads(catalog_data_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as error:
            errors.append(f"catalog-data.json: invalid JSON: {error}")
    catalog_items = catalog_data.get("items", []) if isinstance(catalog_data, dict) else []
    catalog_page_size = catalog_data.get("page_size") if isinstance(catalog_data, dict) else None
    if catalog_data.get("schema_version") != 2:
        errors.append("catalog-data.json: schema_version must be 2")
    if catalog_page_size != 20:
        errors.append("catalog-data.json: page_size must remain 20 for the narrow-screen card budget")
    if len(catalog_items) != manifest.get("declaration_count"):
        errors.append(
            f"catalog-data count {len(catalog_items)} != declaration_count {manifest.get('declaration_count')}"
        )
    for item in catalog_items:
        if not isinstance(item, list) or len(item) != 10:
            errors.append("catalog-data.json: compact declaration row must have 10 fields")
            break
    catalog_names = [item[0] for item in catalog_items if isinstance(item, list) and len(item) == 10]
    if len(catalog_names) != len(set(catalog_names)):
        errors.append("catalog-data.json: declaration names must be unique")
    search_urls_by_name = {
        item.get("name"): item.get("url") for item in search_items if isinstance(item, dict)
    }
    catalog_page_path = output / "declarations" / "index.html"
    for item in catalog_items:
        if not isinstance(item, list) or len(item) != 10:
            continue
        name, _kind, _module, module_slug, _chapter, _chapter_title, _status, _file, _line, anchor = item
        catalog_split = urlsplit(f"../modules/{module_slug}/index.html#{anchor}")
        search_split = urlsplit(str(search_urls_by_name.get(name, "")))
        catalog_target = (catalog_page_path.parent / catalog_split.path).resolve()
        search_target = (output / search_split.path).resolve()
        if catalog_target != search_target or catalog_split.fragment != search_split.fragment:
            errors.append(
                f"catalog-data.json: declaration URL disagrees with search-index for {name}"
            )
            break
    if catalog_data_path.exists() and catalog_data_path.stat().st_size > 6_000_000:
        errors.append("catalog-data.json: compact payload exceeds the 6 MB performance budget")
    if catalog_page_path.exists():
        catalog_page_source = catalog_page_path.read_text(encoding="utf-8")
        initial_catalog_rows = catalog_page_source.count("data-catalog-row")
        expected_initial_rows = min(catalog_page_size or 0, manifest.get("declaration_count", 0))
        if initial_catalog_rows != expected_initial_rows:
            errors.append(
                f"declarations/index.html: expected {expected_initial_rows} initial catalog rows, found {initial_catalog_rows}"
            )
        for required in (
            "data-catalog-body", "data-catalog-more", 'aria-live="polite"',
            'aria-label="Lean declaration catalog"', "data-catalog-more hidden",
            'href="../catalog-data.json"', 'href="../implementation-map/index.html"',
            "data-catalog-return", 'aria-controls="filters"',
        ):
            if required not in catalog_page_source:
                errors.append(f"declarations/index.html: missing progressive catalog support {required}")

    highlight_payload = json.loads(
        (SITE_DIR / "content" / "highlights.json").read_text(encoding="utf-8")
    )
    highlights_by_chapter: dict[str, list[dict]] = defaultdict(list)
    for highlight in highlight_payload.get("highlights", []):
        highlights_by_chapter[highlight.get("chapter", "")].append(highlight)
    for chapter, chapter_highlights in highlights_by_chapter.items():
        if len(chapter_highlights) <= 6:
            continue
        featured = [item for item in chapter_highlights if item.get("featured") is True]
        if not featured or len(featured) > 6:
            errors.append(
                f"highlights.json: {chapter} needs one to six explicit featured teaching notes"
            )

    succinct_declaration = (
        "BanditRLProof.LowerBounds.Succinct.SuccinctUnitSystem."
        "IsSuccinctSupport.sourceQ_supportCombination_eq"
    )
    succinct_items = [item for item in search_items if item.get("name") == succinct_declaration]
    if len(succinct_items) != 1 or succinct_items[0].get("chapter") != "Frontier":
        errors.append("succinct geometry declarations must resolve to the Frontier chapter")
    sgb_prefix_declaration = (
        "BanditRLProof.Thompson."
        "latentArmStreamTrajectoryMeasure_map_stream_visiblePrefix_eq"
    )
    sgb_prefix_items = [item for item in search_items if item.get("name") == sgb_prefix_declaration]
    if len(sgb_prefix_items) != 1 or sgb_prefix_items[0].get("chapter") != "Frontier":
        errors.append("SGB deferred-decisions prefix declarations must resolve to the Frontier chapter")
    sgb_action_declaration = (
        "BanditRLProof.Thompson."
        "latentArmStreamTrajectoryMeasure_map_visiblePrefix_nextAction_eq_compProd"
    )
    sgb_action_items = [
        item for item in search_items if item.get("name") == sgb_action_declaration
    ]
    if len(sgb_action_items) != 1 or sgb_action_items[0].get("chapter") != "Frontier":
        errors.append("SGB next-action factorization must resolve to the Frontier chapter")
    sgb_branch_declaration = (
        "BanditRLProof.Thompson."
        "latentArmStreamVisiblePrefixNextAction_coordinate_branch_eq_prod"
    )
    sgb_branch_items = [
        item for item in search_items if item.get("name") == sgb_branch_declaration
    ]
    if len(sgb_branch_items) != 1 or sgb_branch_items[0].get("chapter") != "Frontier":
        errors.append("SGB unconditional branch product must resolve to the Frontier chapter")
    sgb_freshness_declarations = (
        "BanditRLProof.Thompson.latentArmStreamVisibleNextReward_joint_eq_compProd",
        "BanditRLProof.Thompson.latentArmStreamVisibleNextReward_condDistrib_ae_eq_nu",
        (
            "BanditRLProof.Thompson."
            "latentArmStreamVisibleTrajectoryMeasure_nextReward_joint_eq_compProd"
        ),
        (
            "BanditRLProof.Thompson."
            "latentArmStreamVisibleTrajectoryMeasure_nextReward_condDistrib_ae_eq_nu"
        ),
    )
    expected_decl_status = "compiled" if manifest.get("lean_verified") else "source"
    for declaration in sgb_freshness_declarations:
        freshness_items = [
            item for item in search_items if item.get("name") == declaration
        ]
        if len(freshness_items) != 1 or freshness_items[0].get("chapter") != "Frontier":
            errors.append(
                "SGB deterministic-time selected-reward freshness must resolve to the "
                f"Frontier chapter: {declaration}"
            )
            continue
        freshness_target = urlsplit(freshness_items[0]["url"])
        freshness_module_path = output / freshness_target.path
        if not freshness_module_path.exists():
            errors.append(f"SGB freshness declaration page is missing: {declaration}")
            continue
        freshness_module_source = freshness_module_path.read_text(encoding="utf-8")
        if not declaration_has_expected_badge(freshness_module_source, freshness_target.fragment, bool(manifest.get("lean_verified"))):
            errors.append(
                "SGB deterministic-time selected-reward freshness is not rendered as "
                f"{expected_decl_status}: {declaration}"
            )
    sgb_native_prefix_declaration = (
        "BanditRLProof.Thompson."
        "latentArmStreamVisibleTrajectoryMeasure_map_frestrictLe_eq_native"
    )
    sgb_native_prefix_items = [
        item for item in search_items if item.get("name") == sgb_native_prefix_declaration
    ]
    if (
        len(sgb_native_prefix_items) != 1
        or sgb_native_prefix_items[0].get("chapter") != "Frontier"
    ):
        errors.append("SGB native-prefix identification must resolve to the Frontier chapter")
    else:
        native_prefix_target = urlsplit(sgb_native_prefix_items[0]["url"])
        native_prefix_module_path = output / native_prefix_target.path
        if not native_prefix_module_path.exists():
            errors.append("SGB native-prefix declaration page is missing")
        else:
            native_prefix_module_source = native_prefix_module_path.read_text(encoding="utf-8")
            if not declaration_has_expected_badge(native_prefix_module_source, native_prefix_target.fragment, bool(manifest.get("lean_verified"))):
                errors.append("SGB native-prefix identification badge disagrees with the build gate")
    frontier_source = (output / "chapters" / "frontier" / "index.html").read_text(encoding="utf-8")
    for required in (
        "A Novel General Framework for Sharp Lower Bounds in Succinct Stochastic Bandits",
        "physical PDF pp. 4–5",
        "Definitions 3.1–3.3 and Lemmas 3.1–3.4",
        "Does Stochastic Gradient really succeed for Bandits?",
        "Theorem 1 (two-arm SGB regret upper bound)",
        "Corollary 1 (horizon-indexed two-arm SGB rate)",
        "physical PDF p. 5",
        "Theorem 2 (two-arm SGB phase transition)",
        "physical PDF p. 6; Appendix C pp. 31–40",
        "361 = 223 + 23 + 25 + 26 + 7 + 8 + 13 + 28 + 8",
        "LatentArmStreamVisiblePrefixNextActionBranchLocality",
        sgb_action_declaration,
        sgb_branch_declaration,
        *sgb_freshness_declarations,
        "identifies every inclusive finite prefix",
        "proves equality of the complete visible/native trajectory measures",
        "twoArmAppendixCMissingPullLatentPhaseEvent_subset_terminalCountBelow",
        "twoArmFixedIIDMissingPullLatentPhase_charge_mul_probability_le_integral",
        "Pull-ordered or stopped selected-reward IID",
        (
            "stopped-prefix future-cylinder law needed to prove conditional "
            "no-return probability at least one half"
        ),
        "frozen terminal twoArmRademacherDirac_theoremTwo_polynomialRegret",
    ):
        if required not in frontier_source:
            errors.append(f"Frontier reading guide is missing source or status metadata: {required}")
    if "(Env := Unit) Delta horizon)" not in frontier_source:
        errors.append(
            "Frontier exact Lean statement is truncated at the named Env argument"
        )

    ide_data_path = output / "ide-data.json"
    ide_items = json.loads(ide_data_path.read_text(encoding="utf-8")).get("items", []) if ide_data_path.exists() else []
    if len(ide_items) != manifest.get("ide_mapping_count"):
        errors.append(
            f"IDE mapping count {len(ide_items)} != ide_mapping_count {manifest.get('ide_mapping_count')}"
        )
    search_names = {item["name"] for item in search_items}
    for item in ide_items:
        if item.get("name") not in search_names:
            errors.append(f"IDE mapping references an unindexed declaration: {item.get('name')}")
        if not item.get("compile_source", "").startswith("import BanditRLProof"):
            errors.append(f"IDE compile source lacks a project import: {item.get('name')}")

    totals = Counter()
    source_links: list[str] = []
    proof_calls: list[tuple[str, str]] = []
    try:
        from .banditrlbench import load as load_benchmark
    except ImportError:
        from banditrlbench import load as load_benchmark
    benchmark_cores = load_benchmark()["cores"]
    for page, collector in pages.items():
        totals["mermaid"] += collector.mermaid_count
        totals["diagram_regions"] += collector.diagram_region_count
        totals["accessible_diagram_regions"] += collector.accessible_diagram_region_count
        totals["mathjax"] += collector.mathjax_count
        totals["source_links"] += collector.source_link_count
        source_links.extend(collector.source_links)
        if collector.proof_calls and page.relative_to(output).as_posix() != 'proof-finder/index.html':
            errors.append('proof call link outside the proof finder')
        proof_calls.extend(collector.proof_calls)
        errors.extend(check_benchmark_source_bindings(collector, page.relative_to(output).as_posix(), benchmark_cores))
    if totals["mermaid"] < 7:
        errors.append(f"expected at least 7 rendered Mermaid blocks, found {totals['mermaid']}")
    if totals["diagram_regions"] != totals["mermaid"]:
        errors.append("every Mermaid block must be contained by one diagram region")
    if totals["accessible_diagram_regions"] != totals["diagram_regions"]:
        errors.append("every diagram must be a labelled keyboard-scroll region")
    diagram_hint_total = sum(collector.diagram_scroll_hint_count for collector in pages.values())
    if diagram_hint_total != totals["diagram_regions"]:
        errors.append("every diagram must contain one responsive horizontal-scroll hint")
    site_js = (output / "static" / "site.js").read_text(encoding="utf-8")
    for required in (
        "fitFlowchartViewBoxes",
        'svg[aria-roledescription^="flowchart"]',
        'flowchart: { htmlLabels: true',
        "labelOverflowRegions();",
    ):
        if required not in site_js:
            errors.append(f"site.js is missing the maintainable flowchart-fit hook: {required}")
    for required in (
        "data-toc-toggle",
        "setTocOpen",
        "syncTocCurrent",
        'setAttribute("aria-current", "location")',
        "math-fallback-active",
        "data-nav-group",
        "abrl-nav-group-v3",
        "sessionStorage.setItem(navStateKey, preferredNavGroup)",
        'event.key !== "/"',
        'classList.toggle("is-scrollable"',
        "scrollFocusAuto",
        "region.dataset.scrollLabel",
        "data-diagram-scroll-hint",
        'matchMedia("(max-width: 760px)")',
        'setAttribute("aria-describedby"',
    ):
        if required not in site_js:
            errors.append(f"site.js is missing responsive reading support: {required}")
    for required in (
        "catalog-data.json",
        "catalogVisibleLimit",
        "catalogLoadPromise",
        "data-catalog-more",
        "data-catalog-body",
        "data-catalog-return",
        "updateCatalogReturn",
        "window.scrollTo",
        "catalog.dataset.catalogPageSize",
        'data-label="Declaration"',
        'class="status ${escapeHtml(item.status)}"',
        "payload.kind_labels",
        "payload.source_base",
    ):
        if required not in site_js:
            errors.append(f"site.js is missing progressive catalog support: {required}")
    for required in (
        "enhanceLeanCodeBlocks",
        "data-code-wrap",
        "data-code-copy",
        "navigator.clipboard.writeText",
        'classList.toggle("wrap-lines"',
        'classList.toggle("scroll-lines"',
        'textContent = "Wrap long lines"',
        "enhanceCommandBlocks",
        "data-command-copy",
    ):
        if required not in site_js:
            errors.append(f"site.js is missing Lean code display controls: {required}")
    if "Use horizontal scroll" in site_js:
        errors.append("site.js exposes an action label that contradicts the pressed wrap state")
    for required in (
        "data-table-scroll-hint",
        "table-scroll-hint",
        "reveal hidden columns",
        "data-command-scroll-hint",
        "command-scroll-hint",
        "read every command",
    ):
        if required not in site_js:
            errors.append(f"site.js is missing overflow guidance: {required}")
    for required in (
        "milestone-data.json",
        "milestoneLoadPromise",
        "data-milestone-more",
        "data-milestone-open",
        "openStatuses",
        "revealMilestoneFragment",
    ):
        if required not in site_js:
            errors.append(f"site.js is missing progressive milestone support: {required}")
    for required in (
        "module-data.json",
        "moduleLoadPromise",
        "data-module-more",
        "revealModuleFragment",
    ):
        if required not in site_js:
            errors.append(f"site.js is missing progressive module support: {required}")
    for required in (
        "bringTargetIntoView",
        "collapsedTocHeight",
        "window.MathJax?.startup?.promise?.then(bringTargetIntoView)",
        "const isScrollable = regionOverflows",
        "focus({ preventScroll: true })",
    ):
        if required not in site_js:
            errors.append(f"site.js is missing stabilized mobile deep-link or overflow support: {required}")
    if "status-badge status-" in site_js:
        errors.append("site.js uses a status class that disagrees with the generated status badge contract")
    workflow_source = (output / "workflow" / "index.html").read_text(encoding="utf-8")
    for required in (
        "master–worker",
        "does not yet justify",
        "harness-compare",
        "One frozen target, seven interface closures",
        "Theorem 2 remains open",
        "not evidence of harness superiority",
        "sgb-theorem2-interface-frontier-trace.json",
    ):
        if required not in workflow_source:
            errors.append(f"workflow page is missing adaptive-harness boundary {required!r}")
    learning_path = (SITE_DIR / "diagrams" / "learning-path.mmd").read_text(encoding="utf-8")
    if re.search(r'\["[0-9]+\.', learning_path):
        errors.append(
            "learning-path Mermaid labels must not begin with ordered-list syntax; "
            "use zero-padded labels with a middle dot"
        )
    for required in ("01 · Foundations", "10 · Frontier + contribution workflow"):
        if required not in learning_path:
            errors.append(f"learning-path Mermaid is missing the safe chapter label: {required}")
    implementation_source = (output / "implementation-map" / "index.html").read_text(
        encoding="utf-8"
    )
    if implementation_source.count('class="diagram dependency-diagram') != 6:
        errors.append(
            "Implementation Map must retain one overview and five focused dependency diagrams"
        )
    if totals["mathjax"] != len(pages):
        errors.append(f"MathJax is not loaded on every HTML page ({totals['mathjax']} of {len(pages)})")
    if totals["source_links"] < manifest.get("declaration_count", 0):
        errors.append(
            f"expected at least one source link per declaration; found {totals['source_links']} for {manifest.get('declaration_count')}"
        )
    if expected_public_base_url:
        source_commit = manifest.get("source_commit", "")
        expected_source_prefix = f"{GITHUB_REPO}/blob/{source_commit}/BanditRLProof"
        errors.extend(check_proof_calls(proof_calls, source_commit))
        redirected = [value for value in source_links if "/source-access/" in value]
        unpinned = [
            value for value in source_links
            if not value.startswith(expected_source_prefix)
        ]
        declaration_links = [
            value for value in source_links
            if value.startswith(expected_source_prefix)
            and re.search(r"#L[1-9][0-9]*$", value)
        ]
        if redirected:
            errors.append("public snapshot redirects exact source links to source-access")
        if unpinned:
            errors.append("public snapshot contains source links not pinned to source_commit")
        if len(set(declaration_links)) != manifest.get("declaration_count", 0):
            errors.append(
                "public snapshot does not retain exactly one unique commit-pinned file/line target per declaration"
            )
    if manifest.get("placeholder_count", 0):
        compiled_text = " ".join(
            path.read_text(encoding="utf-8")
            for path in module_pages
            if path.exists()
        )
        if re.search(r'class="status compiled"[^>]*>Compiled</span>.*?(?:sorry|admit)', compiled_text, re.DOTALL):
            errors.append("a placeholder declaration appears to be marked compiled")

    progress_source = (output / "diagrams" / "progress.mmd").read_text(encoding="utf-8")
    if "{{" not in progress_source:
        errors.append("copied progress.mmd should retain editable count placeholders")
    index_text = (output / "index.html").read_text(encoding="utf-8")
    if "{{" in index_text:
        errors.append("generated index contains an unresolved diagram placeholder")

    if errors:
        print("SITE CHECK FAILED")
        for error in errors[:200]:
            print(f"- {error}")
        if len(errors) > 200:
            print(f"- ... {len(errors) - 200} more errors")
        return 1

    print(
        "SITE CHECK PASSED\n"
        f"- HTML pages: {len(pages)}\n"
        f"- modules: {manifest.get('module_count')}\n"
        f"- declarations: {manifest.get('declaration_count')}\n"
        f"- highlights: {manifest.get('highlight_count')}\n"
        f"- milestones: {manifest.get('milestone_count')}\n"
        f"- textbook crosswalks: {manifest.get('reading_count')}\n"
        f"- source theorem restatements: {manifest.get('source_theorem_count')}\n"
        f"- BanditRLwiki settings/cases/papers: {manifest.get('banditrlwiki_family_count')}/"
        f"{manifest.get('banditrlwiki_case_count')}/{manifest.get('banditrlwiki_paper_count')}\n"
        f"- BanditRLwiki theorem surfaces: {manifest.get('banditrlwiki_theorem_surface_count')}\n"
        f"- BanditRLwiki literature-open/formalization-open cases: "
        f"{manifest.get('banditrlwiki_literature_open_count')}/"
        f"{manifest.get('banditrlwiki_formalization_open_case_count')}\n"
        f"- BanditRLwiki named formalization leaves: "
        f"{manifest.get('banditrlwiki_formalization_leaf_count')}\n"
        f"- BanditRLwiki active source-frozen ports: "
        f"{manifest.get('banditrlwiki_active_source_audit_count')}\n"
        f"- Live Formalization mappings: {manifest.get('ide_mapping_count')}\n"
        f"- Mermaid blocks: {totals['mermaid']}\n"
        f"- Lean source links: {totals['source_links']}\n"
        "- internal links and anchors: valid\n"
        "- README relative links: valid\n"
        "- MathJax loader and readable mathematical fallbacks: valid\n"
        "- GitHub Pages workflow: complete"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

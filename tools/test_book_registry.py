"""Regression gates for shared book/setting references, without invoking Lean."""
import copy
import hashlib
import json
import unittest
from unittest.mock import patch
from pathlib import Path

from website.scripts import build_site as site
from website.scripts.book_registry import build_registry, membership_index, verify_reviewed_module, reviewed_module_matches
from website.scripts.check_site import (
    LinkCollector, declaration_has_expected_badge, expand_graph_edges, expand_graph_search_entry,
    expected_book_chapters, expected_navigation_groups,
)


ONLINE_LEARNING_ROUTES = {
    "online-play-model", "online-power-regret", "online-balanced-regret",
    "online-power-line", "online-power-curvature", "online-group-power",
    "online-grouped-smooth", "online-power-size", "online-weighted-power",
    "online-smooth-relative", "online-smooth-criterion", "online-orthant-weights",
    "online-group-regression", "online-balanced-scale", "online-quadratic-groups",
    "online-grouped-norm", "online-grouped-dual", "online-ada-switch",
    "online-affine-subgradient", "online-barycenter", "online-closed-proper", "online-combine",
    "online-convex", "online-convex-closures", "online-convex-nonsmooth",
    "online-fenchel-shape", "online-fenchel-recovery", "online-fenchel-contact", "online-fenchel-domain", "online-fenchel-losses",
    "online-dual-size", "online-fenchel-norm", "online-fenchel-affine", "online-fenchel-radial", "online-dual-lipschitz",
    "online-fenchel-power", "online-fenchel-lagrange", "online-fenchel-minimum", "online-dual-direction",
    "online-dual-involution", "online-fenchel-tilt", "online-dual-regularity", "online-dual-recovery", "online-dual-carrier", "online-dual-edge",
    "online-strict-chord", "online-strong-gap", "online-square-step", "online-radius-failure", "online-orthant-gap", "online-affine-gap",
    "online-mirror-update", "online-ball-conjugate", "online-bregman-projection", "online-strict-attainment", "online-mirror-two-step",
    "online-mirror-protocol", "online-mirror-interior", "online-mirror-attainment", "online-mirror-bound", "online-mirror-play", "online-mirror-regret", "online-mirror-adaptive",
    "online-taylor-segment", "online-taylor-endpoint", "online-hessian-metric", "online-mirror-boundary", "online-mirror-local",
    "online-power-contact", "online-power-support", "online-power-strong",
    "online-fixed-exponential", "online-exponential-path", "online-exponential-loss",
    "online-scaled-fee", "online-scaled-comparison", "online-scaled-minimum", "online-scaled-regret",
    "online-expert-vertex", "online-expert-law", "online-expert-transfer",
    "online-scaled-prior", "online-scaled-vertex", "online-scaled-tuning",
    "online-ensemble-support", "online-ensemble-feedback", "online-ensemble-split",
    "online-ensemble-grid", "online-ensemble-scales", "online-ensemble-rate",
    "online-projected-advice", "online-ensemble-run", "online-ensemble-comparison",
    "online-doubling-balls", "online-doubling-feedback", "online-doubling-guarantee", "online-doubling-schedule",
    "online-support-cut", "online-ridge-loss", "online-twin-bowl", "online-observed-action",
    "online-known-penalty", "online-shrinkage", "online-threshold-minimum", "online-sparse-leader",
    "online-loss-curvature", "online-exact-decisions", "online-exact-stability", "online-exact-bounds",
    "online-quadratic-trace", "online-quadratic-transfer", "online-weighted-projection", "online-quadratic-leader",
    "online-guessing-dual", "online-mean-leader", "online-guessing-leader", "online-residual-identity",
    "online-proximal-cost", "online-proximal-minimum", "online-proximal-operator", "online-proximal-geometry",
    "online-local-matrix", "online-matrix-surrogate", "online-newton-geometry", "online-newton-prefix",
    "online-newton-choice", "online-newton-path", "online-newton-stability", "online-newton-regret",
    "online-quartic-remainder", "online-quartic-witness", "online-direct-path", "online-direct-charge",
    "online-ons-matrix", "online-ons-curvature", "online-ons-decisions", "online-ons-guarantee",
    "online-rank-update", "online-updated-charge", "online-gram-spectrum", "online-newton-potential",
    "online-slope-trace", "online-spectral-mean", "online-slope-dimension", "online-ons-regret",
    "online-newton-comparison", "online-exp-concavity", "online-exp-concavity-rules", "online-exp-convexity",
    "online-normal-segment", "online-normal-loss", "online-normal-obstruction",
    "online-weight-path", "online-weight-curvature", "online-exp-hessian", "online-square-exp",
    "online-margin-score", "online-logistic-exp", "online-exp-constant", "online-exp-ray",
    "online-scalar-charge", "online-charge-ball", "online-truncated-penalty",
    "online-signed-step", "online-mirror-displacement",
    "online-hint-path", "online-hint-round", "online-hint-regret",
    "online-entropy-gap", "online-entropy-geometry", "online-entropy-edge", "online-gibbs", "online-expectation",
    "online-first-order", "online-foundations", "online-ftl-failure",
    "online-gamma-curvature-estimates", "online-gamma-properties", "online-gamma-simplex",
    "online-guessing-ogd", "online-guessing-osd", "online-hinge", "online-huber",
    "online-jensen", "online-kt-endpoints", "online-leader-balance", "online-leader-step", "online-variable-leader", "online-proximal-leader", "online-linearized-leader", "online-leader-potential", "online-ball-leader", "online-mirror-leader", "online-local-split", "online-local-norms", "online-entropic-leader", "online-weighted-leader", "online-gap-recurrence", "online-mix-charge", "online-adahedge", "online-binary-bets", "online-kt-wealth", "online-kt-penalty", "online-kt-oco", "online-fenchel", "online-lambert",
    "online-support-slopes", "online-support-integral", "online-interior-segment", "online-convex-integral", "online-hausdorff",
    "online-lambert-identities", "online-lambert-limit", "online-lambert-family", "online-lambert-bounds",
    "online-square-scale", "online-square-optimizer", "online-square-quotient", "online-square-window",
    "online-tail-shift", "online-tail-denominator", "online-choose-tail", "online-even-tail",
    "online-stirling-bounds", "online-binomial-entropy", "online-binomial-point", "online-binomial-law", "online-binomial-tail",
    "online-past-samples", "online-independent-query", "online-weighted-conversion",
    "online-training-sample", "online-training-transfer", "online-hinge-training", "online-training-averages", "online-training-weights", "online-training-schedules",
    "online-logistic-support", "online-logistic-minimum", "online-logistic-separation", "online-logistic-training",
    "online-martingale-steps", "online-fair-sign", "online-signed-stakes", "online-betting-gain",
    "online-exponential-chord", "online-martingale-moments", "online-martingale-tails",
    "online-conditional-risk", "online-risk-deviation", "online-risk-conversion",
    "online-decision-average", "online-risk-event", "online-single-decision",
    "online-empirical-law", "online-independent-shuffle", "online-one-pass-example",
    "online-empirical-risk", "online-validation-tails", "online-validation-choice",
    "online-agnostic-pac", "online-empirical-winner", "online-sample-budget", "online-finite-pac",
    "online-square-sample", "online-hinge-sample", "online-logistic-sample", "online-hidden-score",
    "online-validation-index", "online-validation-sections", "online-independent-validation", "online-independent-winner",
    "online-training-event", "online-split-events", "online-equal-split", "online-split-winner",
    "online-margin-split", "online-margin-sublevel", "online-logistic-ray", "online-logistic-comparator",
    "online-logistic-protocol", "online-logistic-special-cases", "online-logistic-convergence",
    "online-norm-curvature", "online-hessian-lower", "online-hessian-curvature", "online-curvature-sum",
    "online-half-square", "online-kink-curvature", "online-kink-supports",
    "online-curved-step", "online-curved-regret", "online-harmonic-regret", "online-curved-domain",
    "online-square-feedback", "online-guessing-path", "online-guessing-logarithm",
    "online-root-schedule", "online-estimate-order", "online-guessing-estimates", "online-regret-ordering",
    "online-weighted-support", "online-weighted-path", "online-index-weight", "online-index-budget",
    "online-projected-sampling", "online-projected-conversion", "online-projected-centers", "online-projected-rates",
    "online-penalty-mean", "online-penalty-ball", "online-penalty-minimum",
    "online-penalty-support", "online-penalty-curvature", "online-penalty-image", "online-penalty-bound",
    "online-penalty-training", "online-penalty-rates", "online-svm-rates", "online-logistic-penalty",
    "online-self-bounded", "online-self-restriction", "online-self-floor", "online-self-energy",
    "online-small-root", "online-small-implicit", "online-played-energy", "online-small-regret",
    "online-kink-translation", "online-kink-energy", "online-kink-self-bound",
    "online-smooth-self", "online-square-margin", "online-margin-smooth", "online-separable-regret",
    "online-fixed-played", "online-fixed-absorb", "online-oracle-cap", "online-fixed-oracle",
    "online-box-path", "online-box-response", "online-box-projection", "online-box-linear", "online-box-regret", "online-box-scaling",
    "online-axis-energy", "online-box-diameter", "online-ball-diameter",
    "online-matrix-norm", "online-matrix-scores", "online-matrix-dual",
    "online-coordinate-norm", "online-coordinate-endpoint", "online-finite-conjugate", "online-conjugate-dual",
    "online-box-sample", "online-box-empirical", "online-box-sampling-rate", "online-box-convergence",
    "online-leader-cost", "online-leader-path",
    "online-vector-square", "online-vector-descent", "online-vector-residual",
    "online-loss-boundary", "online-loss-charges", "online-curved-cost", "online-curved-energy", "online-curved-logarithm",
    "online-sigmoid-change", "online-log-margin", "online-log-margin-axis", "online-logistic-modulus",
    "online-sign-cube", "online-walk-slope", "online-walk-recurrence", "online-fair-walk",
    "online-sign-tape", "online-endpoint-regret", "online-linear-lower",
    "online-seed-policy", "online-mean-regret", "online-seed-lower",
    "online-fair-entropy", "online-quartic-margin", "online-fair-quartic",
    "online-sign-count", "online-sign-tails", "online-tail-witness",
    "online-scaled-coin", "online-fair-bank", "online-fraction-stakes", "online-coin-lower",
    "online-scaled-signs", "online-scaled-fraction", "online-scaled-peak",
    "online-offset-window", "online-path-price", "online-fixed-fraction",
    "online-origin-cost", "online-origin-probe", "online-origin-fraction",
    "online-target-bias", "online-rounded-bias", "online-rounded-price",
    "online-reversed-bet", "online-tape-price", "online-discrete-olo",
    "online-lambert-order", "online-penalty-point", "online-penalty-maximum",
    "online-bracket-price", "online-target-witness",
    "online-rate-roots", "online-bracket-objective", "online-rate-comparison", "online-unconstrained-rate",
    "online-penalty-limit", "online-budget-limit", "online-rate-limit",
    "online-tilt-chord", "online-tilt-path", "online-tilt-regret",
    "online-horizon-tilt", "online-tuned-rate", "online-tuned-limit",
    "online-comparison-log", "online-comparison-scale", "online-rescaled-bounds",
    "online-asymptotic-window", "online-scalar-ceilings", "online-scalar-value",
    "online-dual-play", "online-dual-endpoints", "online-dual-lower",
    "online-dual-losses", "online-antipodes", "online-fixed-comparator",
    "online-shorter-game", "online-even-scale", "online-all-horizons",
    "online-kt-coordinate", "online-linearization", "online-lipschitz",
    "online-magnitude-direction", "online-kt-counterexample", "online-kt-rate", "online-minorant", "online-mixed", "online-quantile", "online-betting-reduction", "online-kt-advice", "online-paced-betting", "online-paced-oco", "online-ray-reduction", "online-sleeping-reduction", "online-skipping-kt", "online-sleeping-kt", "online-countable-kt", "online-normal-cone", "online-ogd", "online-optimal-step",
    "online-optimality", "online-osd", "online-osd-policy", "online-support-growth", "online-strong-monotonicity", "online-strong-attainment",
    "online-subgradient-absolute", "online-subgradient-basic",
    "online-subgradient-differentiability", "online-subgradient-interior",
    "online-subgradient-max", "online-subgradient-sum", "online-unit-scaling",
}


class LeanGraphSearchTests(unittest.TestCase):
    def test_indexed_view_retains_edge_direction_relations_and_order(self):
        nodes = [{"id": "module:Z"}, {"id": "module:A"}]
        edges = [
            {"source": "module:A", "target": "module:Z", "relation": "imports"},
            {"source": "module:Z", "target": "module:A", "relation": "teaching order"},
        ]
        rows = site.indexed_graph_edges(nodes, edges)
        self.assertEqual(rows, [[1, 0, "imports"], [0, 1, "teaching order"]])
        self.assertEqual(expand_graph_edges({"nodes": nodes, "edges": edges}), edges)
        self.assertEqual(expand_graph_edges({"schema_version": 2, "nodes": nodes, "edges": rows}), edges)
        for name, label in [("BanditRLProof", "BanditRLProof"), ("BanditRLProof.RL.Foo", "RL.Foo"),
                            ("Other.Foo", "Other.Foo")]:
            with self.subTest(module=name):
                base = {"id": "module:" + name, "kind": "Lean module", "url": "../module/", "order": 7}
                node = dict(base, label=label, subtitle=name)
                self.assertEqual(site.compact_module_names(node), base)
                self.assertEqual(node, dict(base, label=label, subtitle=name))
                for change in ({"label": "Custom"}, {"subtitle": "Alternate"}, {"kind": "book chapter"}):
                    custom = dict(node, **change)
                    self.assertEqual(site.compact_module_names(custom), custom)
        with self.assertRaises(ValueError):
            site.indexed_graph_edges(nodes, [dict(edges[0], note="extra")])

        # A large slice can contain a mix of repeated and custom node fields.
        repeated = [dict(id=f"chapter:{i}", kind="book chapter", order=i, status="compiled",
                         meta=[["Declarations", str(i)]], chapter_route=True) for i in range(8)]
        custom = dict(repeated[0], id="chapter:custom", url="../custom/")
        original = repeated + [custom]
        layouts, packed = site.pack_graph_nodes(original)
        self.assertEqual(layouts, [("order", "status", "meta", "chapter_route")])
        self.assertEqual(packed[-1], custom)
        for node, row in zip(repeated, packed[:-1], strict=True):
            self.assertEqual(set(row), {"id", "kind", "values"})
            index, *values = row["values"]
            restored = dict(zip(layouts[index], values, strict=True))
            self.assertEqual(dict(id=row["id"], kind=row["kind"], **restored), node)
        self.assertEqual(site.pack_graph_nodes(repeated[:7]), ([], repeated[:7]))
        reserved = original + [dict(custom, values=[])]
        self.assertEqual(site.pack_graph_nodes(reserved), ([], reserved))

    def test_chapter_view_omits_only_exact_default_routes(self):
        base = {"id": "chapter:rl-risk", "kind": "book chapter", "label": "Risk", "order": 7}
        node = dict(base, url="../chapters/rl-risk/index.html", parent="group:book-map",
                    shard="views/book.json", statement="")
        original = node.copy()
        self.assertEqual(site.compact_chapter_route(node), dict(base, chapter_route=True))
        self.assertEqual(node, original)
        for change in ({"url": "../custom/"}, {"parent": "group:custom"}, {"statement": "a ≤ b"},
                       {"shard": "chapters/risk.json"}, {"kind": "Lean module"}, {"chapter_route": False},
                       {"id": "chapter:../rl-risk", "url": "../chapters/../rl-risk/index.html"}):
            other = dict(node, **change)
            self.assertEqual(site.compact_chapter_route(other), other)
        for key in ("url", "parent", "shard", "statement"):
            other = node.copy()
            del other[key]
            self.assertEqual(site.compact_chapter_route(other), other)

    def test_book_graph_only_omits_recoverable_module_urls(self):
        for name in ("BanditRLProof", "BanditRLProof.RL.CircleEnergy", "A" * 96):
            base = dict(id="module:" + name, kind="Lean module", status="source",
                        label="Custom title", parent="chapter:rl-circle-energy", order=11)
            node = dict(base, url="../modules/" + site.module_slug(name) + "/index.html")
            original = node.copy()
            self.assertEqual(site.compact_module_route(node), dict(base, module_route=True))
            self.assertEqual(node, original)
            for change in ({"url": "../manual/index.html"}, {"module_route": False},
                           {"kind": "book chapter"}, {"id": "other:" + name}):
                other = dict(node, **change)
                self.assertEqual(site.compact_module_route(other), other)
            self.assertEqual(site.compact_module_route(base), base)
        for name in ("", "A" * 97, "A..B", ".A", "A.", "A/B", "A_B", "A\n", "A.β"):
            node = dict(id="module:" + name, kind="Lean module",
                        url="../modules/" + name.lower().replace(".", "-") + "/index.html")
            self.assertEqual(site.compact_module_route(node), node)

    def test_indexed_view_rejects_unknown_positions_and_malformed_rows(self):
        nodes = [{"id": "module:Z"}]
        for row in ([-1, 0, "a"], [0, 1, "b"], [False, 0, "a"], ["0", 0, "b"],
                    [0, 0], [0, 0, ""], [0, 0, 1], [0, 0, "a", 2]):
            with self.subTest(row=row), self.assertRaises(ValueError):
                expand_graph_edges({"schema_version": 2, "nodes": nodes, "edges": [row]})
        with self.assertRaises(ValueError):
            site.indexed_graph_edges(nodes * 2, [])
        with self.assertRaises(ValueError):
            expand_graph_edges({"schema_version": 2, "nodes": nodes * 2, "edges": []})

    def test_shared_prefixes_round_trip_without_changing_ids_or_shards(self):
        names = [
            "declaration:BanditRL.A.step", "declaration:BanditRL.A.start",
            "declaration:BanditRL.B.step", "declaration:Q",
            "module:BanditRLProof", "module:BanditRLProof.A",
        ]
        prefixes = {}
        rows = [site.graph_search_entry({"id": name}, 2, 1, i, prefixes) for i, name in enumerate(names)]
        self.assertEqual(rows[0][4], rows[1][4])
        self.assertNotEqual(rows[0][4], rows[2][4])
        self.assertEqual(
            [expand_graph_search_entry(row, 5, list(prefixes)) for row in rows],
            [[name, 2, 1, i] for i, name in enumerate(names)],
        )
        chapter = {"id": "chapter:x", "label": "An example", "subtitle": "Part I"}
        row = site.graph_search_entry(chapter, 0, 1, 6, prefixes)
        self.assertEqual(expand_graph_search_entry(row, 5, list(prefixes)),
                         ["chapter:x", 0, 1, 6, "An example", "Part I"])
        for version in (1, 2, 3, 4):
            legacy = ["module:BanditRLProof", "Lean module", "compiled", 2, "Root", "Root"]
            if version >= 2:
                legacy = legacy[:4]
            if version >= 3:
                legacy[2] = 1
            if version >= 4:
                legacy[1] = 0
            self.assertEqual(expand_graph_search_entry(legacy, version, []), legacy)

    def test_invalid_search_prefixes_are_rejected(self):
        for index in (-1, 1, True, "0", None):
            with self.subTest(index=index), self.assertRaises(ValueError):
                expand_graph_search_entry(["step", 2, 0, 1, index], 5, ["declaration:A."])
        for prefixes in (None, [None], [""], ["chapter:"]):
            with self.subTest(prefixes=prefixes), self.assertRaises(ValueError):
                expand_graph_search_entry(["step", 2, 0, 1, 0], 5, prefixes)


class BookRegistryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.config = site.load_json(site.CONTENT_DIR / "books.json")
        cls.chapters = site.load_json(site.CONTENT_DIR / "chapters.json")["chapters"]
        cls.spine = site.load_json(site.CONTENT_DIR / "textbook_spine.json")
        cls.wiki = site.load_json(site.CONTENT_DIR / "banditrlwiki.json")
        modules = site.scan_lean_tree()
        site.assign_chapters(modules, cls.chapters)
        cls.declarations = [d for m in modules for d in m["declarations"]]

    def registry(self, config=None, wiki=None, declarations=None, verified=False):
        return build_registry(config or self.config, self.chapters, self.spine,
                              wiki or self.wiki, declarations or self.declarations,
                              verified, "fixture-commit")

    def test_explicit_lf_receipt_accepts_eol_only_and_rejects_code_drift(self):
        source = b"def a := 1\n"
        evidence = {"normalization": "utf8-crlf-and-cr-to-lf-only",
                    "production_hashes_lf": {"A.lean": hashlib.sha256(source).hexdigest()}}
        verify_reviewed_module(evidence, "A.lean", source.replace(b"\n", b"\r\n"))
        with self.assertRaisesRegex(ValueError, "module hash drift"):
            verify_reviewed_module(evidence, "A.lean", b"def a := 2\n")
        evidence["normalization"] = "unspecified"
        with self.assertRaisesRegex(ValueError, "normalization"):
            verify_reviewed_module(evidence, "A.lean", source)

    def test_legacy_receipt_retains_raw_byte_check(self):
        source = b"def a := 1\n"
        evidence = {"production_hashes": {"A.lean": hashlib.sha256(source).hexdigest()}}
        verify_reviewed_module(evidence, "A.lean", source)
        with self.assertRaisesRegex(ValueError, "module hash drift"):
            verify_reviewed_module(evidence, "A.lean", source.replace(b"\n", b"\r\n"))

    def test_causal_sampling_declarations_use_current_rebinding(self):
        topic = next(t for t in self.wiki["topics"] if t["id"] == "causal")
        refs = topic["formalization"]["declarations"]
        self.assertFalse(any(r["review_receipt"].endswith("causal-sampling-review.json") for r in refs))
        self.assertEqual(12, sum(r["review_receipt"].endswith("causal-review-rebinding.json") for r in refs))

    def test_one_identity_across_books_preserves_every_indexed_declaration(self):
        registry = self.registry()
        nodes = membership_index(registry)
        self.assertEqual(len(nodes), len(self.declarations))
        shared = [n for n in nodes.values() if len(n["books"]) > 1]
        self.assertTrue(shared)
        rl = next(c for c in registry["chapters"] if c["id"] == "teaching:finite-horizon-rl")
        self.assertTrue(rl["node_ids"])
        for key in rl["node_ids"]:
            self.assertIn("bandit", nodes[key]["books"])
            self.assertIn("reinforcement-learning", nodes[key]["books"])
            self.assertEqual("source", nodes[key]["status"])

    def test_duplicate_canonical_id_fails_before_export(self):
        with self.assertRaisesRegex(ValueError, "duplicate canonical ID"):
            self.registry(declarations=self.declarations + [self.declarations[0]])

    def test_duplicate_books_and_dangling_chapter_refs_are_rejected(self):
        config = copy.deepcopy(self.config)
        config["books"].append(config["books"][0])
        with self.assertRaisesRegex(ValueError, "duplicate book"):
            self.registry(config=config)
        config = copy.deepcopy(self.config)
        config["books"][1]["chapter_refs"].append("teaching:missing")
        with self.assertRaisesRegex(ValueError, "invalid chapter reference"):
            self.registry(config=config)

    def test_invalid_setting_and_case_references_are_rejected(self):
        wiki = copy.deepcopy(self.wiki)
        wiki["topics"][0]["related_cases"].append("unknown-case")
        with self.assertRaisesRegex(ValueError, "unknown related case"):
            self.registry(wiki=wiki)
        wiki = copy.deepcopy(self.wiki)
        wiki["topics"].append(wiki["topics"][0])
        with self.assertRaisesRegex(ValueError, "duplicate topic"):
            self.registry(wiki=wiki)

    def test_gate_changes_evidence_only_not_identity_or_membership(self):
        preview = membership_index(self.registry())
        verified = membership_index(self.registry(verified=True))
        self.assertEqual(preview.keys(), verified.keys())
        for key, node in preview.items():
            other = verified[key]
            self.assertEqual({k: v for k, v in node.items() if k != "status"},
                             {k: v for k, v in other.items() if k != "status"})
            self.assertEqual("stated" if node["status"] == "stated" else "compiled", other["status"])

    def test_unmapped_topics_have_no_claimed_results_or_compiled_counts(self):
        registry = self.registry(verified=True)
        self.assertEqual(10, len(self.wiki["topics"]))
        topic_ids = {t["id"] for t in self.wiki["topics"] if not t.get("formalization")}
        for setting in registry["settings"]:
            if setting["id"] in topic_ids:
                self.assertEqual([], setting["node_ids"])
                self.assertEqual("source-audit-pending", setting["status"])
        method = next(t for t in self.wiki["topics"] if t["id"] == "thompson-bayesian")
        self.assertEqual("method", method["kind"])
        self.assertIn("cross-setting", method["tags"])
        self.assertEqual(12, len(self.wiki["comparison_fields"]))

    def test_source_versions_and_planned_book_boundaries(self):
        books = {b["id"]: b for b in self.config["books"]}
        self.assertEqual(4, len(books))
        self.assertIn("June 27, 2026", books["reinforcement-learning"]["source"]["version"])
        self.assertTrue(books["online-learning"]["source"]["url"].endswith("v10"))
        self.assertIsNone(books["conformal-prediction"]["source"])
        self.assertEqual("source-mapped", books["online-learning"]["status"])
        self.assertEqual("planned", books["conformal-prediction"]["status"])
        self.assertEqual("source-mapped", books["reinforcement-learning"]["status"])

    def test_discounted_optimality_and_counterexample_share_the_rl_route(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        optimal = by_id["teaching:rl-optimality"]
        self.assertTrue(optimal.isdisjoint(by_id["teaching:finite-horizon-rl"]))
        self.assertTrue(optimal.isdisjoint(by_id["teaching:rl-stationary"]))
        for name in ("historyV", "historyQ", "candidate_exists", "simultaneous",
                     "discounted_compare", "ShiftExample.witness", "bounded_criterion"):
            key = "declaration:BanditRLProof.DiscountedRL." + name
            self.assertIn(key, optimal)
            self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_two_round_nonattainment_has_its_own_infinite_action_scope(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        route = by_id["teaching:rl-attainment"]
        self.assertTrue(route.isdisjoint(by_id["teaching:finite-horizon-rl"]))
        for name in ("payoff", "afterFirst", "total", "mean", "exact_sup", "nonattainment"):
            key = "declaration:BanditRLProof.FiniteHorizonRL.TwoRounds." + name
            self.assertIn(key, route)
            self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_stage_control_and_combination_have_distinct_book_routes(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        stage = by_id["teaching:rl-stage-control"]
        self.assertTrue(stage.isdisjoint(by_id["teaching:rl-attainment"]))
        self.assertTrue(stage.isdisjoint(by_id["teaching:finite-horizon-rl"]))
        for name in ("regular", "runQ", "runV", "finite_optimum", "simultaneous_approx",
                     "countable_actions", "countable_states", "finite_selector"):
            key = "declaration:BanditRLProof.StageControl." + name
            self.assertIn(key, stage)
            self.assertEqual(["reinforcement-learning"], nodes[key]["books"])
        for name in ("pair", "translated", "linearCost", "at_shift", "exact_split", "pair_regret"):
            key = "declaration:BanditRL.OnlineCombine." + name
            self.assertIn(key, by_id["teaching:online-combine"])
            self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_discounted_planning_routes_share_the_update_without_duplicate_nodes(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        value = by_id["teaching:rl-value-iteration"]
        policy = by_id["teaching:rl-policy-iteration"]
        self.assertTrue(value.isdisjoint(policy))
        for route, names in (
            (value, ("backup", "sweep", "greedyFor", "backup_contraction", "greedy_loss",
                     "sweep_guarantee", "residual_certificate")),
            (policy, ("evalQ", "improves", "policy_sequence", "improvement_sandwich",
                      "improvement_contraction", "improvement_rate")),
        ):
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL." + name
                self.assertIn(key, route)
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_policy_stopping_primal_and_mixed_have_unique_homes(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-policy-stopping", ("optimalRule", "recurrence_optimal", "fixed_selector_stop")),
            ("rl-primal", ("primalFeasible", "primalCost", "primal_least", "primal_optimum")),
            ("online-mixed", ("radial", "axes", "mixed_play", "component_rates", "mixed_regret")),
        ):
            online = slug == "online-mixed"
            prefix = "BanditRL.OnlineMixed." if online else "BanditRLProof.DiscountedRL."
            for name in names:
                key = "declaration:" + prefix + name
                self.assertIn(key, by_id["teaching:" + slug])
                self.assertEqual(["teaching:" + slug], nodes[key]["chapters"])
                self.assertEqual(["online-learning" if online else "reinforcement-learning"], nodes[key]["books"])

    def test_flow_and_dual_have_unique_rl_homes(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-planning-flow", ("startMass", "start_series", "start_flow", "average_flow",
                                  "flow_identify", "poly_iff")),
            ("rl-planning-dual", ("bestTable", "gap_identity", "dual_optimum",
                                  "recover_random", "recover_max", "recover_optimal")),
        ):
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL." + name
                self.assertIn(key, by_id["teaching:" + slug])
                self.assertEqual(["teaching:" + slug], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_dates_and_expert_prefix_have_unique_homes(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, prefix, book, names in (
            ("rl-stage-dates", "BanditRLProof.StageControl.", "reinforcement-learning",
             ("reverseData", "atStage", "fromLast", "switch_seed", "greedy_dates", "finite_dates")),
            ("online-quantile", "BanditRL.OnlineExperts.", "online-learning",
             ("prefixLaw", "valid_rank", "prefix_KL", "prefix_comparison", "quantile_transfer")),
        ):
            for name in names:
                key = "declaration:" + prefix + name
                self.assertIn(key, by_id["teaching:" + slug])
                self.assertEqual(["teaching:" + slug], nodes[key]["chapters"])
                self.assertEqual([book], nodes[key]["books"])

    def test_kt_and_expert_reduction_have_distinct_homes(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-betting-reduction", ("advice", "outcome", "predict_past", "round_budget",
                                          "copy_pays", "total_budget", "expert_bound")),
            ("online-kt-advice", ("ktBettor", "kt_bets", "kt_pays", "kt_advice_regret",
                                  "kt_rank_results")),
        ):
            for name in names:
                key = "declaration:BanditRL.OnlineExperts." + name
                self.assertIn(key, by_id["teaching:" + slug])
                self.assertEqual(["teaching:" + slug], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_sampling_proof_and_discrete_counterexample_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-model-transfer", ("rowShift", "simulation", "resolvent_bound", "transfer_results")),
            ("rl-empirical-deviation", ("bitSample", "bitRadius", "miss_constant", "bit_results")),
            ("rl-generative-sampling", ("sampledKernel", "row_witness", "rows_event", "sample_results")),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_component_bounds_and_directional_planning_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-component-bounds", ("propagatedShift", "optimal_pair", "shift_step", "component_bounds")),
            ("rl-directional-planning", ("direction_event", "optimal_scaled", "propagated_bound", "crude_results")),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_variance_correction_counterexample_and_bound_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-return-variance", ("returnVariance", "selectionVariance", "tailSpread", "tail_decomposition", "variance_results")),
            ("rl-variance-chain", ("shortChain", "middlePay", "coinChoice", "chain_results")),
            ("rl-weighted-deviations", ("tail_lower", "average_square", "weighted_square", "spread_results")),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_bernstein_and_empirical_comparisons_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-bernstein-direction", ("exp_rational", "bernstein_average", "bernstein_rows", "bernstein_results")),
            ("rl-variance-comparison", ("change_center", "shift_variance", "state_errors", "variation_results")),
            ("rl-empirical-direction", ("empirical_budget", "empirical_results")),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_discounted_rate_and_planning_checks_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-optimal-table-rate', ('propagate_envelope', 'weighted_error', 'rate_results', 'value_sample_results')),
            ('rl-planning-transfer', ('check_recenter', 'cross_error', 'planning_bridge_results')),
            ('rl-fixed-direction-check', ('square_fluctuation', 'fixed_moments', 'fixed_check_results')),
            ('rl-fitted-direction-check', ('cover_three', 'active_order', 'representatives', 'fitted_row', 'fitted_check_results')),
            ('rl-discounted-sample-bound', ('discounted_budget', 'discounted_sample_results', 'lower_selector', 'random_sample_results')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_stagewise_counterexample_has_one_reinforcement_learning_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-horizon-counterexample', ('Hazard.block_prob', 'Hazard.stage_prob', 'Hazard.success', 'Hazard.greedy', 'Hazard.route_loss', 'horizon_results')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.StageControl." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_query_lower_bound_has_one_reinforcement_learning_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-query-lower', ('gap', 'bit_cost', 'compare_laws', 'local_history', 'account', 'query_lower')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.Query." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_binary_comparator_and_shared_potential_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-binary-bets', ('feasible', 'outcome_counts', 'peak_power', 'best_identity', 'binary_peak', 'kt_binary_log')),
            ('online-kt-wealth', ('ktPotential_kl_lower','ktPotential_exp_lower')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineKT." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_regularized_leader_and_kt_penalty_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-leader-balance', ('BanditRL.OnlineLearning.Leader.decisions', 'BanditRL.OnlineLearning.Leader.min_real', 'BanditRL.OnlineLearning.Leader.stability_sum', 'BanditRL.OnlineLearning.Leader.balance', 'BanditRL.OnlineLearning.Leader.real_balance', 'BanditRL.OnlineLearning.Leader.infinite_min')),
            ('online-kt-penalty', ('BanditRL.OnlineKT.solvent', 'BanditRL.OnlineKT.penalty_past', 'BanditRL.OnlineKT.linear_obj', 'BanditRL.OnlineKT.square_choices', 'BanditRL.OnlineKT.representation', 'BanditRL.OnlineKT.penalty_regret')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_bellman_residual_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-bellman-residual', ('residual_step', 'sup_error', 'opt_residual', 'greedy_residual', 'residual_bound', 'finite_residual')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.StageControl." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_optimal_design_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-optimal-design', ('scalar_criterion', 'no_design', 'compact_hull', 'semidefinite', 'seed', 'det_step', 'slope_cap', 'leverage_cap', 'face_size', 'tight_weights', 'optimal_moment', 'compact_design', 'atom', 'sample')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.ExperimentDesign." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fixed_regression_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-fixed-regression', ('gram_pair', 'gram_pd', 'response_loss', 'mix_bound', 'direction', 'tilt_value', 'mix_score', 'radius', 'confidence', 'fixed_design', 'moment', 'cross', 'estimate', 'loss')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_rounded_design_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-rounded-design', ('enumerate_rows', 'quota_bounds', 'evaluation_cap', 'preserve_cap', 'dominates', 'calibration', 'compact_allocation', 'uniform_fit', 'quota', 'allocations', 'validPlan')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fitted_iteration_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-fitted-iteration', ('fit_exists', 'pythagoras', 'fit_iff', 'datedFit_step', 'follows_of_min', 'greedy_tables', 'least_squares', 'inverse_run', 'fitted', 'objective', 'Batch', 'table', 'targets', 'follows', 'reverseFit', 'datedFit')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fresh_regression_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-fresh-regression', ('fresh_noise', 'recover_mean', 'measurable_estimate', 'closed_errors', 'fresh_fit', 'measurable_update', 'measurable_accurate', 'rowLaw', 'backup', 'regStep', 'accurate')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_generative_lsvi_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-generative-lsvi', ('fresh_product', 'write_measurable', 'fitted_terminal', 'fitted_at_step', 'update_future', 'stage_insert', 'joint_envelope', 'measurable_fit', 'stage_measurable', 'suffix_residual', 'suffix_range', 'interval_suffix', 'budget_positive', 'budget_radius', 'conditional_stage', 'all_stages', 'trajectory_eq', 'policy_average', 'efficient_lsvi', 'generative_lsvi', 'closedBackups', 'batchLaw', 'observations', 'fittedAt', 'stageSuccess')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_offline_coverage_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-offline-coverage', ('scale_cap', 'coverage_cap', 'offline_fit', 'covered')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_offline_planning_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-offline-planning', ('repeated_design', 'offline_step', 'offline_adapted', 'measurable_reliable', 'offline_radius', 'offline_residual', 'offline_range', 'extend_offline', 'offline_uniform', 'max_compatible', 'offline_unique', 'offline_planning', 'offline_source', 'dataLaw', 'compatible', 'offlineAt', 'reliable')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_offline_evaluation_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-offline-evaluation', ('complete_split', 'lspe', 'evaluation_error', 'evaluation_average', 'read_measurable', 'read_compatible', 'evaluation_unique', 'evaluation_rate', 'policyRead', 'evaluates', 'completeFor')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_optimal_span_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-optimal-span', ('optimal_meaning', 'closure_span', 'pair_tables', 'pair_shift', 'span_gap', 'optimalSpan', 'scalarPair', 'resetPair')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_sign_testing_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-sign-testing', ('tape_total', 'fair_positive', 'tape_second', 'tape_small', 'separated_output', 'compare_output', 'sign_cost', 'half_success', 'sign_scale', 'signMass', 'tapeMass', 'successAt')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_layered_values_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-layered-values', ('observed_basis', 'special_dot', 'observed_gram', 'layer_coverage', 'amplitude_bounds', 'amplitude_step', 'layer_bounded', 'layer_singletons', 'layer_exists', 'state_lift', 'forced_state', 'layer_return', 'special_value', 'jump_value', 'special_action', 'layer_linear', 'layer_span', 'Layer', 'observedInput', 'layerFeature', 'layerStep', 'amplitude', 'layerMean', 'layerSpec', 'stateOnly', 'policySpan')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_offline_lower_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-offline-lower', ('input_product', 'reward_mean', 'mix_output', 'common_output', 'log_pair', 'log_mean', 'logged_bounds', 'logged_constant', 'encode_rule', 'policy_order', 'fixed_lower', 'Inputs', 'LogData', 'rewardSign', 'layerLog', 'loggedSuccess')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FixedRegression." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_strong_attainment_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-strong-attainment', ('compact_minimum', 'compact_restricted', 'support_radius', 'minimizer_eq', 'carrier_minimum', 'global_minimum', 'real_minimum', 'curvature')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_leader_step_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-leader-step', ('unique_choice', 'split_finite', 'obj_update', 'update_real', 'support_improvement', 'dual_cost', 'add_loss_support', 'ordinary_step', 'proximal_step', 'regularOn', 'stepBounds')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_support_growth_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-support-growth', ('stronglyConvex_minimum_growth', 'stronglyConvex_support_growth', 'stronglyConvex_sourceSubgradient_growth', 'stronglyConvex_iff_sourceSubgradient_growth')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_variable_leader_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-variable-leader', ('cuts_iff', 'radial_bound', 'closed_minimum', 'supported_regular', 'penalty_add', 'penalty_scale', 'prefix_law', 'obj_on_set', 'choices_iff_min', 'choices_available', 'play_restrict', 'aggregate', 'scaled_law', 'added_law', 'variable_regret', 'rate_order', 'rate_total', 'rate_last', 'lipschitz_cost', 'root_regret', 'penaltyLaw', 'supportedLosses', 'scaledPenalty', 'rootRate')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_proximal_leader_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-proximal-leader', ('fixed_bounds', 'centers_succ', 'distance_curvature', 'centers_geometry', 'linear_supported', 'centers_regular', 'centers_initial', 'centers_history', 'centers_extend', 'centers_past', 'centers_path', 'centers_cost', 'centers_regret', 'centers')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_linearized_leader_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-linearized-leader', ('linear_past', 'selected_vec', 'linear_extend', 'linear_run', 'relative_transfer', 'corrections_nonpos', 'dual_chain', 'linear_support', 'linear_transfer', 'linear_cost', 'linearized')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_leader_potential_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-leader-potential', ('restricted_eq', 'linear_objective', 'dual_value', 'dual_real', 'dual_residual', 'dual_identity', 'gap_nonneg', 'smooth_gap', 'zero_value', 'zero_gap', 'singleton_gap', 'singleton_failure', 'played_gap', 'initial_minimum', 'endpoint_change', 'gap_discrepancy', 'gap_repair', 'dualState', 'restrictedPenalty', 'dualValue', 'generalGap')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_ball_leader_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-ball-leader', ('ball_mem', 'nearest_iff', 'clip_inside', 'clip_outside', 'ball_projection', 'ball_square', 'ball_order', 'ball_choices', 'linear_current', 'ball_osd', 'ball_calendar', 'sqrt_two_clip', 'ball_separation', 'radialClip', 'ballPenalty')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_offline_fork_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-offline-fork', ('constant_sample', 'sample_point', 'payoff_range', 'identical_data', 'locked', 'scaled_bound', 'locked_average', 'locked_value', 'initial_value', 'scaled_integrable', 'hist_bound', 'optimal_each', 'best_value', 'paired_return', 'risk_eq', 'offline_lower', 'single_output', 'fair_risk', 'Row', 'lane', 'nextState', 'transition', 'payoff', 'sampleLaw', 'observations', 'risk')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.OfflineFork." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_history_coverage_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-history-coverage', ('start_probability', 'date_probability', 'visits_probability', 'visits_formula', 'ratio_iff', 'singleton_domination', 'visits_le', 'square_transfer', 'point_occupancy', 'point_start', 'point_date', 'first_mass', 'fork_uncovered', 'covers_of_floor', 'tests_force', 'square_iff', 'start', 'atDate', 'visits', 'covers')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.HistoryCoverage." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fitted_control_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-fitted-control', ('maximum_range', 'label_range', 'label_mean', 'square_range', 'error_control', 'zero_error', 'best_attained', 'worst_attained', 'inherent_bound', 'closure_iff', 'empirical_min', 'fitted_sequence', 'uniform_to_sequence', 'label', 'empirical', 'fits', 'error', 'bestError', 'inherent')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.FittedControl." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_finite_ls_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-finite-ls', ('loss_bounds', 'small_exp', 'risk_integrable', 'excess_range', 'excess_mean', 'excess_moments', 'tilt_range', 'tilt_budget', 'tilted_moment', 'product_tail', 'threshold_scale', 'signed_tail', 'outside_measurable', 'outside_bound', 'log_cost', 'simultaneous', 'sum_excess', 'compare_on_event', 'erm_bound', 'all_tests', 'sum_measurable', 'success_measurable', 'marginal_risk', 'excess', 'sumLoss', 'regression', 'risk', 'samples', 'outside')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.FiniteLS." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fitted_guarantee_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-fitted-guarantee', ('residual_orthogonal', 'regression_row', 'common_event', 'allocate', 'score_eq', 'passes_measurable', 'fixed_bound', 'uniform_bound', 'horizon_log', 'fitted_bound', 'logged', 'dataset', 'passes')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.FittedGuarantee." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_countdown_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-countdown', ('mass', 'event_return', 'next_level', 'level_inequality', 'single_visit', 'coverage', 'gain_range', 'optimum', 'down_wait', 'waiting_value', 'loss', 'initial', 'waitAt', 'down', 'step', 'gain', 'transient', 'logging', 'Level', 'Pair')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.Countdown." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_pulse_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-pulse', ('stable', 'member', 'represent', 'table_range', 'selects', 'forced', 'properties', 'realized', 'actual_label', 'waiting_backup', 'moving_backup', 'nearest', 'empirical_path', 'weighted', 'sparse', 'residual_step', 'residual', 'table', 'family', 'rule', 'batch')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.Pulse." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_countdown_failure_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-countdown-failure', ('strict_row', 'unique_step', 'finite_path', 'unique_path', 'miss_power', 'miss_pair', 'missing', 'truncation', 'term_bound', 'comparison_small', 'top_loss', 'propagation', 'log_ceiling', 'statistical', 'approximation', 'guarantee_small', 'fixed_failure', 'finite_failure', 'prefix_probability', 'failure', 'valueLoss', 'comparison', 'guarantee', 'possible')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.CountdownFailure." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fitted_floor_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-fitted-floor', ('bridge', 'atom_loss', 'constant_cost', 'norm_residual', 'initial_gap', 'noisy_sweep', 'integrated_loss', 'policy_bound', 'split_cost', 'learned')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.DiscountedRL.FittedFloor." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_mirror_leader_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-mirror-leader', ('scaled_choice', 'leader_gradient', 'update_state', 'mirror_move', 'mirror_init', 'same_paths', 'common_gradient', 'quadratic_leaders', 'half_gradient', 'mirror_square', 'mirror_single', 'quadratic_paths', 'shift_failure', 'mirrorChoices', 'mirrorPath')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_local_split_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-local-split', ('split_grad', 'split_hessian', 'split_curved', 'split_cost', 'split_domain', 'split_first', 'split_last', 'split_square', 'split_mirror', 'split_play', 'split_failure', 'curved', 'localCost', 'splitPenalty')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_local_norms_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-local-norms', ('line_remainder', 'invert_positive', 'local_square', 'segment_remainder', 'local_step', 'constrained_gain', 'mirror_gain', 'stability_transfer', 'two_segments', 'local_regret')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_entropy_edge_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-entropy-edge', ('continuous_first', 'boundary_lower', 'vertex_mass', 'vertex_value', 'small_mass', 'closed_comparator', 'arbitrary_diameter', 'singleton_diameter')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEntropy.KLBoundary." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_gibbs_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-gibbs', ('softmax_mass', 'log_probability', 'log_gap', 'gibbs_maximum', 'log_derivative', 'softmax_odds', 'mirror_entropy', 'normalized_weight', 'entropy_update')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEntropy.KLBoundary." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_entropic_leader_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-entropic-leader', ('eg_mass', 'history_scores', 'scaled_gap', 'entropy_range', 'entropy_cost', 'eg_choice', 'entropy_transfer', 'variable_entropy', 'scale_pos', 'scale_mono', 'prefix_cost', 'anytime_entropy', 'egScores', 'egPredict', 'egScale')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEntropy.KLBoundary." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_weighted_leader_has_one_owner(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-weighted-leader', ('atom_positive', 'orthant_gap', 'slope_formula', 'slope_inverse', 'tilt_positive', 'tilt_identity', 'raw_minimum', 'tilt_segment', 'weighted_square', 'entropy_curvature', 'exponential_remainder', 'tilt_cost', 'weighted_cost', 'weighted_regret', 'rawTilt', 'entropySlope')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEntropy.KLBoundary." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_adahedge_has_one_owner_per_stage(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-gap-recurrence', ('BanditRL.OnlineAdaptiveEnergy.step_square', 'BanditRL.OnlineAdaptiveEnergy.prefix_square', 'BanditRL.OnlineAdaptiveEnergy.recurrence_bound', 'BanditRL.OnlineAdaptiveEnergy.negative_coefficient', 'BanditRL.OnlineAdaptiveEnergy.scaled_prefix', 'BanditRL.OnlineAdaptiveEnergy.parameter_bound', 'BanditRL.OnlineAdaptiveEnergy.conditional_regret', 'BanditRL.OnlineAdaptiveEnergy.stepCondition')),
            ('online-mix-charge', ('BanditRL.OnlineEntropy.KLBoundary.mix_mass', 'BanditRL.OnlineEntropy.KLBoundary.zero_linear', 'BanditRL.OnlineEntropy.KLBoundary.zero_maximum', 'BanditRL.OnlineEntropy.KLBoundary.positive_gap', 'BanditRL.OnlineEntropy.KLBoundary.mix_maximum', 'BanditRL.OnlineEntropy.KLBoundary.mix_ratio', 'BanditRL.OnlineEntropy.KLBoundary.mix_difference', 'BanditRL.OnlineEntropy.KLBoundary.centered_decrease', 'BanditRL.OnlineEntropy.KLBoundary.mean_bounds', 'BanditRL.OnlineEntropy.KLBoundary.zero_charge', 'BanditRL.OnlineEntropy.KLBoundary.charge_bounds', 'BanditRL.OnlineEntropy.KLBoundary.mixPoint', 'BanditRL.OnlineEntropy.KLBoundary.mixValue', 'BanditRL.OnlineEntropy.KLBoundary.mixCharge')),
            ('online-adahedge', ('BanditRL.OnlineEntropy.KLBoundary.ada_history', 'BanditRL.OnlineEntropy.KLBoundary.ada_invariant', 'BanditRL.OnlineEntropy.KLBoundary.ada_caps', 'BanditRL.OnlineEntropy.KLBoundary.ada_sum', 'BanditRL.OnlineEntropy.KLBoundary.ada_trace', 'BanditRL.OnlineEntropy.KLBoundary.ada_potential', 'BanditRL.OnlineEntropy.KLBoundary.ada_data', 'BanditRL.OnlineEntropy.KLBoundary.ada_bounds', 'BanditRL.OnlineEntropy.KLBoundary.ada_tuned', 'BanditRL.OnlineEntropy.KLBoundary.adaScore', 'BanditRL.OnlineEntropy.KLBoundary.adaScale', 'BanditRL.OnlineEntropy.KLBoundary.adaPlay')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_linear_tree_and_backup_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-linear-tree', ('BanditRLProof.LinearTree.decay_pos', 'BanditRLProof.LinearTree.decay_step', 'BanditRLProof.LinearTree.fresh_carry', 'BanditRLProof.LinearTree.fresh_bound', 'BanditRLProof.LinearTree.competitor_abs', 'BanditRLProof.LinearTree.competitor_upper', 'BanditRLProof.LinearTree.special_score', 'BanditRLProof.LinearTree.greedy_margins', 'BanditRLProof.LinearTree.test_separated', 'BanditRLProof.LinearTree.score_failure', 'BanditRLProof.LinearTree.decay', 'BanditRLProof.LinearTree.separated', 'BanditRLProof.LinearTree.carryVec', 'BanditRLProof.LinearTree.treeFeature', 'BanditRLProof.LinearTree.treeScore', 'BanditRLProof.LinearTree.testPair')),
            ('rl-tree-backup', ('BanditRLProof.LinearTree.repeated_score', 'BanditRLProof.LinearTree.repeat_failure', 'BanditRLProof.LinearTree.off_path_upper', 'BanditRLProof.LinearTree.off_gap', 'BanditRLProof.LinearTree.backup_failure', 'BanditRLProof.LinearTree.live_value', 'BanditRLProof.LinearTree.live_next', 'BanditRLProof.LinearTree.live_backup', 'BanditRLProof.LinearTree.treeNext', 'BanditRLProof.LinearTree.treeMean', 'BanditRLProof.LinearTree.treeBackup', 'BanditRLProof.LinearTree.live')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_layered_tree_repair_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-common-tree', ('BanditRLProof.LinearTree.live_iff', 'BanditRLProof.LinearTree.preserved_path', 'BanditRLProof.LinearTree.terminal_max', 'BanditRLProof.LinearTree.complete_equation', 'BanditRLProof.LinearTree.stopping_test', 'BanditRLProof.LinearTree.quiet_query', 'BanditRLProof.LinearTree.probe_means', 'BanditRLProof.LinearTree.listed', 'BanditRLProof.LinearTree.completeNext', 'BanditRLProof.LinearTree.completeMean', 'BanditRLProof.LinearTree.referenceNext', 'BanditRLProof.LinearTree.referenceMean')),
            ('rl-adjusted-tree', ('BanditRLProof.LinearTree.listed_next', 'BanditRLProof.LinearTree.change_bounds', 'BanditRLProof.LinearTree.adjusted_equation', 'BanditRLProof.LinearTree.reference_gap', 'BanditRLProof.LinearTree.depth_bound', 'BanditRLProof.LinearTree.adjustedMean')),
            ('rl-tree-optimal-value', ('BanditRLProof.LinearTree.view_next', 'BanditRLProof.LinearTree.path_backup', 'BanditRLProof.LinearTree.optimal_scores', 'BanditRLProof.LinearTree.root_scores', 'BanditRLProof.LinearTree.PathState', 'BanditRLProof.LinearTree.view', 'BanditRLProof.LinearTree.encode', 'BanditRLProof.LinearTree.pathNext', 'BanditRLProof.LinearTree.adjustedMDP')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_root_policy_and_exposure_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-tree-identification', ('BanditRLProof.LinearTree.action_loss', 'BanditRLProof.LinearTree.majority_unique', 'BanditRLProof.LinearTree.identify_root', 'BanditRLProof.LinearTree.mostLikely')),
            ('rl-tree-exposure', ('BanditRLProof.LinearTree.hits_eq', 'BanditRLProof.LinearTree.excess_count', 'BanditRLProof.LinearTree.last_signal', 'BanditRLProof.LinearTree.exposed_size', 'BanditRLProof.LinearTree.outside_exposed', 'BanditRLProof.LinearTree.transcript_cover', 'BanditRLProof.LinearTree.retry', 'BanditRLProof.LinearTree.hits', 'BanditRLProof.LinearTree.exposed')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_adaptive_gaussian_search_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-gaussian-test', ('BanditRLProof.LowerBounds.density_contrast', 'BanditRLProof.LowerBounds.midpoint_product', 'BanditRLProof.LowerBounds.unit_affinity', 'BanditRLProof.LowerBounds.bounded_contrast', 'BanditRLProof.LowerBounds.unit_test', 'BanditRLProof.LowerBounds.affinity')),
            ('rl-adaptive-search', ('BanditRLProof.LowerBounds.unit_integrable', 'BanditRLProof.LowerBounds.recovery_regular', 'BanditRLProof.LowerBounds.shift_integral', 'BanditRLProof.LowerBounds.integrated_total', 'BanditRLProof.LowerBounds.search_step', 'BanditRLProof.LowerBounds.adaptive_sum', 'BanditRLProof.LowerBounds.seeded_sum', 'BanditRLProof.LowerBounds.SearchRule', 'BanditRLProof.LowerBounds.recovery')),
            ('rl-tree-query-bound', ('BanditRLProof.LinearTree.model_reply', 'BanditRLProof.LinearTree.tree_total', 'BanditRLProof.LinearTree.budget_arithmetic', 'BanditRLProof.LinearTree.tree_budget', 'BanditRLProof.LinearTree.LayerQuery', 'BanditRLProof.LinearTree.nextReply', 'BanditRLProof.LinearTree.meanReply')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_layer_policy_and_sign_packing_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-tree-policy-budget', ('BanditRLProof.LinearTree.scan_measurable', 'BanditRLProof.LinearTree.measurable_majority', 'BanditRLProof.LinearTree.transfer_acceptance', 'BanditRLProof.LinearTree.policy_budget', 'BanditRLProof.LinearTree.firstMajority', 'BanditRLProof.LinearTree.report', 'BanditRLProof.LinearTree.acceptance')),
            ('rl-sign-packing', ('BanditRLProof.LinearTree.overlap_moment', 'BanditRLProof.LinearTree.extend_words', 'BanditRLProof.LinearTree.direction_dot', 'BanditRLProof.LinearTree.normalized', 'BanditRLProof.LinearTree.separated_words', 'BanditRLProof.LinearTree.signBit', 'BanditRLProof.LinearTree.overlap', 'BanditRLProof.LinearTree.direction')),
            ('rl-packed-tree-bound', ('BanditRLProof.LinearTree.packed_count', 'BanditRLProof.LinearTree.absorb_factor', 'BanditRLProof.LinearTree.budget_scale', 'BanditRLProof.LinearTree.packed_lower', 'BanditRLProof.LinearTree.packedCount')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_group_duality_and_switch_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-grouped-norm', ('BanditRL.OnlineLearning.GroupNorm.skew_norm', 'BanditRL.OnlineLearning.GroupNorm.skew_failure', 'BanditRL.OnlineLearning.GroupNorm.shrink_one', 'BanditRL.OnlineLearning.GroupNorm.coordinate_mono', 'BanditRL.OnlineLearning.GroupNorm.grouped_norm', 'BanditRL.OnlineLearning.GroupNorm.normLaw', 'BanditRL.OnlineLearning.GroupNorm.grouped', 'BanditRL.OnlineLearning.GroupNorm.absoluteSymmetry', 'BanditRL.OnlineLearning.GroupNorm.skewSize')),
            ('online-grouped-dual', ('BanditRL.OnlineLearning.GroupNorm.support_attained', 'BanditRL.OnlineLearning.GroupNorm.grouped_dual', 'BanditRL.OnlineLearning.GroupNorm.supportValue')),
            ('online-ada-switch', ('BanditRL.OnlineEntropy.KLBoundary.shared_bound', 'BanditRL.OnlineEntropy.KLBoundary.first_charge', 'BanditRL.OnlineEntropy.KLBoundary.switch_response', 'BanditRL.OnlineEntropy.KLBoundary.two_cost_formula', 'BanditRL.OnlineEntropy.KLBoundary.cost_reversal', 'BanditRL.OnlineEntropy.KLBoundary.switchCost', 'BanditRL.OnlineEntropy.KLBoundary.twoCost')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_group_regression_and_balanced_scale_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-group-regression', ('BanditRL.OnlineLearning.GroupNorm.loss_tangent', 'BanditRL.OnlineLearning.GroupNorm.linear_gap', 'BanditRL.OnlineLearning.GroupNorm.quadratic_play', 'BanditRL.OnlineLearning.GroupNorm.first_pair', 'BanditRL.OnlineLearning.GroupNorm.scalar_prediction', 'BanditRL.OnlineLearning.GroupNorm.prediction_small', 'BanditRL.OnlineLearning.GroupNorm.regression_path', 'BanditRL.OnlineLearning.GroupNorm.root_step', 'BanditRL.OnlineLearning.GroupNorm.prediction_total', 'BanditRL.OnlineLearning.GroupNorm.log_factor', 'BanditRL.OnlineLearning.GroupNorm.excess_gap', 'BanditRL.OnlineLearning.GroupNorm.tuned_failure', 'BanditRL.OnlineLearning.GroupNorm.lossSlope', 'BanditRL.OnlineLearning.GroupNorm.paired', 'BanditRL.OnlineLearning.GroupNorm.groupPlay', 'BanditRL.OnlineLearning.GroupNorm.groupScore', 'BanditRL.OnlineLearning.GroupNorm.groupGap', 'BanditRL.OnlineLearning.GroupNorm.oneFeature', 'BanditRL.OnlineLearning.GroupNorm.exactFit')),
            ('online-balanced-scale', ('BanditRL.OnlineLearning.GroupNorm.exponent_large', 'BanditRL.OnlineLearning.GroupNorm.factor_value', 'BanditRL.OnlineLearning.GroupNorm.balanced_identity', 'BanditRL.OnlineLearning.GroupNorm.corrected_tuning', 'BanditRL.OnlineLearning.GroupNorm.groupExponent', 'BanditRL.OnlineLearning.GroupNorm.groupCoefficient', 'BanditRL.OnlineLearning.GroupNorm.balancedScale')),
            ('online-quadratic-groups', ('BanditRL.OnlineLearning.GroupNorm.energy_difference', 'BanditRL.OnlineLearning.GroupNorm.scaled_energy', 'BanditRL.OnlineLearning.GroupNorm.terminal_energy', 'BanditRL.OnlineLearning.GroupNorm.increment_cost', 'BanditRL.OnlineLearning.GroupNorm.energy_step', 'BanditRL.OnlineLearning.GroupNorm.quadratic_regret', 'BanditRL.OnlineLearning.GroupNorm.maximum_regret', 'BanditRL.OnlineLearning.GroupNorm.two_group_regret', 'BanditRL.OnlineLearning.GroupNorm.columnEnergy')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_relative_smoothness_and_weight_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-smooth-relative', ('BanditRL.OnlineLearning.GroupNorm.directional_change', 'BanditRL.OnlineLearning.GroupNorm.segment_compare', 'BanditRL.OnlineLearning.GroupNorm.smooth_remainder', 'BanditRL.OnlineLearning.GroupNorm.quadratic_test', 'BanditRL.OnlineLearning.GroupNorm.smooth_gradient', 'BanditRL.OnlineLearning.GroupNorm.negative_square', 'BanditRL.OnlineLearning.GroupNorm.smoothRelative')),
            ('online-smooth-criterion', ('BanditRL.OnlineLearning.GroupNorm.vanishing_step', 'BanditRL.OnlineLearning.GroupNorm.model_lower', 'BanditRL.OnlineLearning.GroupNorm.norm_comparison', 'BanditRL.OnlineLearning.GroupNorm.model_derivative', 'BanditRL.OnlineLearning.GroupNorm.model_lipschitz', 'BanditRL.OnlineLearning.GroupNorm.model_smooth', 'BanditRL.OnlineLearning.GroupNorm.upperModel')),
            ('online-orthant-weights', ('BanditRL.OnlineLearning.GroupNorm.orthant_scale', 'BanditRL.OnlineLearning.GroupNorm.orthant_add', 'BanditRL.OnlineLearning.GroupNorm.orthant_square', 'BanditRL.OnlineLearning.GroupNorm.sublinear_touch', 'BanditRL.OnlineLearning.GroupNorm.orthant_weights', 'BanditRL.OnlineLearning.GroupNorm.squareOrthant', 'BanditRL.OnlineLearning.GroupNorm.orthantTriangle')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_grouped_smoothness_and_power_norm_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-grouped-smooth', ('BanditRL.OnlineLearning.GroupNorm.square_upper', 'BanditRL.OnlineLearning.GroupNorm.weight_tangent', 'BanditRL.OnlineLearning.GroupNorm.size_change', 'BanditRL.OnlineLearning.GroupNorm.weighted_columns', 'BanditRL.OnlineLearning.GroupNorm.group_model', 'BanditRL.OnlineLearning.GroupNorm.grouped_smooth', 'BanditRL.OnlineLearning.GroupNorm.squareSmooth')),
            ('online-power-size', ('BanditRL.OnlineLearning.GroupNorm.power_piLp', 'BanditRL.OnlineLearning.GroupNorm.power_norm', 'BanditRL.OnlineLearning.GroupNorm.power_square', 'BanditRL.OnlineLearning.GroupNorm.orthant_half', 'BanditRL.OnlineLearning.GroupNorm.power_orthant', 'BanditRL.OnlineLearning.GroupNorm.powerSize')),
            ('online-weighted-power', ('BanditRL.OnlineLearning.GroupNorm.power_pair', 'BanditRL.OnlineLearning.GroupNorm.power_weight_sum', 'BanditRL.OnlineLearning.GroupNorm.power_increment_sum', 'BanditRL.OnlineLearning.GroupNorm.weighted_endpoint', 'BanditRL.OnlineLearning.GroupNorm.weighted_power', 'BanditRL.OnlineLearning.GroupNorm.powerEnergy')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_real_power_curvature_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-power-line', ('BanditRL.OnlineLearning.GroupNorm.absolute_square_power', 'BanditRL.OnlineLearning.GroupNorm.absolute_power_derivative', 'BanditRL.OnlineLearning.GroupNorm.origin_weight', 'BanditRL.OnlineLearning.GroupNorm.weight_derivative', 'BanditRL.OnlineLearning.GroupNorm.line_power', 'BanditRL.OnlineLearning.GroupNorm.powerSlope', 'BanditRL.OnlineLearning.GroupNorm.powerCharge')),
            ('online-power-curvature', ('BanditRL.OnlineLearning.GroupNorm.energy_positive', 'BanditRL.OnlineLearning.GroupNorm.through_origin', 'BanditRL.OnlineLearning.GroupNorm.square_line_derivative', 'BanditRL.OnlineLearning.GroupNorm.zero_line_curvature', 'BanditRL.OnlineLearning.GroupNorm.powered_charge', 'BanditRL.OnlineLearning.GroupNorm.second_bound', 'BanditRL.OnlineLearning.GroupNorm.line_curvature', 'BanditRL.OnlineLearning.GroupNorm.squareSlope')),
            ('online-group-power', ('BanditRL.OnlineLearning.GroupNorm.slope_growth', 'BanditRL.OnlineLearning.GroupNorm.power_upper', 'BanditRL.OnlineLearning.GroupNorm.power_functional', 'BanditRL.OnlineLearning.GroupNorm.single_power_smooth', 'BanditRL.OnlineLearning.GroupNorm.half_smooth', 'BanditRL.OnlineLearning.GroupNorm.group_power_smooth', 'BanditRL.OnlineLearning.GroupNorm.halfGroupPower')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_power_regression_bound_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('online-play-model', ('BanditRL.OnlineLearning.GroupNorm.block_norm', 'BanditRL.OnlineLearning.GroupNorm.column_linear', 'BanditRL.OnlineLearning.GroupNorm.play_pair', 'BanditRL.OnlineLearning.GroupNorm.play_linear', 'BanditRL.OnlineLearning.GroupNorm.play_model', 'BanditRL.OnlineLearning.GroupNorm.blockSize')),
            ('online-power-regret', ('BanditRL.OnlineLearning.GroupNorm.block_holder', 'BanditRL.OnlineLearning.GroupNorm.block_end', 'BanditRL.OnlineLearning.GroupNorm.block_change', 'BanditRL.OnlineLearning.GroupNorm.block_step', 'BanditRL.OnlineLearning.GroupNorm.power_regret', 'BanditRL.OnlineLearning.GroupNorm.feature_maximum', 'BanditRL.OnlineLearning.GroupNorm.power_maximum', 'BanditRL.OnlineLearning.GroupNorm.blockPotential')),
            ('online-balanced-regret', ('BanditRL.OnlineLearning.GroupNorm.block_sum_le', 'BanditRL.OnlineLearning.GroupNorm.block_uniform', 'BanditRL.OnlineLearning.GroupNorm.tuned_regret', 'BanditRL.OnlineLearning.GroupNorm.columnSum')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_prefix_cost_and_explore_commit_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ('rl-prefix-confidence', ('BanditRLProof.RL.Exploration.radius_eq', 'BanditRLProof.RL.Exploration.prefix_tail', 'BanditRLProof.RL.Exploration.prefix_family', 'BanditRLProof.RL.Exploration.fixed_confidence', 'BanditRLProof.RL.Exploration.all_prefixes', 'BanditRLProof.RL.Exploration.observed_confidence', 'BanditRLProof.RL.Exploration.bookRadius')),
            ('rl-exploration-cost', ('BanditRLProof.RL.Exploration.optimal_gap', 'BanditRLProof.RL.Exploration.exact_cost', 'BanditRLProof.RL.Exploration.rounded_cost', 'BanditRLProof.RL.Exploration.two_gaps', 'BanditRLProof.RL.Exploration.tie_selection', 'BanditRLProof.RL.Exploration.threshold_interval', 'BanditRLProof.RL.Exploration.ceiling_failure', 'BanditRLProof.RL.Exploration.sampleThreshold')),
            ('rl-explore-commit-bound', ('BanditRLProof.RL.Exploration.threshold_radius', 'BanditRLProof.RL.Exploration.empirical_prefix', 'BanditRLProof.RL.Exploration.identify', 'BanditRLProof.RL.Exploration.explore_bound', 'BanditRLProof.RL.Exploration.round_robin_path', 'BanditRLProof.RL.Exploration.round_robin_bound', 'BanditRLProof.RL.Exploration.exploreCommit', 'BanditRLProof.RL.Exploration.selectedArm')),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_ucb_count_policy_bounds_regret_teaching_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-prior-counts", (
                "initial_count", "reindex_counts", "post_counts",
                "extra_endpoint", "sqrt_counts", "post_bound",
                "countWeight", "postSum",
            )),
            ("rl-index-policy", (
                "run_counts", "index_prefix", "initial_play",
                "maximizing_play", "run_policy", "optimistic_gap",
                "ucbStep", "ucbState", "ucbRun",
                "indexAt", "followsIndex",
            )),
            ("rl-index-bounds", (
                "charge_count", "pulls_bound", "gap_bound",
                "width_sum", "free_bound", "chargedPath",
                "logBudget", "gapCharge",
            )),
            ("rl-index-regret", (
                "bounded_gaps", "budget_pos", "index_regret",
                "run_regret", "compare_logs", "rate_compare",
                "rate_regret", "indexLimit", "rateLimit",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.Exploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_linucb_rule_and_small_noise_counterexample_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-linucb-rule", (
                "ridge_expand", "square_gap", "unique_ridge",
                "maximum_exists", "causal_policy", "follows",
                "ridgeLoss",
            )),
            ("rl-linucb-scale", (
                "one_choice", "no_noise", "small_scale",
                "first_obstruction", "allowed", "signal",
                "paid", "initial", "value",
                "chosen", "expense",
            )),
            ("rl-linucb-failure", (
                "optimal_design", "conditional_law", "schedule_pos",
                "initial_score", "first_forced", "both_fail",
                "binary", "schedule", "plays",
                "cumulative", "allowance",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.LinUCB." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_linucb_ellipsoid_potential_and_regret_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-linucb-region", (
                "band", "attain", "region",
            )),
            ("rl-linucb-potential", (
                "width_square", "growth", "normalize_det",
                "potential", "widthAt", "logCost",
            )),
            ("rl-linucb-regret", (
                "transfer_clip", "clipped", "square_clip",
                "total", "covered", "lossAt",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.LinUCB." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_adapted_and_predictable_self_normalization_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, namespace, names in (
            ("rl-adapted-design", "BanditRLProof.RL.AdaptedDesign.", (
                "fresh_second", "sign_law", "timing",
                "threshold", "excess", "failure",
                "draw", "direction", "energy",
                "paired", "ceilingAt",
            )),
            ("rl-predictable-crossing", "BanditRLProof.RL.SelfNormalized.", (
                "padded_sum", "freeze", "prefix_measurable",
                "crossing",
            )),
            ("rl-predictable-self-normalized", "BanditRLProof.RL.SelfNormalized.", (
                "uniform",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + namespace + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_linucb_radius_and_simultaneous_coverage_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-linucb-radius", (
                "radius_comparison", "local_coverage", "radiusSq",
            )),
            ("rl-linucb-confidence", (
                "coverage_measurable", "all_coverage",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.LinUCB." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_online_fenchel_conjugacy_and_recovery_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-fenchel-shape", (
                "fenchel_cap", "fenchel_shape", "fenchel_ne_bot",
                "fenchel_of_bottom", "fenchel_of_top", "fenchel_proper",
            )),
            ("online-fenchel-recovery", (
                "exact_recovery", "failed_recovery", "well",
            )),
            ("online-fenchel-contact", (
                "fenchel_contact", "fenchel_exchange",
            )),
            ("online-fenchel-domain", (
                "fenchel_domain", "exp_strict_peak", "exp_conjugate",
            )),
            ("online-fenchel-losses", (
                "bounded_slope", "linear_conjugate", "hinge_conjugate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_dual_size_and_norm_conjugate_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-dual-size", (
                "dual_bounds", "dual_norm_law", "euclidean_dual",
                "prescribed_radius", "dualSize",
            )),
            ("online-fenchel-norm", (
                "squared_norm_conjugate", "norm_conjugate",
            )),
            ("online-fenchel-affine", (
                "scaled_cap", "affine_conjugate", "conjugate_antitone",
            )),
            ("online-fenchel-radial", (
                "radial_conjugate",
            )),
            ("online-dual-lipschitz", (
                "support_difference", "dual_lipschitz",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_fenchel_powers_minima_and_dual_correction_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-fenchel-power", (
                "half_line_power_conjugate", "young_from_half_line", "positivePower",
            )),
            ("online-fenchel-lagrange", (
                "fixed_lagrange_infimum",
            )),
            ("online-fenchel-minimum", (
                "minimum_support",
            )),
            ("online-dual-direction", (
                "corrected_direction", "reversed_direction_fails",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_strong_smooth_duality_and_carrier_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-dual-involution", (
                "normLaw_convex", "dual_involution",
            )),
            ("online-fenchel-tilt", (
                "support_iff_tilt", "support_distance", "tilted_maximum",
                "quadraticSupports",
            )),
            ("online-dual-regularity", (
                "dual_regularity", "smoothConjugate",
            )),
            ("online-dual-recovery", (
                "recover_quadratic",
            )),
            ("online-dual-carrier", (
                "nearby_support", "carrier_growth", "extend_supports",
                "curvature_from_supports", "curvature_duality", "supportCurvature",
            )),
            ("online-dual-edge", (
                "edge_geometry", "edge_counterexample", "edgeCost",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_mirror_update_projection_and_strict_attainment_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-mirror-update", (
                "restricted_domain", "restriction_closed", "restriction_geometry",
                "mirror_support", "mirror_update",
            )),
            ("online-ball-conjugate", (
                "clipped_support", "ball_conjugate",
            )),
            ("online-bregman-projection", (
                "strict_divergence", "projection_unique", "bregmanProjection",
            )),
            ("online-strict-attainment", (
                "sphere_gap", "strict_sublevel_compact", "constrained_attainment",
                "split_minimum",
            )),
            ("online-mirror-two-step", (
                "restricted_attainment", "interior_difference", "two_step_update",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_chords_orthant_and_radius_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-strict-chord", (
                "chord_iff", "strict_tangent",
            )),
            ("online-strong-gap", (
                "chord_strong", "strong_gap",
            )),
            ("online-square-step", (
                "half_square_gap", "square_step",
            )),
            ("online-radius-failure", (
                "disk_linear_optimum", "actual_radius", "radius_failure",
            )),
            ("online-orthant-gap", (
                "nonnegative_interior", "entropy_strict", "entropy_asymmetry",
                "orthant_gap",
            )),
            ("online-affine-gap", (
                "affine_gap", "three_point_affine",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_mirror_protocol_and_adaptive_regret_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-mirror-protocol", (
                "linear_choice_iff", "mirror_protocol", "mirrorCandidates",
                "mirrorTrace",
            )),
            ("online-mirror-interior", (
                "support_ray", "step_interior", "stays_interior",
                "mirrorInterior", "mirrorDomain",
            )),
            ("online-mirror-attainment", (
                "step_ready", "mirrorModel",
            )),
            ("online-mirror-bound", (
                "mirror_variation", "dual_penalty", "mirror_bound",
            )),
            ("online-mirror-play", (
                "mirror_plays", "plays_bound", "mirrorPlays",
            )),
            ("online-mirror-regret", (
                "mirror_weighted_sum", "mirror_constant_sum", "trace_regret",
            )),
            ("online-mirror-adaptive", (
                "mirror_rate_pos", "mirror_root_sum", "mirror_adaptive_step",
                "adaptive_trace", "mirrorRate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_taylor_endpoint_and_mirror_local_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-taylor-segment", (
                "line_remainder_on", "segment_remainder_on", "open_remainder",
            )),
            ("online-taylor-endpoint", (
                "support_continuous", "endpoint_remainder",
            )),
            ("online-hessian-metric", (
                "hessian_symmetric", "metric_norm", "local_metric",
                "hessianSize",
            )),
            ("online-mirror-boundary", (
                "local_boundary",
            )),
            ("online-mirror-local", (
                "local_charge", "mirror_gain_on", "local_mirror",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_internal_volume_uniform_and_product_cover_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-internal-cover", (
                "internal_cover",
            )),
            ("rl-volume-cover", (
                "finite_packing", "finite_separated_net", "separated_volume",
                "volume_cover",
            )),
            ("rl-uniform-gap", (
                "uniform_contractions", "uniformGap",
            )),
            ("rl-product-cover", (
                "product_cover",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.Covering." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_symmetry_inverse_perturbation_and_optimistic_cover_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-symmetric-dimension", (
                "symmetric_dimension",
            )),
            ("rl-inverse-geometry", (
                "dot_bound", "inverse_action", "frobenius_columns",
                "inverse_geometry",
            )),
            ("rl-score-perturbation", (
                "frobenius_quadratic", "root_gap", "score_perturbation",
            )),
            ("rl-optimistic-cover", (
                "log_product_estimate", "max_clip_dist", "three_scales",
                "clipped_maximum", "parameter_log", "value_cover",
                "valueSet",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.Covering." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_noise_diagonal_energy_proxy_and_uniform_net_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-noise-diagonal", (
                "spike_null", "diagonal_excess", "diagonal_failure",
                "spike",
            )),
            ("rl-score-energy", (
                "score_energy",
            )),
            ("rl-conditional-proxy", (
                "conditional_proxy",
            )),
            ("rl-uniform-net", (
                "one_path", "finite_intersection", "path_extension",
                "simultaneous",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.UniformNoise." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_closed_family_linear_residual_and_stage_confidence_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-closed-family", (
                "closed_family",
            )),
            ("rl-linear-residual", (
                "conditional_distance", "residual_control",
            )),
            ("rl-ridge-prefix", (
                "prefix_log", "prefix_confidence", "radius",
            )),
            ("rl-stage-confidence", (
                "minimum_net", "scale_bounds", "entropy_scale",
                "stage_confidence", "scale",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.StageConfidence." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_radius_growth_finite_class_and_q_failure_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-radius-growth", (
                "envelope_log", "entropy_growth", "radius_growth",
            )),
            ("rl-growing-regularizer", (
                "growing_regularizer",
            )),
            ("rl-finite-loss", (
                "sum_scale", "single_loss", "finite_class",
                "deviation",
            )),
            ("rl-q-failure", (
                "small_radius", "q_failure", "qLoss",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.UniformLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_internal_weight_net_transfer_and_q_uniform_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-q-stability", (
                "prediction_gap", "sup_gap", "loss_stability",
                "weights",
            )),
            ("rl-deviation-transfer", (
                "deviation_transfer",
            )),
            ("rl-weight-net", (
                "pair_net",
            )),
            ("rl-q-uniform", (
                "q_uniform", "qRadius",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.UniformLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tie_selection_sampling_and_v_failure_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-tie-selection", (
                "score_selection", "level",
            )),
            ("rl-state-collision", (
                "state_collision", "uniformPairs",
            )),
            ("rl-tie-overfit", (
                "tie_loss", "tie_mean", "score_fit",
                "repeatedLaw", "vLoss", "tieFeature",
                "tiePolicy",
            )),
            ("rl-v-failure", (
                "v_small", "tie_threshold", "v_failure",
                "vRadius",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.UniformLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_feature_union_simultaneous_event_and_singleton_rates_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-q-scale", (
                "shrinking_radius", "scale_q",
            )),
            ("rl-v-scale", (
                "union_scale_limit", "scale_v", "unionVScale",
            )),
            ("rl-simultaneous-event", (
                "simultaneous",
            )),
            ("rl-feature-union", (
                "feature_union",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.UniformLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_q_order_union_rate_and_sparse_feature_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-q-order", (
                "log_budget", "q_rate", "qScale",
            )),
            ("rl-union-rate", (
                "union_rate",
            )),
            ("rl-subset-count", (
                "binomial_term", "count_subsets", "choices",
            )),
            ("rl-sparse-union", (
                "sparse_union", "sparseRadius",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.UniformLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_online_lambert_limit_shifts_and_both_bounds_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-lambert-identities", (
                "lambert_identities", "lambert_powers",
            )),
            ("online-lambert-limit", (
                "lambert_unbounded", "lambert_limit",
            )),
            ("online-lambert-family", (
                "lambert_family",
            )),
            ("online-lambert-bounds", (
                "exponential_bridge", "lambert_two_thirds", "lambert_sandwich",
                "exact_crossing",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_square_optimizer_quotient_and_window_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-square-scale", (
                "square_rescale", "square_strict",
            )),
            ("online-square-optimizer", (
                "square_stationary", "square_standard", "square_optimizer",
            )),
            ("online-square-quotient", (
                "square_quotient",
            )),
            ("online-square-window", (
                "square_penalty", "square_window",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_choose_tail_and_even_endpoints_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-tail-shift", (
                "shift_decrease", "tailShift",
            )),
            ("online-tail-denominator", (
                "denominator_form", "denominator_pos", "denominator_top",
                "tail_step", "tailDenom",
            )),
            ("online-choose-tail", (
                "choose_split", "choose_upper_tail", "chooseTail",
            )),
            ("online-even-tail", (
                "offset_denom", "even_tail", "center_factor",
                "central_tail",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineBinomial." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_fair_binomial_law_and_lower_bounds_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-stirling-bounds", (
                "stirling_strict", "stirling_first", "factorial_bounds",
                "third_margin",
            )),
            ("online-binomial-entropy", (
                "entropy_power", "entropy_top",
            )),
            ("online-binomial-point", (
                "factorial_ratio_shape", "coefficient_lower",
            )),
            ("online-binomial-law", (
                "fair_atom", "fair_tail_sum", "fairBinomial",
            )),
            ("online-binomial-tail", (
                "tail_factors", "fair_interior", "fair_top",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineBinomial." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_online_convex_integral_and_hausdorff_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-support-slopes", (
                "support_control", "support_secant",
            )),
            ("online-support-integral", (
                "support_derivative", "support_exceptions", "support_integral",
            )),
            ("online-interior-segment", (
                "interior_segment",
            )),
            ("online-convex-integral", (
                "support_line", "segment_difference",
            )),
            ("online-hausdorff", (
                "separation_open", "euclidean_open",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_centered_proxy_and_bounded_average_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-centered-proxy", (
                "centered_expression", "gaussian_centered",
            )),
            ("rl-proxy-stability", (
                "scaled_mgf", "centered_scale", "centered_pair",
            )),
            ("rl-proxy-tails", (
                "proxy_tails", "centered_deviation",
            )),
            ("rl-bounded-average", (
                "average_proxy", "average_tails",
            )),
            ("rl-hoeffding-radius", (
                "radius_exponent", "average_radius",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.ScalarConcentration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_filtered_tilts_and_azuma_deviation_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-tilt-product", (
                "exp_mem_two", "tilt_product",
            )),
            ("rl-conditional-tilt", (
                "tower_multiplier", "conditional_tilt",
            )),
            ("rl-filtered-tilts", (
                "prefix_measurable", "filtered_tilts",
            )),
            ("rl-filtered-proxy", (
                "square_budget", "filtered_proxy",
            )),
            ("rl-azuma-deviation", (
                "proxy_closed", "azuma_tails",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.ScalarConcentration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_bernstein_moments_tails_and_radius_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-third-remainder", (
                "third_factorial", "third_remainder",
            )),
            ("rl-bernstein-moment", (
                "bounded_square", "bernstein_moment",
            )),
            ("rl-bernstein-sum", (
                "third_choice", "bernstein_sum",
            )),
            ("rl-bernstein-average", (
                "bounded_shift", "zero_variance_average", "bernstein_upper",
                "bernstein_tails",
            )),
            ("rl-bernstein-radius", (
                "bernstein_invert", "bernstein_radius",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.ScalarConcentration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_freedman_comparison_and_joint_event_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-activity-filtration", (
                "four_integral", "four_conditioning", "fourLaw",
                "fourStep", "fourInfo",
            )),
            ("rl-freedman-counter", (
                "four_exponents", "four_event", "four_comparison",
            )),
            ("rl-conditional-bernstein", (
                "conditional_square", "conditional_bernstein",
            )),
            ("rl-variance-adjustment", (
                "adjusted_integrable", "adjusted_step",
            )),
            ("rl-compensated-sum", (
                "compensated_moment", "joint_exponential",
            )),
            ("rl-freedman-bound", (
                "variance_choice", "freedman_bound",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.ScalarConcentration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_roll_in_and_average_bellman_error_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-roll-in-law", (
                "pair_marginal", "occupancy_laws", "stateLaw",
                "pairLaw",
            )),
            ("rl-greedy-scores", (
                "predicted_greedy", "predicted_measurable", "realized_greedy",
                "consistent", "predicted", "realizes",
            )),
            ("rl-greedy-mismatch", (
                "greedy_mismatch",
            )),
            ("rl-average-residual", (
                "mean_measurable", "error_actions", "residual",
                "stepMean", "vError", "qError",
            )),
            ("rl-realized-residual", (
                "exact_value_integrable", "realized_errors",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_sampled_bellman_rank_and_weight_shift_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-error-observations", (
                "observation_probability", "sample_errors", "observationLaw",
            )),
            ("rl-euclidean-factors", (
                "sup_norm_budget", "factor_budgets", "error_size",
                "sample_factors", "normBudget", "factors",
                "rankBound",
            )),
            ("rl-value-bellman-rank", (
                "value_rank", "vRank",
            )),
            ("rl-action-bellman-rank", (
                "action_rank", "qRank",
            )),
            ("rl-factor-centering", (
                "factors_relax", "uniform_factors", "shift_factors",
                "center_rank", "recenter", "centeredBound",
            )),
            ("rl-realized-rank", (
                "realized_rank",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])
                if name in {"value_rank", "action_rank"}:
                    # Both conclusions introduce a local law after the quantifier.
                    path = site.ROOT / "docs/contracts" / (slug + "-v1") / "statement-seal.json"
                    seal = json.loads(path.read_text(encoding="utf-8"))
                    header = seal["signatures"][key.removeprefix("declaration:")]["header"]
                    # Check the complete sealed multiline result, including both
                    # local bindings. Flattening the header loses Lean layout.
                    declaration = next(d for d in self.declarations
                                       if d["full_name"] == key.removeprefix("declaration:"))
                    self.assertEqual(header, declaration["statement"])
                    self.assertEqual(hashlib.sha256(header.encode()).hexdigest(),
                                     nodes[key]["statement_sha256"])

    def test_linear_columns_and_contextual_and_complete_rank_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-feature-means", (
                "table_inner", "feature_means", "table_size",
            )),
            ("rl-bounded-residuals", (
                "prediction_size", "loss_integrable",
            )),
            ("rl-linear-columns", (
                "linear_columns",
            )),
            ("rl-contextual-rank", (
                "reward_kernel", "contextual_rank",
            )),
            ("rl-complete-operator", (
                "zero_table", "complete_operator", "boundedBackups",
            )),
            ("rl-backup-weights", (
                "terminal_envelope", "backup_weights",
            )),
            ("rl-complete-rank", (
                "complete_rank",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_error_estimates_and_uniform_exploration_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-uniform-match", (
                "match_finite", "uniform_match", "uniformActions",
                "matchMass",
            )),
            ("rl-exploration-measure", (
                "weight_measurable", "exploration_measure", "explorationLaw",
                "propensityWeight",
            )),
            ("rl-importance-residual", (
                "residual_measurable", "importance_formula", "importanceLoss",
            )),
            ("rl-value-unbiased", (
                "value_mean",
            )),
            ("rl-batch-expectation", (
                "marginal_mean", "batch_expectation", "batchMean",
            )),
            ("rl-policy-batch", (
                "policy_batch",
            )),
            ("rl-error-estimates", (
                "error_estimates",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_bellman_uniform_rates_and_allocated_errors(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-uniform-approximation", (
                "uniform_approximation", "uniformEvent", "uniformRate",
            )),
            ("rl-finite-approximation", (
                "bounded_class", "finiteRadius",
            )),
            ("rl-score-approximation", (
                "score_bound", "score_approximation", "scoreFamily",
            )),
            ("rl-weighted-approximation", (
                "weighted_bound", "weighted_approximation", "weightedFamily",
            )),
            ("rl-allocated-error", (
                "allocated_radius", "allocated_error",
            )),
            ("rl-finite-bellman-bounds", (
                "finite_bellman_bounds",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_elimination_and_optimism_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-elimination-set", (
                "prefix_sets", "survivors",
            )),
            ("rl-optimistic-selection", (
                "optimistic_selection", "optimistic",
            )),
            ("rl-open-scores", (
                "open_scores",
            )),
            ("rl-realized-feasibility", (
                "radius_sq", "realized_feasible", "accurate",
            )),
            ("rl-optimistic-value", (
                "mode_zero", "optimistic_value", "modeError",
            )),
            ("rl-history-squares", (
                "square_transfer", "history_squares",
            )),
            ("rl-recommended-round", (
                "diagonal_comparison", "recommended_round", "selfEstimate",
                "diagonalSum",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_policy_return_and_diagonal_performance_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-dated-return", (
                "dated_step", "dated_return", "returnAt",
            )),
            ("rl-diagonal-law", (
                "diagonal_law",
            )),
            ("rl-policy-mean", (
                "return_measurable", "next_mean", "policy_mean",
            )),
            ("rl-prediction-mean", (
                "diagonal_scores", "prediction_mean",
            )),
            ("rl-signed-errors", (
                "prediction_integrable", "signed_errors",
            )),
            ("rl-self-performance", (
                "mode_centered", "mode_signed", "self_performance",
                "modeRank",
            )),
            ("rl-returned-policy", (
                "returned_policy",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_history_kernel_and_adaptive_batches_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-history-mean", (
                "kernel_mean_integrable", "history_mean",
            )),
            ("rl-fresh-batch", (
                "batch_measurable", "batch_integrable", "fresh_mean",
                "freshBatch",
            )),
            ("rl-batch-event", (
                "batch_event", "batchEvent",
            )),
            ("rl-history-accuracy", (
                "history_accuracy",
            )),
            ("rl-round-union", (
                "round_union",
            )),
            ("rl-uniform-batches", (
                "uniform_batches", "populationMeans",
            )),
            ("rl-sampling-modes", (
                "sampling_modes",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_stage_energies_and_comparator_error_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-factor-energy", (
                "factor_energy",
            )),
            ("rl-survivor-energy", (
                "survivor_energy",
            )),
            ("rl-stage-potential", (
                "stage_potential",
            )),
            ("rl-common-round", (
                "common_round",
            )),
            ("rl-simultaneous-widths", (
                "simultaneous_widths", "logAverage",
            )),
            ("rl-weighted-residual", (
                "weighted_residual",
            )),
            ("rl-comparator-error", (
                "comparator_error",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_rank_regularization_and_round_count_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-rank-scale", (
                "rank_scale", "rankRatio", "rankLog",
                "rankRidge",
            )),
            ("rl-rank-rounds", (
                "rank_rounds", "rankRounds",
            )),
            ("rl-tuned-logarithm", (
                "log_ten_bound", "tuned_logarithm",
            )),
            ("rl-width-exponent", (
                "width_exponent",
            )),
            ("rl-energy-product", (
                "energy_product",
            )),
            ("rl-selection-penalty", (
                "selection_penalty",
            )),
            ("rl-comparator-rate", (
                "comparator_rate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_q_and_v_conditional_return_guarantees(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-budgeted-rank", (
                "budgeted_rank", "budgeted",
            )),
            ("rl-feasible-choices", (
                "feasible_choices", "followsChoices",
            )),
            ("rl-policy-rate", (
                "policy_rate", "recommendedValue",
            )),
            ("rl-measured-selection", (
                "measured_selection",
            )),
            ("rl-elimination-run", (
                "elimination_run", "sampledRun",
            )),
            ("rl-action-guarantee", (
                "action_guarantee",
            )),
            ("rl-value-guarantee", (
                "value_guarantee",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_implicit_round_obstruction_and_positive_compatibility(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-zero-stage-model", (
                "zero_stage_model", "zeroStage",
            )),
            ("rl-exact-uniform-rate", (
                "exact_uniform_rate",
            )),
            ("rl-rate-jump", (
                "rate_jump", "jumpRate",
            )),
            ("rl-implicit-count", (
                "jump_branches", "implicit_count",
            )),
            ("rl-round-obstruction", (
                "round_obstruction",
            )),
            ("rl-two-ceilings", (
                "explicit_counts", "two_ceilings",
            )),
            ("rl-compatible-tolerance", (
                "rounds_antitone", "compatible_tolerance",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_finite_class_accuracy_at_requested_gap(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-tolerance-log", (
                "tolerance_log",
            )),
            ("rl-target-tolerance", (
                "target_tolerance", "targetScale", "targetTolerance",
            )),
            ("rl-sufficient-batch", (
                "sufficient_batch", "sufficientBatch",
            )),
            ("rl-finite-draws", (
                "measurable_by_fibers", "finite_draws", "finiteDraws",
            )),
            ("rl-finite-schedule", (
                "finite_schedule",
            )),
            ("rl-finite-action-guarantee", (
                "finite_action_guarantee",
            )),
            ("rl-finite-value-guarantee", (
                "finite_value_guarantee",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_paired_linear_rank_and_signed_continuation(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-feature-blocks", (
                "blocks_inner", "feature_blocks", "featureBlocks",
            )),
            ("rl-paired-scores", (
                "paired_scores", "pairedScores", "valueVector",
            )),
            ("rl-successor-features", (
                "feature_integrable", "successor_features",
            )),
            ("rl-paired-residual", (
                "paired_residual",
            )),
            ("rl-paired-error", (
                "paired_error",
            )),
            ("rl-paired-rank", (
                "paired_rank",
            )),
            ("rl-continuation-sign", (
                "continuation_sign",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_finite_occupancies_and_uniform_rank_bounds(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-occupancy-coordinates", (
                "occupancy_coordinates", "representsLaw",
            )),
            ("rl-occupancy-columns", (
                "occupancy_sum", "occupancy_columns",
            )),
            ("rl-bounded-step-mean", (
                "bounded_step_mean",
            )),
            ("rl-pair-occupancy-rank", (
                "pair_occupancy_rank",
            )),
            ("rl-state-occupancy-rank", (
                "state_occupancy_rank",
            )),
            ("rl-unbounded-scores", (
                "unbounded_scores",
            )),
            ("rl-occupancy-obstruction", (
                "unbounded_entries", "occupancy_obstruction",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_normalized_transition_rank_and_unit_budget_obstruction(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-transition-dimension", (
                "transition_dimension", "normalizedTransitions",
            )),
            ("rl-transition-row", (
                "transition_row",
            )),
            ("rl-initial-value-factors", (
                "initial_value_factors",
            )),
            ("rl-successor-value-factors", (
                "successor_value_factors",
            )),
            ("rl-normalized-value-rank", (
                "normalized_value_rank", "valueBudgets",
            )),
            ("rl-transition-budgets", (
                "transition_budgets",
            )),
            ("rl-unit-budget-failure", (
                "unit_budget_failure",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_support_cost_and_conditional_sparse_guarantee(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-covered-rate", (
                "covered_rate",
            )),
            ("rl-log-batch", (
                "log_batch", "logBatch",
            )),
            ("rl-support-radius", (
                "support_radius", "supportRadius", "supportBatch",
            )),
            ("rl-support-cost", (
                "support_cost",
            )),
            ("rl-support-schedule", (
                "support_schedule",
            )),
            ("rl-support-guarantee", (
                "support_guarantee",
            )),
            ("rl-sparse-guarantee", (
                "sparse_guarantee",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_complete_linear_class_q_rate_transfer(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-deviation-size", (
                "deviation_size",
            )),
            ("rl-double-deviation", (
                "double_deviation",
            )),
            ("rl-linear-event", (
                "linear_event",
            )),
            ("rl-pull-event", (
                "pull_event",
            )),
            ("rl-measurable-scores", (
                "measurable_scores",
            )),
            ("rl-linear-approximation", (
                "linear_approximation",
            )),
            ("rl-complete-approximation", (
                "complete_approximation",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_complete_product_realization_batch_and_tied_policies(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-bounded-optimum", (
                "bounded_optimum",
            )),
            ("rl-product-realization", (
                "product_realization", "productWeight", "productScore",
            )),
            ("rl-linear-radius", (
                "linear_radius", "linearBatch",
            )),
            ("rl-linear-schedule", (
                "linear_schedule",
            )),
            ("rl-linear-batch-cost", (
                "linear_batch_cost",
            )),
            ("rl-product-inputs", (
                "product_inputs",
            )),
            ("rl-product-guarantee", (
                "product_guarantee",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_dated_episode_marginals_shared_batches_and_policy_gap(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-prefix-transition", (
                "prefix_transition",
            )),
            ("rl-dated-state-law", (
                "dated_state_law", "rolloutStep", "rolloutLaw",
            )),
            ("rl-episode-projection", (
                "episode_projection", "episodeLaw",
            )),
            ("rl-fresh-projection", (
                "fresh_projection",
            )),
            ("rl-shared-observations", (
                "shared_observations", "readBatch",
            )),
            ("rl-episode-cost", (
                "episode_cost",
            )),
            ("rl-episode-guarantee", (
                "episode_guarantee",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.BellmanRank." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_online_to_batch_conversion_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-past-samples", (
                "independent_seed_pair", "past_prediction_independent",
            )),
            ("online-independent-query", (
                "independent_query", "equation_3_1",
            )),
            ("online-weighted-conversion", (
                "population_convex", "weighted_conversion", "theorem_3_1",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineToBatch." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_finite_training_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-training-sample", (
                "uniform_mean", "tape_prefix", "empirical",
                "tapeLoss",
            )),
            ("online-training-transfer", (
                "positive_rescale", "tape_conversion", "training_bound",
                "trainingGap",
            )),
            ("online-hinge-training", (
                "hinge_training_data", "hinge_training_bound", "labeledHinge",
            )),
            ("online-training-averages", (
                "trajectory_hinge", "average_scale", "zero_features",
            )),
            ("online-training-weights", (
                "root_mass", "reciprocal_energy",
            )),
            ("online-training-schedules", (
                "example_3_2", "example_3_3",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_logistic_training_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-logistic-support", (
                "all_supports_bounded", "logistic_support", "logisticLoss",
            )),
            ("online-logistic-minimum", (
                "logistic_data", "quadratic_minimum",
            )),
            ("online-logistic-separation", (
                "strict_separation", "logistic_zero",
            )),
            ("online-logistic-training", (
                "training_rate", "example_3_5",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_martingale_betting_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-martingale-steps", (
                "definition_3_6", "definition_3_7", "discard_gain",
            )),
            ("online-fair-sign", (
                "past_filtration", "fair_signed_mean", "past",
                "signedOutcome",
            )),
            ("online-signed-stakes", (
                "predictable_net_step", "netStep",
            )),
            ("online-betting-gain", (
                "example_3_8", "netGain",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineBetting." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_martingale_tails_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-exponential-chord", (
                "exp_chord", "bounded_multiplier", "centered_weight",
            )),
            ("online-martingale-moments", (
                "bounded_mgf_step", "prefix_mgf",
            )),
            ("online-martingale-tails", (
                "theorem_3_9", "zero_differences", "negative_threshold",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineDeviation." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_risk_conversion_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-conditional-risk", (
                "conditional_query", "observation_filtration", "observationPast",
                "population",
            )),
            ("online-risk-deviation", (
                "unit_loss_difference", "deviation_law", "deviation",
            )),
            ("online-risk-conversion", (
                "unit_threshold", "budget_comparison", "theorem_3_10",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineRisk." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_single_decision_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-decision-average", (
                "decision_jensen", "decision_average",
            )),
            ("online-risk-event", (
                "measurable_risk_at", "decision_event",
            )),
            ("online-single-decision", (
                "single_decision", "midpoint_infeasible", "midpoint_higher_risk",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineRisk." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_independent_shuffle_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-empirical-law", (
                "data_integral", "replacement_product", "fixed_order",
                "dataLaw",
            )),
            ("online-independent-shuffle", (
                "iid_reordering", "independent_reordering", "uniform_reordering",
            )),
            ("online-one-pass-example", (
                "empirical_gap", "binaryOrder",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSampling." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_softmax_policy_and_score_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-tabular-softmax", (
                "action_law", "favor_limit", "deterministic_in_closure",
                "favor",
            )),
            ("rl-differentiable-policy", (
                "smooth_entry", "tabular_policy", "log_linear_policy",
                "neural_policy",
            )),
            ("rl-policy-score", (
                "log_derivative", "centered_derivative",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_score_series_and_baseline_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-binary-policy-score", (
                "binary_score", "full_score_fails", "binaryPolicy",
                "rowScore",
            )),
            ("rl-baseline-charges", (
                "net_charge", "predictable_charge", "prefix_charge",
                "stakeBefore", "charge",
            )),
            ("rl-baseline-series", (
                "no_action_probability", "eventual_charge", "baseline_witness",
            )),
            ("rl-baseline-exchange", (
                "centered_product", "absolute_exchange",
            )),
            ("rl-baseline-adjustment", (
                "baseline_zero", "subtract_baseline",
            )),
            ("rl-bounded-baseline", (
                "bounded_charges", "bounded_baseline",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_shifted_return_and_conditioning_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-future-return", (
                "future_step", "split_return", "future_control",
                "futurePay",
            )),
            ("rl-discounted-residual-event", (
                "prefix_transition", "residual_step",
            )),
            ("rl-conditional-return", (
                "prefix_pay", "conditional_pay", "conditional_action_value",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_return_weight_and_outer_truncation_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-observable-weight", (
                "observed_weight", "weighted_return",
            )),
            ("rl-outer-remainder", (
                "outer_remainder", "discounted_mean",
            )),
            ("rl-monte-carlo-return", (
                "monte_carlo_mean", "finite_weight_mean",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_validation_empirical_minimizer_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-empirical-risk", (
                "risk_under_data", "sample_measurable", "minimizer_transfer",
                "sampleRisk",
            )),
            ("online-validation-tails", (
                "fixed_tail", "uniform_tail",
            )),
            ("online-validation-choice", (
                "validation_radius", "theorem_3_17",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineRisk." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_policy_occupation_and_advantage_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-initial-occupation", (
                "initial_objective", "discounted_pair",
            )),
            ("rl-policy-factor", (
                "marginal_policy", "discounted_state", "discounted_factor",
            )),
            ("rl-vector-occupation", (
                "path_vector_basis", "vector_occupation",
            )),
            ("rl-centered-occupation", (
                "advantage_shift", "centered_means",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_proper_finite_pac_learner_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-agnostic-pac", (
                "excess_iff", "risk_well_defined", "finite_floor",
                "excessRisk", "realAgnosticPAC",
            )),
            ("online-empirical-winner", (
                "empirical_minimum", "measurable_winner", "measurable_error",
                "empiricalWinner",
            )),
            ("online-sample-budget", (
                "sufficient_budget", "validation_product", "finiteSampleBudget",
            )),
            ("online-finite-pac", (
                "winner_accuracy", "finite_agnostic",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineRisk." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_policy_increment_and_frechet_derivative_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-policy-increment", (
                "visit_interval", "row_difference", "policy_increment",
            )),
            ("rl-occupation-continuity", (
                "objective_continuous", "masses_continuous", "visits_continuous",
            )),
            ("rl-vanishing-increment", (
                "vanishing_product", "weighted_increment",
            )),
            ("rl-policy-derivative", (
                "policy_derivative", "trajectory_derivative",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_supported_score_derivative_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-supported-score", (
                "score_on_support", "zero_entry_derivative", "score_recovers_entry",
                "supportedScore",
            )),
            ("rl-score-centering", (
                "derivative_row", "supported_center",
            )),
            ("rl-score-occupation", (
                "change_to_pair", "score_occupation_derivative",
            )),
            ("rl-score-return", (
                "score_advantage_derivative", "score_path_derivative", "score_return_derivative",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_real_hilbert_gradients_and_sample_mean_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-gradient-score", (
                "log_gradient", "score_vector_absent", "vector_center",
                "scoreVector",
            )),
            ("rl-gradient-occupation", (
                "finite_riesz", "theorem_9_4_occupation", "theorem_9_4_advantage",
            )),
            ("rl-gradient-path", (
                "gradient_means", "theorem_9_4_path",
            )),
            ("rl-sample-gradient", (
                "lemma_9_5", "gradient_outer_limit",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_labeled_losses_and_neural_scores_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-square-sample", (
                "example_3_12", "square_fit", "opposite_targets",
                "squareSample",
            )),
            ("online-hinge-sample", (
                "example_3_13", "hinge_training_sample", "hinge_thresholds",
                "hingeSample",
            )),
            ("online-logistic-sample", (
                "example_3_14", "logistic_training_sample", "logistic_threshold",
                "logisticSample",
            )),
            ("online-hidden-score", (
                "hidden_continuous", "hidden_logistic", "hidden_linear",
                "hiddenScore",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineRisk." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_independent_holdout_and_selector_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-validation-index", (
                "validate_by_index", "measurable_validation_score", "measurable_validation_index",
                "measurable_held_out", "validationIndex", "heldOutModel",
            )),
            ("online-validation-sections", (
                "measurable_validation_success", "validation_success_slice", "validationSuccess",
            )),
            ("online-independent-validation", (
                "event_from_slices", "independent_validation",
            )),
            ("online-independent-winner", (
                "on_validation_success", "independent_winner",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineRisk." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_equal_training_validation_halves_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-training-event", (
                "training_outputs_measurable", "training_average_measurable", "training_average_event",
            )),
            ("online-split-events", (
                "two_success_events", "compare_with_mean",
            )),
            ("online-equal-split", (
                "half_sample_radii", "equal_split_bound", "split_all_winners",
            )),
            ("online-split-winner", (
                "split_model_measurable", "train_then_validate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineRisk." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_tabular_softmax_nonconcavity_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-softmax-kernel", (
                "softmax_table_markov", "softmax_table_mass", "softmax_table_integral",
                "softmaxTable",
            )),
            ("rl-two-move-value", (
                "fork_rewards", "fork_absorbs", "fork_value",
                "forkStep", "forkPay",
            )),
            ("rl-two-move-logits", (
                "two_move_mean", "fork_row_probabilities", "fork_midpoint",
                "fork_endpoints", "pairedLogits", "twoMoveMean",
            )),
            ("rl-nonconcave-softmax", (
                "fork_gap", "positive_fork_gap", "fork_discounted",
                "proposition_9_7",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_full_episode_and_outer_truncation_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-episode-prefix", (
                "future_episode_split", "episode_difference", "episode_only_prefix",
                "episodePay", "episodeVector",
            )),
            ("rl-episode-remainder", (
                "episode_inner_bound", "episode_path_bound", "episode_decay",
            )),
            ("rl-episode-integrability", (
                "episode_measurable", "episode_integrable",
            )),
            ("rl-episode-gradient", (
                "episode_bias", "episode_gradient_limit",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_gradient_smoothness_and_minimum_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-gradient-smooth", (
                "gradient_dual_distance", "smooth_equiv", "gradientSmooth",
            )),
            ("rl-ascent-step", (
                "direction_lower", "ascent_gain", "reciprocal_gain",
            )),
            ("rl-ascent-minimum", (
                "ascent_budget", "least_le_mean", "lemma_9_8",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_logistic_margin_comparator_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-margin-split", (
                "common_escape", "lift_fixed", "fixed_nonnegative",
                "movable", "fixedMargins",
            )),
            ("online-margin-sublevel", (
                "bounded_floor", "level_floor", "attain_margin",
                "marginLoss",
            )),
            ("online-logistic-ray", (
                "ray_comparison", "logistic_ray", "signedMargins",
            )),
            ("online-logistic-comparator", (
                "log_ray_budget", "logistic_comparator",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_logistic_sgd_rate_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-logistic-protocol", (
                "logistic_feedback", "risk_infimum", "trainedLogisticRisk",
            )),
            ("online-logistic-special-cases", (
                "logistic_competitor", "attained_logistic_rate", "unit_margin_loss",
                "separated_logistic_rate",
            )),
            ("online-logistic-convergence", (
                "problem_3_1", "log_squared_over_root", "logistic_training_limit",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_conditional_oracle_energy_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-noise-square", (
                "noise_square", "noise_energy", "noiseBound",
            )),
            ("rl-conditional-alignment", (
                "conditional_alignment", "conditional_second_moment", "mean_square_split",
            )),
            ("rl-oracle-energy", (
                "oracle_square", "conditional_oracle", "oracle_energy",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_stochastic_ascent_and_prefix_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-smooth-moments", (
                "gradient_second", "smooth_integrable",
            )),
            ("rl-stochastic-gain", (
                "stochastic_gain", "expected_ascent",
            )),
            ("rl-stochastic-budget", (
                "stochastic_budget", "stochasticPrefix",
            )),
            ("rl-stochastic-ascent", (
                "lemma_9_9", "least_expected_gradient",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_explicit_norm_curvature_and_hessian_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-norm-curvature", (
                "curvature_real_iff", "curvature_ambient_iff", "curvature_supported_iff",
                "normCurvature",
            )),
            ("online-hessian-lower", (
                "gradient_on_open", "hessian_lower",
            )),
            ("online-hessian-curvature", (
                "curvature_of_quadratic_planes", "theorem_4_3_hessian",
            )),
            ("online-curvature-sum", (
                "theorem_4_6", "finite_sum_curvature",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_half_square_and_kink_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-half-square", (
                "half_square_gradient", "half_square_hessian", "example_4_4",
                "half_square_limit",
            )),
            ("online-kink-curvature", (
                "absolute_curvature", "example_4_5", "kink_exact",
            )),
            ("online-kink-supports", (
                "kink_lower_iff", "kink_slopes", "figure_4_1",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_coverage_and_logit_derivative_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-visit-lower", (
                "visit_lower", "visit_positive", "advantage_center",
            )),
            ("rl-logit-unit", (
                "logit_log_derivative", "logit_entry", "logit_score",
                "logitUnit",
            )),
            ("rl-logit-occupation", (
                "centered_indicator", "logit_occupation",
            )),
            ("rl-logit-return", (
                "lemma_10_2", "covered_logit_zero", "logitReturn",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_curved_projected_regret_and_domain_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-curved-step", (
                "curvature_gap", "prefix_positive", "constant_step",
                "potential_step", "curvedStep",
            )),
            ("online-curved-regret", (
                "terminal_regret", "theorem_4_7",
            )),
            ("online-harmonic-regret", (
                "support_open", "harmonic_cost", "bounded_regret",
            )),
            ("online-curved-domain", (
                "corollary_4_8", "remark_4_9",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSubgradientPolicy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_curved_square_and_mean_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-square-feedback", (
                "square_support", "square_available", "square_modulus",
                "observed_square", "square_feedback", "squareStream",
                "observedSlope",
            )),
            ("online-guessing-path", (
                "square_clamp", "square_norm", "guess_is_mean",
                "mean_path", "guessSchedule",
            )),
            ("online-guessing-logarithm", (
                "guess_comparator", "example_4_11", "mean_regret_log",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSubgradientPolicy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_projected_schedule_and_regret_ordering_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-root-schedule", (
                "root_positive", "root_antitone", "root_regret",
                "rootSchedule", "rootEstimate", "logEstimate",
            )),
            ("online-estimate-order", (
                "large_prefix", "early_reversal", "pair_order",
            )),
            ("online-guessing-estimates", (
                "square_open_three", "two_guarantees",
            )),
            ("online-regret-ordering", (
                "pair_feasible", "pair_log", "pair_root",
                "remark_4_10", "switchPair",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSubgradientPolicy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_weighted_support_and_charges_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-weighted-support", (
                "curvature_scale", "feasible_rescale", "scaled_support",
            )),
            ("online-weighted-path", (
                "weighted_support", "weighted_regret",
            )),
            ("online-index-weight", (
                "index_positive", "index_mass", "index_step",
                "uniform_budget", "indexWeight",
            )),
            ("online-index-budget", (
                "index_charge", "index_budget",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_projected_sampling_and_averaging_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-projected-sampling", (
                "projected_full", "projected_prefix", "projected_feasible",
                "projectedGap",
            )),
            ("online-projected-conversion", (
                "projected_conversion", "projected_weighted",
            )),
            ("online-projected-centers", (
                "uniform_center", "weighted_center", "uniform_expected",
            )),
            ("online-projected-rates", (
                "linear_expected", "projected_rates",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_penalty_localization_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-penalty-mean", (
                "penalty_mean", "penalty_origin", "penalty_floor",
                "penaltySample",
            )),
            ("online-penalty-ball", (
                "penalty_membership", "penalty_start", "penalty_sublevel",
                "penaltyBall",
            )),
            ("online-penalty-minimum", (
                "penalty_exists", "penalty_every_minimum", "penalty_minimum",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_regularized_support_image_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-penalty-support", (
                "penalty_expansion", "penalty_push", "penalty_global",
            )),
            ("online-penalty-curvature", (
                "penalty_chord", "penalty_curvature",
            )),
            ("online-penalty-image", (
                "penalty_pull", "penalty_image",
            )),
            ("online-penalty-bound", (
                "penalty_bound", "penalty_radius_bound",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_regularized_model_bounds_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-penalty-training", (
                "penalty_measurable", "penalty_training",
            )),
            ("online-penalty-rates", (
                "penalty_rates", "penaltyGuarantee",
            )),
            ("online-svm-rates", (
                "hinge_zero", "hinge_floor", "hinge_continuous",
                "svm_rates",
            )),
            ("online-logistic-penalty", (
                "logistic_at_zero_parameter", "logistic_zero_cap", "logistic_penalty_rates",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_softmax_ascent_row_and_limit_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-ascent-row", (
                "ascent_row_mass", "ascent_row_gain", "ascentRow",
            )),
            ("rl-ascent-reciprocal", (
                "reciprocal_exp_step", "row_step_range", "row_reciprocal_growth",
                "row_reciprocal_drop",
            )),
            ("rl-ascent-denominator", (
                "bounded_row_denominators", "row_barrier_bound",
            )),
            ("rl-ascent-limit", (
                "no_persistent_gain", "row_limit_nonpos",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_value_limits_and_fixed_comparator_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-state-envelope", (
                "start_at_point", "state_interval", "advantage_bound",
            )),
            ("rl-policy-improvement", (
                "state_gain", "state_ceiling",
            )),
            ("rl-advantage-limit", (
                "state_limit", "advantage_limit",
            )),
            ("rl-limit-comparison", (
                "limiting_difference", "limiting_optimality",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_table_derivative_and_zero_step_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-table-gradient", (
                "table_expansion", "coordinate_differential", "table_pairing",
                "tableGradient",
            )),
            ("rl-gradient-trajectory", (
                "return_pairing", "gradient_trajectory_entry", "zero_trajectory",
                "gradientTrajectory",
            )),
            ("rl-paying-row", (
                "paying_range", "paying_row_value", "uniform_paying_value",
                "payingReward",
            )),
            ("rl-zero-ascent", (
                "better_paying_action", "zero_step_failure",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_statewise_convergence_of_tabular_ascent(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-ascent-scale", (
                "ascent_scale", "ascent_row_entry",
            )),
            ("rl-ascent-progress", (
                "ascent_row_improvement", "monotone_ascent_values",
            )),
            ("rl-softmax-convergence", (
                "covered_limit_nonpos", "theorem_10_3",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_online_global_floor_and_support_energy(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-self-bounded", (
                "finite_floor", "self_gap", "SelfBoundedOn",
            )),
            ("online-self-restriction", (
                "self_mono", "self_chord",
            )),
            ("online-self-floor", (
                "self_lower", "self_minimum",
            )),
            ("online-self-energy", (
                "self_euclidean", "self_energy",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSmallLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_implicit_loss_and_adaptive_comparator_bound(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-small-root", (
                "root_barrier", "root_relax",
            )),
            ("online-small-implicit", (
                "implicit_regret",
            )),
            ("online-played-energy", (
                "played_energy", "implicit_played",
            )),
            ("online-small-regret", (
                "adaptive_small_loss", "adaptive_zero_loss",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSmallLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_barrier_objective_and_coordinate_ascent(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-uniform-row-kl", (
                "uniform_row_expand", "uniform_row_nonneg", "uniform_row_zero",
                "uniformRowKL",
            )),
            ("rl-barrier-objective", (
                "barrier_average", "barrier_bounds", "barrierObjective",
            )),
            ("rl-barrier-gradient", (
                "row_log_sum", "barrier_pairing", "barrier_gradient",
            )),
            ("rl-barrier-ascent", (
                "barrier_advantage", "barrier_ascent_entry",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_stationary_barrier_comparison_and_coverage(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-barrier-stationarity", (
                "table_coordinate_le", "barrier_probability_floor", "barrier_scaled_gap",
                "tableMagnitude",
            )),
            ("rl-barrier-coverage", (
                "small_barrier_advantage",
            )),
            ("rl-state-mismatch", (
                "finite_mismatch", "weighted_advantage", "stateMismatch",
            )),
            ("rl-barrier-optimality", (
                "barrier_comparison", "theorem_10_4", "barrier_full_support",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_kink_energy_and_sharp_threshold_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-kink-translation", (
                "abs_shift_support", "shifted_support", "shiftedKink",
            )),
            ("online-kink-energy", (
                "shifted_floor", "shifted_energy",
            )),
            ("online-kink-self-bound", (
                "shifted_nondifferentiable", "example_4_28", "shifted_sharp",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSmallLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_smooth_self_and_separable_squared_hinge_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-smooth-self", (
                "lifted_infimum", "smooth_self",
            )),
            ("online-square-margin", (
                "positive_square_derivative", "square_margin_gradient", "square_margin_convex",
                "squareMargin",
            )),
            ("online-margin-smooth", (
                "square_margin_smooth", "square_margin_self",
            )),
            ("online-separable-regret", (
                "labeled_square", "signed_feature_bound", "example_4_31",
                "squareLoss",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSmallLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_fixed_small_loss_oracle_cap_and_scope_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-fixed-played", (
                "fixed_play_energy", "fixed_implicit",
            )),
            ("online-fixed-absorb", (
                "absorb_played", "half_played", "fixed_absorbed",
                "fixed_half",
            )),
            ("online-oracle-cap", (
                "oracle_feasible", "oracle_uncapped", "oracle_envelope",
                "fixedOracle",
            )),
            ("online-fixed-oracle", (
                "fixed_zero_loss", "fixed_oracle_bound",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSmallLoss." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_euclidean_table_ascent_gradient_and_prefix_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-table-vector", (
                "table_vector_norm", "vector_coordinate_line", "table_objective_range",
                "tableVector", "tableObjective",
            )),
            ("rl-table-derivative", (
                "gradient_table_vector", "vector_trajectory_step",
            )),
            ("rl-table-ascent", (
                "tabular_ascent_minimum", "tabular_ascent_witness", "tabular_ascent_threshold",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_barrier_weight_initial_gap_and_iteration_budget_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-mismatch-probability", (
                "mismatch_unit", "occupancy_mismatch_unit",
            )),
            ("rl-uniform-barrier-gap", (
                "logit_return_bounds", "uniform_penalty_zero", "uniform_barrier_gap",
            )),
            ("rl-barrier-step-count", (
                "barrier_stationarity_steps", "barrier_beta_cost", "barrier_step_envelope",
            )),
            ("rl-barrier-tuning", (
                "tuned_barrier_identity", "tuned_barrier_size", "barrier_iteration_budget",
                "barrierWeight",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_barrier_iteration_prefix_and_full_support_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-barrier-return-ceiling", (
                "zero_table_uniform", "optimal_return_ceiling", "large_tolerance_gap",
            )),
            ("rl-barrier-prefix", (
                "barrier_prefix_witness", "tuned_stationary_value",
            )),
            ("rl-barrier-rate", (
                "barrier_budget_nonempty", "corollary_10_5", "barrier_rate_full_support",
                "barrierBudget",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_positive_discount_smoothness_applicability_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-paying-discount", (
                "paying_value_discount", "paying_return_discount", "singleton_state_mismatch",
            )),
            ("rl-paying-probe", (
                "paying_barrier_coordinate", "smooth_table_coordinate", "paying_probe_probabilities",
                "paying_probe_distance", "probeLogits",
            )),
            ("rl-barrier-cap-test", (
                "paying_probe_separation", "paying_smooth_floor", "paying_cap_failure",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_box_adagrad_trajectory_regret_and_coordinate_scaling_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-box-path", (
                "axis_energy_positive", "algorithm_4_1_step", "box_path_prefix",
                "box_path_feasible", "axisRate", "boxPath",
            )),
            ("online-box-response", (
                "box_response_step", "box_policy_prefix", "canonical_box_legal",
                "boxResponse",
            )),
            ("online-box-projection", (
                "axis_projection", "axis_energy", "axis_path_eq",
                "axisDomain",
            )),
            ("online-box-linear", (
                "axis_linear_support", "axis_linear_regret", "box_linear_split",
                "box_linear_regret",
            )),
            ("online-box-regret", (
                "box_loss_comparison", "source_theorem4_32",
            )),
            ("online-box-scaling", (
                "scaled_axis_product", "box_coordinate_scale_free", "common_scale_of_coordinate",
                "CoordinateScaleFree", "CommonScaleFree",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineAdaGrad." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_absorbing_natural_gradient_coverage_boundary_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-locked-value", (
                "locked_pay_range", "locked_state_value", "locked_return",
                "lockedPay",
            )),
            ("rl-locked-visitation", (
                "locked_advantage", "locked_missing_state", "lockedAdv",
            )),
            ("rl-locked-direction", (
                "locked_zero_gradient", "locked_no_update", "locked_no_offset",
                "preconditionedTableStep",
            )),
            ("rl-locked-improvement", (
                "locked_partition", "locked_policy_obstruction", "locked_improvement_obstruction",
                "rowPartition",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_adagrad_energy_and_attained_geometry_bound_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-axis-energy", (
                "axis_squares", "axis_sum_dominates", "axis_weights",
                "source_equation4_5", "axisSize",
            )),
            ("online-box-diameter", (
                "box_euclidean_diameter", "box_width_estimate", "cube_width_estimate",
            )),
            ("online-ball-diameter", (
                "closed_ball_width", "ball_width_estimate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineAdaGrad." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_quadratic_dual_and_signed_maximum_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-matrix-norm", (
                "quadratic_norm_law", "positive_square_factor",
            )),
            ("online-matrix-scores", (
                "square_push_norm", "square_pull_norm", "square_push_pairing",
                "quadratic_unit_scores",
            )),
            ("online-matrix-dual", (
                "example4_19", "quadratic_dual_max",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_penrose_orthogonality_and_minimum_norm_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-penrose-pair", (
                "penrose_residual", "penrose_kernel", "PenrosePair",
            )),
            ("rl-penrose-minimum", (
                "penrose_solution", "penrose_minimum",
            )),
            ("rl-penrose-existence", (
                "penrose_fit", "penrose_unique", "penrose_exists",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fisher_outer_product_action_and_zero_weight_kernel_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-vector-policy", (
                "table_objective_differentiable", "vector_log_gradient", "vector_score_coordinate",
                "vectorPolicy",
            )),
            ("rl-fisher-action", (
                "vector_score_inner", "logit_row_center", "fisher_action",
                "logitRowMean", "logitFisher",
            )),
            ("rl-fisher-kernel", (
                "fisher_product", "fisher_symmetric", "fisher_nonnegative",
                "fisher_kernel_iff",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_natural_step_and_consistent_return_score_system_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-natural-inputs", (
                "penrose_inverse_spec", "policy_visits_law", "discounted_advantage_center",
                "penroseInverse", "policyVisits", "discountedAdvantage",
            )),
            ("rl-natural-consistency", (
                "vector_return_differentiable", "vector_return_coordinate", "fisher_consistency",
            )),
            ("rl-natural-step", (
                "natural_direction_fit", "natural_direction_minimum", "equation_10_7",
                "natural_step_coordinate", "naturalDirection", "naturalStep",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_supported_natural_tilt_and_actual_zero_row_obstruction_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-row-tilt", (
                "row_partition_positive", "partition_as_ratio", "probability_tilt",
            )),
            ("rl-natural-rows", (
                "natural_direction_supported", "natural_direction_unvisited", "natural_step_unvisited",
            )),
            ("rl-natural-tilt", (
                "natural_step_supported", "natural_policy_supported",
            )),
            ("rl-covered-iteration", (
                "lemma_10_6_covered", "lemma_10_6_full_start", "locked_natural_offset",
                "locked_natural_policy",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_coordinate_lp_dual_and_maximum_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-coordinate-norm", (
                "coordinate_norm_law", "coordinate_norm_formula", "coordinate_one",
                "coordinate_maximum", "coordLp",
            )),
            ("online-coordinate-endpoint", (
                "coordinate_endpoint_bound", "coordinate_one_witness", "coordinate_top_witness",
            )),
            ("online-finite-conjugate", (
                "finite_conjugate_bound", "finite_conjugate_unit", "finite_conjugate_witness",
            )),
            ("online-conjugate-dual", (
                "conjugate_bound", "conjugate_witness", "source_example4_18",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_box_conversion_rate_and_counterexample_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-box-sample", (
                "box_as_domain", "sample_box_prefix", "sample_box_feasible",
                "sample_box_average", "boxSample",
            )),
            ("online-box-empirical", (
                "box_tape_cost", "sample_box_conversion", "boxTapeRegret",
                "boxExpectedGap",
            )),
            ("online-box-sampling-rate", (
                "coordinate_energy_cap", "box_tape_bound", "sample_box_rate",
            )),
            ("online-box-convergence", (
                "sample_box_min_nonneg", "sample_box_converges",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineAdaGrad." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_action_divergence_and_signed_tilt_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-action-kl", (
                "actionKL_fin", "actionKL_uniform", "actionKL_self",
                "actionKL",
            )),
            ("rl-initial-action-kl", (
                "actionKL_nonneg", "actionKL_initial_identity", "actionKL_initial_bound",
            )),
            ("rl-tilt-comparison", (
                "tilt_log_ratio", "tilt_KL_drop", "tilt_comparator_identity",
            )),
            ("rl-tilt-gain", (
                "centered_partition_ge_one", "tilt_gain_exact", "tilt_gain_sandwich",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_projected_squared_leader_path_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-leader-cost", (
                "guess_leader_cost", "guess_leader_characterization", "guess_leader_state",
            )),
            ("online-leader-path", (
                "guess_matches_leader_iff", "problem_4_1", "guess_leader_forced",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSubgradientPolicy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_positive_state_visitation_support_under_common_start_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-visited-successor", (
                "discount_edge_lower", "visited_action_positive", "visited_successor_positive",
            )),
            ("rl-closed-visit-flow", (
                "missedRow_initial", "missedRow_transition", "closed_flow_zero",
                "closed_flow_support", "missedRow",
            )),
            ("rl-comparator-visits", (
                "softmax_flow_support", "comparator_visits_supported", "softmax_visit_iff",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_natural_gain_under_covered_evaluation_starts_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-natural-log-partition", (
                "natural_log_nonneg", "visited_log_nonneg", "return_difference_rows",
                "naturalLogZ", "visitedLogZ", "rowAdvantage",
            )),
            ("rl-natural-gain-average", (
                "natural_row_gain", "natural_occupancy_gain", "visit_log_comparison",
            )),
            ("rl-natural-improvement", (
                "visited_improvement", "natural_monotone", "lemma_10_7_supported",
            )),
            ("rl-covered-improvement", (
                "lemma_10_7_same_start", "natural_state_gain", "locked_actual_gain_failure",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_exact_natural_iteration_last_return_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-natural-row-budget", (
                "action_budget_nonneg", "action_budget_initial", "natural_comparator_row",
                "actionBudget",
            )),
            ("rl-natural-budget-drop", (
                "comparator_budget_bounds", "natural_budget_drop", "comparatorBudget",
            )),
            ("rl-natural-path", (
                "natural_iterate_zero", "natural_iterate_succ", "natural_return_mono",
                "last_gap_budget", "naturalIterate",
            )),
            ("rl-natural-rate", (
                "natural_comparator_rate", "theorem_10_8",
            )),
            ("rl-natural-accuracy", (
                "natural_large_step", "natural_tolerance", "natural_ceiling",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_vector_squared_loss_update_and_realized_regret_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-vector-square", (
                "vector_square_plane", "vector_square_support", "vector_square_modulus",
                "vectorSquare",
            )),
            ("online-vector-descent", (
                "vector_square_available", "vector_square_canonical", "vector_square_slope",
                "vector_square_update",
            )),
            ("online-vector-residual", (
                "vector_square_regret", "vector_square_bounded", "problem_4_2",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSubgradientPolicy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_logarithmic_comparator_cost_for_curved_projected_updates_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-loss-boundary", (
                "loss_boundary_one", "late_loss_charge", "two_loss_charges",
                "lossBoundary",
            )),
            ("online-loss-charges", (
                "early_harmonic_cost", "split_harmonic_cost", "absorb_played_charge",
            )),
            ("online-curved-cost", (
                "curved_log_cost", "curved_log_order", "curvedLogBound",
            )),
            ("online-curved-energy", (
                "curved_shifted_energy", "curved_small_loss", "costAbove",
            )),
            ("online-curved-logarithm", (
                "problem_4_3", "problem_4_3_large",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineSubgradientPolicy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_quarter_smooth_logistic_loss_for_a_signed_unit_feature_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-sigmoid-change", (
                "sigmoid_quarter", "sigmoid_slope_peak", "sigmoid_change",
            )),
            ("online-log-margin", (
                "log_sum_exp_slope", "log_margin_gradient", "log_margin_change",
                "log_margin_upper",
            )),
            ("online-log-margin-axis", (
                "log_margin_axis", "log_margin_modulus",
            )),
            ("online-logistic-modulus", (
                "logistic_signed_modulus", "problem_4_4", "logistic_sample_smooth",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineTraining." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_reflecting_chain_weighted_recurrence_comparison_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-discount", (
                "chain_discount_range", "chain_discount_cost", "chain_weight_positive",
                "chainDiscount", "chainWeight",
            )),
            ("rl-chain-comparison", (
                "chain_weight_reflect", "chain_weight_interior", "chain_comparison",
            )),
            ("rl-chain-profile", (
                "chain_value_profile", "chain_value_upper",
            )),
            ("rl-forward-chain", (
                "chain_forward_return", "chain_discount_lower", "chain_forward_lower",
                "chain_recurrence_gap",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_dynamics_and_endpoint_rewards_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-neighbors", (
                "chain_index_nat", "chain_move_start", "chain_move_middle",
                "chain_move_absorb", "chainIndex", "chainMove",
            )),
            ("rl-chain-realization", (
                "chain_kernel_realized", "chain_payoff_range", "chain_expected_split",
                "chainPayoff",
            )),
            ("rl-chain-balance", (
                "chain_value_step", "chain_initial_step", "chain_interior_step",
            )),
            ("rl-chain-endpoint", (
                "chain_terminal_step", "chain_action_stream", "chain_unit_stream",
            )),
            ("rl-chain-witness", (
                "chain_right_step", "chain_right_end", "chain_right_comparator",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_direct_action_rows_and_markov_realizability_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-direct-row", (
                "direct_free", "direct_residual", "direct_sum",
                "direct_valid", "directRow",
            )),
            ("rl-direct-residual", (
                "direct_unique", "direct_recover", "direct_injective",
                "direct_small_counter",
            )),
            ("rl-direct-kernel", (
                "direct_kernel_markov", "direct_kernel_mass", "direct_first_mass",
                "directKernel",
            )),
            ("rl-direct-recovery", (
                "direct_kernel_criterion", "direct_kernel_recover", "direct_kernel_injective",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_direct_chain_true_value_gap_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-candidate", (
                "chain_horizon_cost", "chain_candidate_cap", "chain_candidate_bound",
            )),
            ("rl-chain-benchmark", (
                "chain_optimum_bound", "chain_stationary_gap",
            )),
            ("rl-chain-value-clause", (
                "chain_direct_exists", "chain_direct_gap", "chain_value_clause",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_extension_open_strip_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-strip", (
                "chain_right_smooth", "chain_strip_open", "chain_discount_positive",
                "chain_basis_rise", "chainRight", "chainStrip",
                "chainBasis",
            )),
            ("rl-chain-interpolation", (
                "chain_basis_positive", "chain_basis_smooth", "chain_extension_smooth",
                "chain_extension_left", "chain_extension_middle", "chain_extension_terminal",
                "chainExtension",
            )),
            ("rl-chain-extension", (
                "chain_scaled_basis", "chain_extension_agrees",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_affine_product_derivative_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-affine-factor", (
                "affine_iter_first", "affine_iter_higher", "affine_iter_budget",
            )),
            ("rl-affine-product", (
                "affine_iter_product", "affine_iter_unit",
            )),
            ("rl-chain-leibniz", (
                "coordinate_iter_bound", "coordinate_iter_product", "complementary_iter_product",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_sensitivity_local_recurrence_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-local-derivative-norm", (
                "local_scale_norm", "local_add_norm",
            )),
            ("rl-chain-sensitivity", (
                "chain_sensitivity_zero", "chain_sensitivity_base", "chain_sensitivity_left",
                "chainSensitivity",
            )),
            ("rl-chain-recursion", (
                "chain_sensitivity_terminal", "chain_sensitivity_vanish", "chain_sensitivity_middle",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_spatial_derivative_profile_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-scale", (
                "chain_weight_neighbors", "chain_scale_nonneg", "chain_scale_step",
                "chain_scale_terminal", "chainScale",
            )),
            ("rl-chain-forcing", (
                "chain_scale_left", "chain_scale_forcing",
            )),
            ("rl-chain-derivative-profile", (
                "chain_derivative_profile", "chain_derivative_start",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_real_exponent_and_order_threshold_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-log-budget", (
                "chain_log_half", "chain_order_product",
            )),
            ("rl-chain-order-test", (
                "chain_order_size", "chain_order_cost", "chain_threshold_log_test",
            )),
            ("rl-chain-threshold", (
                "chain_cost_power", "chain_cost_exponential", "chain_threshold_decay",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_joint_derivative_and_shortfall_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-table", (
                "chain_table_strip", "chain_table_realized", "chain_table_return",
                "chainTableSet", "chainObjective",
            )),
            ("rl-chain-obstruction", (
                "chain_objective_local", "chain_table_small", "chain_objective_decay",
                "chain_objective_shortfall",
            )),
            ("rl-chain-joint", (
                "chain_policy_obstruction",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_chain_return_unique_smooth_representative_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-chain-open-rows", (
                "chain_open_rows_open", "chain_open_rows_subset", "chain_shrink_rows",
                "chain_rows_closure", "chainOpenRows",
            )),
            ("rl-local-derivative-agreement", (
                "smooth_jet_from_dense_open",
            )),
            ("rl-chain-table-agreement", (
                "chain_table_derivative_unique", "chain_return_derivative_unique",
            )),
            ("rl-chain-return-decay", (
                "chain_return_derivative_decay",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.PolicyGradient." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fair_walk_equal_sign_moment_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-sign-cube", (
                "cube_split", "walk_insert", "walk_lattice",
                "cubeMean", "walkSum",
            )),
            ("online-walk-slope", (
                "walk_slope_lattice", "walk_slope_identity", "walk_absolute_step",
                "walk_absolute_remove", "walkAbs", "walkSlope",
            )),
            ("online-walk-recurrence", (
                "walk_absolute_contribution", "walk_absolute_recurrence", "walk_absolute_nonneg",
                "walk_absolute_monotone", "walk_absolute_initial",
            )),
            ("online-fair-walk", (
                "walk_absolute_product", "walk_absolute_square", "walk_equal_weight_lower",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_strict_prefix_linear_diameter_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-sign-tape", (
                "cube_attains_mean", "cube_prefix_cancels", "sign_tape_norm",
                "sign_run_prior", "signTape",
            )),
            ("online-endpoint-regret", (
                "sign_linear_mean", "sign_comparator_loss", "sign_endpoint_max",
                "sign_endpoint_mean", "sign_endpoint_witness",
            )),
            ("online-linear-lower", (
                "bounded_diameter_pair", "diameter_unit_direction", "signed_olo_lower",
                "theorem_5_1",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_seeded_linear_regret_expectation_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-seed-policy", (
                "mean_linear_run", "policy_seed_integrable", "meanLinearPolicy",
            )),
            ("online-mean-regret", (
                "seeded_linear_legal", "seeded_linear_integrable", "seeded_mean_cost",
            )),
            ("online-seed-lower", (
                "seeded_lower_integrable", "remark_5_3",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_fair_divergence_quartic_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-fair-entropy", (
                "fair_entropy_gap", "quartic_turn_spec", "quartic_margin_deriv",
                "quartic_slope_deriv", "quarticMargin", "quarticSlope",
                "quarticTurn",
            )),
            ("online-quartic-margin", (
                "quartic_margin_convex", "quartic_margin_concave", "quartic_margin_nonneg",
            )),
            ("online-fair-quartic", (
                "fair_kl_quartic", "fair_kl_quartic_exp",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineBinomial." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_binomial_event_and_payoff_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-sign-count", (
                "plus_set_count", "sum_from_plus_set", "upper_signs_iff",
                "plusSet", "upperSigns",
            )),
            ("online-sign-tails", (
                "upper_signs_card", "sign_sum_flip", "outer_signs_card",
                "outerSigns",
            )),
            ("online-tail-witness", (
                "upper_signs_mass", "upper_signs_lower", "outer_signs_capacity",
                "outer_signs_witness",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineBinomial." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_causal_coin_lower_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-scaled-coin", (
                "coin_tape_support", "coin_tape_sum", "stake_before_coin",
                "coinTape",
            )),
            ("online-fair-bank", (
                "fair_stake_total", "fair_bank_total",
            )),
            ("online-fraction-stakes", (
                "fraction_stakes_at", "fraction_bank_product", "fraction_bank_safe",
                "fractionStakes",
            )),
            ("online-coin-lower", (
                "theorem_5_5", "fraction_path_bound",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_angular_moment_budget_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-binary-score-energy", (
                "binary_center", "binary_energy_eq", "tangent_chord",
                "binary_energy_cost", "binaryEnergy",
            )),
            ("rl-angular-moments", (
                "angular_transfer", "weighted_mixed_term", "energy_prefix",
            )),
            ("rl-angular-rate", (
                "alignment_cost", "angular_budget", "angular_rate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_fixed_prior_averaging_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-stopped-observation", (
                "barrier_fixed", "barrier_overshoot", "barrier_exponential",
                "stoppedAdd",
            )),
            ("rl-fixed-prior-average", (
                "risk_envelope", "charge_zero", "charge_uniform",
                "charge_limit", "fixed_prior_decay", "below_square_target",
                "errorCharge",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_stopped_residual_risk_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-stopped-residual", (
                "frozen_right", "error_weight", "residual_exponential",
                "loss_balance", "testResidual", "lossCeiling",
            )),
            ("rl-stopped-risk", (
                "exponential_update", "loss_update", "stopped_risk",
                "square_conversion",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_scalar_policy_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-scalar-probe", (
                "compact_actions", "active_choice", "admissible_choice",
                "balance_prefix", "observed_choice", "rawBalance",
                "scalarAction",
            )),
            ("rl-scalar-test-policy", (
                "balance_measurable", "choice_measurable", "orient_value",
                "reorient_step", "successful_choice", "choice_loss",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_scalar_prior_risk_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-scalar-drift", (
                "weight_measurable", "weight_bound", "tested_identity",
                "projected_drift", "driftWeight", "observedMean",
            )),
            ("rl-scalar-expected-cost", (
                "raw_bound", "comparator_integrable", "scalar_expected_cost",
                "beforeSum", "comparatorCost",
            )),
            ("rl-scalar-risk", (
                "scalar_prior_test",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_scalar_history_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-scalar-past", (
                "balance_past", "action_past", "residual_multiplier",
                "history_test",
            )),
            ("rl-scalar-path-cost", (
                "path_cost_sum", "path_integrable", "path_integral",
                "pathRegret",
            )),
            ("rl-scalar-history", (
                "history_cost",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_scalar_experiment_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-scalar-comparator", (
                "best_end_measurable", "best_end_optimal", "bestEnd",
            )),
            ("rl-scalar-risk-integral", (
                "joint_path_measurable", "scalar_risk_measurable", "path_cap",
                "scalar_risk_cap", "scalar_risk_integrable", "scalarRisk",
            )),
            ("rl-scalar-experiment", (
                "kernel_square_comparison",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_scalar_cutoff_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-scalar-trial", (
                "trial_state_measurable", "trial_pay_measurable", "trial_state_identity",
                "trial_noise_zero", "trial_compatible", "trialState",
                "trialPay", "compatibleLaw",
            )),
            ("rl-scalar-budget", (
                "budget_integrable", "budget_limit", "risk_le_budget",
                "budgetCurve",
            )),
            ("rl-scalar-cutoff", (
                "prior_cutoff",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_scaledpeak_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-scaled-signs", (
                "rescale_signs", "rescale_prefix", "rescale_factor",
                "rescale_range", "binary_prefix_eq_count",
            )),
            ("online-scaled-fraction", (
                "empirical_factor", "scaled_maximum", "empiricalRate",
            )),
            ("online-scaled-peak", (
                "empirical_kl_count", "fair_offset_reflection", "empirical_kl_abs",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineKT." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_hindsight_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-offset-window", (
                "fair_gap_mono", "scaled_prefix_cap", "offset_window",
            )),
            ("online-path-price", (
                "path_exponential", "imbalance_price_bound", "path_wealth_comparison",
                "imbalancePrice",
            )),
            ("online-fixed-fraction", (
                "remark_5_6", "fraction_hindsight_bound",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_originfraction_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-origin-cost", (
                "null_cost", "signed_regret", "strict_run",
                "strict_cost",
            )),
            ("online-origin-probe", (
                "probe_spec", "last_round_cap", "rescale_action",
                "probeDirection",
            )),
            ("online-origin-fraction", (
                "strict_fraction", "prefix_from_terminal", "terminal_fraction",
                "theorem_5_7", "originFraction",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineOrigin." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_roundedprice_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-target-bias", (
                "horizon_minimum", "nested_power", "target_interval",
                "targetBias",
            )),
            ("online-rounded-bias", (
                "eq_5_1", "rounded_legal", "target_ratio",
                "target_exponent", "roundedBias",
            )),
            ("online-rounded-price", (
                "quartic_cap", "exp_correction", "rounded_exponential",
                "rounded_price",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_discreteolo_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-reversed-bet", (
                "real_regret_sum", "reverse_legal", "reverse_fraction",
                "reversedFraction",
            )),
            ("online-tape-price", (
                "reverse_capital", "reverse_product", "tape_gain",
                "priced_tape",
            )),
            ("online-discrete-olo", (
                "tape_comparator", "reverse_regret", "discrete_olo_witness",
                "tapeComparator",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_penaltymaximum_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-lambert-order", (
                "product_exp_order", "nonnegative_lambert_order", "root_e_eq",
            )),
            ("online-penalty-point", (
                "penalty_equation", "penalty_threshold", "penalty_stationary",
                "penaltyLevel",
            )),
            ("online-penalty-maximum", (
                "penalty_gap", "penalty_argmax", "penalty_unique",
                "penalty_max_value", "penaltyObjective",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_targetwitness_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-bracket-price", (
                "rounded_gain", "bracket_cancel", "bracket_price",
                "lowerBracket",
            )),
            ("online-target-witness", (
                "bracket_witness", "eq_5_2",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_finiterate_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-rate-roots", (
                "root_constant", "bias_as_penalty", "rate_lambert_le",
                "shifted_root", "root_discount", "root_net",
                "biasLevel",
            )),
            ("online-bracket-objective", (
                "bracket_objective",
            )),
            ("online-rate-comparison", (
                "bracket_optimum", "unconstrained_rate_le", "unconstrainedRate",
            )),
            ("online-unconstrained-rate", (
                "finite_rate_witness", "theorem_5_8_finite",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_ratelimit_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-penalty-limit", (
                "root_scale_top", "log_root_scale", "penalty_limit",
                "penalty_order", "normalizedPenalty",
            )),
            ("online-budget-limit", (
                "bounded_balance_limit", "rate_scale_top", "bounded_remainder",
            )),
            ("online-rate-limit", (
                "rate_decomposition", "theorem_5_8_limit",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_scalar_all_horizons_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-scalar-root-index", (
                "root_span", "root_diverges", "rescaled_path",
                "rootIndex", "scaledEnvelope",
            )),
            ("rl-scalar-scaled-envelope", (
                "scaled_charge_integrable", "scaled_integrable", "scaled_average",
            )),
            ("rl-scalar-all-horizons", (
                "all_horizon_envelope", "all_horizon_risk", "prior_all_horizons",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.FixedPrior." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tiltpair_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-tilt-chord", (
                "tilt_shift", "tilt_time", "tilt_step",
                "tiltLevel", "tiltAction",
            )),
            ("online-tilt-path", (
                "tilt_play", "tilt_origin", "tilt_dominates",
                "tiltSide",
            )),
            ("online-tilt-regret", (
                "tilt_paid", "tilt_safe", "tilt_tangent",
                "tilt_regret", "tiltPair",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_tunedhorizon_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-horizon-tilt", (
                "horizon_tilt_pos", "horizon_discount", "horizon_charge",
                "horizonTilt",
            )),
            ("online-tuned-rate", (
                "tuned_bound", "horizon_guarantee", "tuned_ratio",
                "tunedRate",
            )),
            ("online-tuned-limit", (
                "horizon_refund", "horizon_log_fee", "tuned_limit",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_rescaledbounds_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-comparison-log", (
                "comparison_log", "comparison_log_limit", "comparison_positive",
                "comparisonScale",
            )),
            ("online-comparison-scale", (
                "comparison_quotient", "comparison_limit", "rescale_comparison",
            )),
            ("online-rescaled-bounds", (
                "lower_rescaled", "upper_rescaled", "bound_ratio",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_scalarvalue_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-asymptotic-window", (
                "window_rate", "window_relative", "eventually_window",
            )),
            ("online-scalar-ceilings", (
                "ceiling_floor", "ceiling_attainable", "scalar_sandwich",
                "scalarCeilings", "scalarValue",
            )),
            ("online-scalar-value", (
                "eventually_sandwich", "scalar_value_limit", "scalar_value_rescaled",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_dualnorm_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-dual-play", (
                "dual_scalar_play", "dual_scalar_cost", "dual_scalar_norm",
                "dualPlay", "dualScalar",
            )),
            ("online-dual-endpoints", (
                "dual_separated_points", "dual_projected_witness", "dual_endpoint_witness",
            )),
            ("online-dual-lower", (
                "dual_compact_witness", "problem_5_2",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_prescribed_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-dual-losses", (
                "dual_convex_loss", "dual_lipschitz_loss", "loss_to_dual_play",
                "lossToDual",
            )),
            ("online-antipodes", (
                "normed_antipodes", "fixed_size_dual",
            )),
            ("online-fixed-comparator", (
                "problem_5_1",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_circleenergy_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-circle-geometry", (
                "circle_mean_abs", "circle_aligned", "circle_tangent_budget",
                "circle_coordinate_derivative", "circle_period_endpoints", "circleMean",
            )),
            ("rl-circle-sign", (
                "sign_chance_pos", "sign_chance_law", "jump_center",
                "weighted_chance_derivative", "scoreJump",
            )),
            ("rl-circle-energy", (
                "jump_square", "circle_jump_budget",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_circletransport_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-circle-history", (
                "angular_mass_pos", "angular_mass_split", "angular_mass_one",
                "angular_distribution", "angularMass",
            )),
            ("rl-circle-continuity", (
                "continuous_circle", "angular_mass_continuous", "angular_score_continuous",
                "angularScore",
            )),
            ("rl-circle-transport", (
                "angular_mass_ends", "angular_mass_derivative", "history_transfer",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_circlemixed_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-circle-gap", (
                "angular_gap_range", "angular_spread_le", "angular_cosine_sum",
                "gap_continuous", "spread_continuous", "angularGap",
                "angularSpread",
            )),
            ("rl-circle-score-energy", (
                "angular_info_start", "angular_info_step", "info_continuous",
                "angular_info_prefix", "angularInfo",
            )),
            ("rl-circle-mixed", (
                "mixed_continuous", "angular_mixed_le", "angularMixed",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_circlealignment_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-circle-prior", (
                "circle_law_probability", "circle_law_closed", "circle_law_integral",
                "angular_probability", "angular_box_ae", "angular_integrable",
                "circleLaw", "angularPrior",
            )),
            ("rl-circle-slices", (
                "angular_slice", "angular_substitute",
            )),
            ("rl-circle-alignment", (
                "averaged_coordinate", "averaged_history", "averaged_alignment",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_angledeterministic_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-angle-path-risk", (
                "angle_risk_step", "angle_risk_sum", "angle_risk_bounds",
                "angle_risk_continuous", "anglePathGap", "angleRisk",
            )),
            ("rl-angle-moments", (
                "averaged_gap_range", "averaged_spread_le", "averaged_info_start",
                "averaged_info_step", "averaged_young",
            )),
            ("rl-angle-deterministic", (
                "angle_integrated", "angle_model_rate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_angleseedrate_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-angle-seed-measurable", (
                "measurable_circle_mean", "measurable_angular_mass", "measurable_angular_gap",
                "measurable_angle_risk",
            )),
            ("rl-angle-seed-integrable", (
                "seed_risk_integrable", "joint_risk_integrable", "seed_average_integrable",
                "risk_order",
            )),
            ("rl-angle-seed-rate", (
                "random_angle_rate", "random_angle_book_constant",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_allhorizons_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-shorter-game", (
                "cost_zero_extension", "restrict_ceiling", "scalar_ceiling_nonneg",
                "shorter_value_bounds",
            )),
            ("online-even-scale", (
                "even_length_ratio", "prefix_log_ratio", "prefix_scale_ratio",
            )),
            ("online-all-horizons", (
                "shorter_even_value_limit", "scalar_value_all", "scalar_value_all_rescaled",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_angleobservation_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-angle-sign-law", (
                "sign_law_distribution", "sign_law_probability", "sign_law_atom",
                "sign_law_expectation", "signExperiment",
            )),
            ("rl-angle-sign-noise", (
                "sign_law_range", "sign_law_center", "sign_law_mgf",
            )),
            ("rl-angle-observation", (
                "angular_next_ratio", "angular_next_mean", "angular_next_mgf",
                "angular_next_mixture",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_angleoptimum_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-angle-embedding", (
                "pair_first", "pair_second", "pair_unused",
                "pair_vector_continuous", "pairSlots", "pairVector",
            )),
            ("rl-angle-linear", (
                "pair_inner", "pair_length", "pair_weight_continuous",
                "pair_linear", "pairWeight",
            )),
            ("rl-angle-optimum", (
                "pair_mean_range", "pair_top", "pair_separation",
                "pairChoices",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_anglecompactchoices_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-angle-phase", (
                "pair_phase_range", "pair_phase_cos", "pair_phase_sin",
                "pair_phase_measurable", "pairPhase",
            )),
            ("rl-angle-section", (
                "read_pair_measurable", "read_pair_range", "read_pair_recovers",
                "readPair",
            )),
            ("rl-angle-compact-choices", (
                "pair_image_box", "pair_choices_compact", "pair_choices_nonempty",
                "read_pair_policy",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_anglelegalparameter_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-angle-parameter", (
                "pair_prior_probability", "pair_parameter_compact", "pair_prior_range",
                "pair_prior_integral", "pair_prior_integrable", "pairPrior",
            )),
            ("rl-angle-legal-parameter", (
                "pair_legal", "pair_prior_legal", "pair_best_value",
                "pair_reward_law",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_linearsigncomparator_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-linear-sign-risk", (
                "vector_mass_angle", "vector_path_angle", "vector_risk_angle",
                "vectorMass", "vectorPay", "vectorRisk",
            )),
            ("rl-linear-sign-transition", (
                "vector_mass_pos", "vector_mass_one", "vector_mass_next",
                "vector_mass_distribution", "vector_conditional",
            )),
            ("rl-linear-sign-comparator", (
                "vector_shift", "vector_risk_range",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_linearriskbound_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-linear-seed-risk", (
                "seed_dot", "seed_vector_mass", "seed_vector_pay",
                "seed_vector_risk", "vector_mean_measurable",
            )),
            ("rl-linear-risk-integrable", (
                "vector_seed_integrable", "vector_average_integrable", "vector_true_integrable",
            )),
            ("rl-linear-risk-bound", (
                "vector_risk_change", "vector_model_rate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_linearsignlower_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-linear-sign-instance", (
                "pair_sign_instance", "signInstance",
            )),
            ("rl-linear-sign-lower", (
                "sign_bound_rate", "pair_sign_policy", "seeded_vector_lower",
                "signPolicyBound",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_historysampling_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-history-actions", (
                "action_cons_measurable", "tape_slot_before", "past_step",
                "actionCons", "tapeSlot", "pastActions",
                "tapedAction",
            )),
            ("rl-history-randomness", (
                "past_measurable", "taped_measurable", "past_update",
                "taped_update_later", "taped_update_now",
            )),
            ("rl-history-sampling", (
                "action_sampler", "vector_tape_measurable",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_actionprefixbounds_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-action-tape-law", (
                "seed_cube_probability", "seed_cube_slice", "seed_cube_replace",
                "seedCube",
            )),
            ("rl-action-prefix-weight", (
                "prefix_weight_step", "prefix_weight_update", "prefix_weight_measurable",
                "prefixWeight",
            )),
            ("rl-action-prefix-bounds", (
                "sign_weight_interval", "prefix_weight_interval",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_weightedactionkernel_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-kernel-average", (
                "history_kernel_measurable", "bounded_kernel_norm", "sampler_integral",
            )),
            ("rl-weighted-tape", (
                "weighted_prefix_integrable", "weighted_action_integrable", "weighted_kernel_integrable",
            )),
            ("rl-weighted-action-kernel", (
                "weighted_resample", "weighted_action_kernel",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_kernelbranch_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-kernel-continuation", (
                "next_measurable", "next_bound", "next_average_measurable",
                "next_average_bound", "nextValue",
            )),
            ("rl-kernel-branch", (
                "sign_branch_step", "tape_branch_step", "branch_tape",
                "signBranch",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_kernelrisk_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-prefix-distribution", (
                "prefix_weight_split", "prefix_weight_one", "prefix_weight_integrable",
            )),
            ("rl-branch-distribution", (
                "sign_branch_probability", "sign_branch_positive", "sign_branch_distribution",
            )),
            ("rl-kernel-terminal", (
                "terminal_measurable", "terminal_bound", "past_pay",
                "terminal_pay", "terminalValue",
            )),
            ("rl-kernel-risk", (
                "kernel_term_integrable", "kernel_term_tape", "kernel_risk_tape",
                "kernelRisk",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_kernelpolicylower_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-kernel-policy-transfer", (
                "kernel_paths_ae", "kernel_seed_ae", "kernel_seed_integrable",
                "kernel_seed_rate", "kernel_policy_transfer", "signKernelBound",
            )),
            ("rl-kernel-policy-lower", (
                "kernel_policy_bound", "kernel_vector_lower",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.AngularLower." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_truncatedpenalty_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-scalar-charge", (
                "charge_peak_le", "charge_peak_eq", "charge_peak_bound",
            )),
            ("online-charge-ball", (
                "charge_ball_le", "charge_ball_greatest", "charge_zero_ball",
            )),
            ("online-truncated-penalty", (
                "truncated_dual_penalty", "prediction_charge",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_signedstep_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-signed-step", (
                "signed_update_variation", "symmetric_gap_lower", "signed_update_control",
            )),
            ("online-mirror-displacement", (
                "positive_update_distance", "adjusted_update_charge", "signed_scalar_obstruction",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_hintedregret_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-hint-path", (
                "scaled_linear_choice", "hinted_path_exists", "hinted_path_interior",
                "hinted_path_prefix", "hintedPath",
            )),
            ("online-hint-round", (
                "hinted_round", "hinted_charge",
            )),
            ("online-hint-regret", (
                "hinted_regret",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_powercurvature_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-power-contact", (
                "coord_square_pairing", "coord_square_contact", "coord_contact_upper",
            )),
            ("online-power-support", (
                "coord_conjugate_rate", "coord_square_support", "coord_square_chord",
            )),
            ("online-power-strong", (
                "coord_square_curvature", "coord_square_differentiable", "coord_power_gradient",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_exponentiatedgradient_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-fixed-exponential", (
                "eg_fixed_initial", "eg_fixed_prefix", "eg_fixed_step",
            )),
            ("online-exponential-path", (
                "eg_run_exists", "eg_run_predict", "eg_run_feasible",
                "egRun",
            )),
            ("online-exponential-loss", (
                "eg_run_linear", "eg_run_weighted", "eg_run_square",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEntropy.KLBoundary." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_scaledexperts_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-scaled-fee", (
                "scale_shift_size", "scale_log_floor", "scale_move_charge",
                "scaledFee",
            )),
            ("online-scaled-comparison", (
                "scale_formula", "scale_strict", "scale_compare",
            )),
            ("online-scaled-minimum", (
                "scale_normalizer", "scale_step_exact", "scale_step_unique",
                "scaleStep",
            )),
            ("online-scaled-regret", (
                "scale_run_exists", "scale_round", "scale_play_regret",
                "scalePlay",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEntropy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_expertdraw_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-expert-vertex", (
                "expert_vertex", "expert_vertex_regret", "expert_average",
            )),
            ("online-expert-law", (
                "expert_causal", "expert_split", "expert_law",
                "expertMix", "expertWeight",
            )),
            ("online-expert-transfer", (
                "expert_bill_sum", "expert_equal", "expert_randomized",
                "expert_transfer", "expertBill",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineExperts." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_multiscaleprior_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-scaled-prior", (
                "scale_seed_valid", "scale_seed_prior", "scale_seed_cost",
                "scaleSeed",
            )),
            ("online-scaled-vertex", (
                "scale_vertex_formula", "scale_seed_divergence", "scale_vertex_square",
            )),
            ("online-scaled-tuning", (
                "scale_rate", "scale_tradeoff", "scale_tuned_exists",
                "scale_tuned_regret", "scaleRate",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEntropy." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_ensemble_split_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-ensemble-support", (
                "ensemble_gap", "ensemble_norm", "ensemble_price",
                "ensemble_linear",
            )),
            ("online-ensemble-feedback", (
                "ensemble_pair", "ensemble_delta", "ensemble_controller",
                "ensembleMix", "ensembleCharge",
            )),
            ("online-ensemble-split", (
                "ensemble_split", "ensemble_identity", "ensemble_transfer",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEnsemble." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_geometric_radius_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-ensemble-grid", (
                "grid_round", "grid_height", "grid_cover",
                "gridDepth", "gridRadius",
            )),
            ("online-ensemble-scales", (
                "grid_min", "grid_sum", "grid_log",
            )),
            ("online-ensemble-rate", (
                "grid_rate", "grid_control", "grid_join",
                "grid_finish",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEnsemble." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_projected_expert_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-projected-advice", (
                "advice_iterate", "advice_feasible", "advice_bound",
                "projectedAdvice",
            )),
            ("online-ensemble-run", (
                "ensemble_probability", "ensemble_exists", "ensemble_prefix",
                "ensembleRun",
            )),
            ("online-ensemble-comparison", (
                "ensemble_fees", "ensemble_admissible", "ensemble_expert_bound",
                "ensemble_comparison",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEnsemble." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_doubling_guarantee_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-doubling-balls", (
                "doubling_min", "doubling_start", "doubling_probability",
                "doublingBall", "doublingRun",
            )),
            ("online-doubling-feedback", (
                "algorithm_6_5", "doubling_prefix", "doubling_controller",
            )),
            ("online-doubling-guarantee", (
                "doubling_zero", "doubling_rate", "theorem_6_37",
                "doubling_guarantee",
            )),
            ("online-doubling-schedule", (
                "scheduled_fixed", "scheduled_exists", "scheduled_prefix",
                "scheduledRun",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineEnsemble." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_support_direction_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-support-cut", (
                "equation_6_1", "improvement_cut", "zero_support_min",
            )),
            ("online-ridge-loss", (
                "ridge_convex", "ridge_support", "ridge_ray",
                "example_6_1", "ridgeLoss",
            )),
            ("online-twin-bowl", (
                "bowl_convex", "bowl_support", "bowl_ray",
                "figure_6_2", "twinBowl",
            )),
            ("online-observed-action", (
                "shifted_convex", "shifted_support", "observed_action_failure",
                "shiftedBowl",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_tabular_stage_count_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-stage-visits", (
                "stage_visits_eq", "stage_transitions_eq", "stage_advance",
                "stage_row_sum", "stageVisits", "stageTransitions",
            )),
            ("rl-tabular-stage-model", (
                "stage_unvisited", "stage_observed", "stage_stochastic",
                "stageModel",
            )),
            ("rl-stage-reindex", (
                "stage_reindex", "stage_partition", "stage_pair_bound",
            )),
            ("rl-tabular-stage-potential", (
                "stage_total", "stage_cauchy", "stage_potential",
                "lemma_6_6",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_clipped_bonus_and_harmonic_sum_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-tabular-bonus", (
                "tabular_log_range", "equation_6_1", "tabular_bonus_range",
                "tabular_first_bonus", "tabularLog", "tabularBonus",
            )),
            ("rl-tabular-charges", (
                "double_bonus_le", "tabular_bonus_sum", "refined_bonus_sum",
            )),
            ("rl-harmonic-log-cost", (
                "harmonic_sum_counterexample", "reciprocal_log_step", "sharp_prefix_bound",
                "sharp_prefix_necessary", "tabularPenalty",
            )),
            ("rl-tabular-harmonic", (
                "tabular_penalty_identity", "stage_reciprocal_sum", "tabular_penalty_sum",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_greedy_and_optimism_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-tabular-backup", (
                "tabular_terminal", "equation_6_2", "tabular_value_rule",
                "tabular_value_range", "tabularV", "tabularQ",
            )),
            ("rl-tabular-greedy", (
                "tabular_greedy_max", "tabular_greedy_value", "clipping_tie",
                "tabularGreedy",
            )),
            ("rl-tabular-comparison", (
                "positive_radius", "capped_radius", "local_optimism",
                "optimistic_max",
            )),
            ("rl-tabular-optimism", (
                "optimistic_backup", "optimistic_table", "lemma_6_4",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_one_episode_decomposition_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-tabular-rollout", (
                "pair_from_path", "average_step", "telescope_cost",
                "episode_unroll",
            )),
            ("rl-tabular-calendar", (
                "calendar_end", "calendar_max", "calendar_cap",
                "calendarValue", "calendarAction",
            )),
            ("rl-tabular-model-error", (
                "charge_last", "charge_gap", "policy_subtract",
                "calendar_step", "modelCharge",
            )),
            ("rl-tabular-decomposition", (
                "raw_policy_gap", "chosen_policy_gap", "lemma_6_5",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_uniform_row_concentration_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-visit-prefix", (
                "stage_visits_le", "prefix_counts", "prefix_rows",
                "stream_fraction", "readsRows", "streamWeight",
            )),
            ("rl-visit-deviation", (
                "visit_log_split", "prefix_sign_budget", "fixed_row_event",
                "visitRadius",
            )),
            ("rl-visit-uniformity", (
                "simultaneous_events", "sample_size_event", "prefix_event",
                "row_integral_error",
            )),
            ("rl-visit-concentration", (
                "observed_row_bound", "uniform_row_event", "lemma_6_2",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_fixed_continuation_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-value-deviation", (
                "stream_expectation", "bounded_prefix_tail", "fixed_value_budget",
                "fixed_value_event", "valueRadius",
            )),
            ("rl-value-uniformity", (
                "continuation_range", "uniform_fixed_prefixes", "lemma_6_3",
                "trueContinuation",
            )),
            ("rl-model-accuracy", (
                "model_event", "backward_estimate", "calendar_optimism",
                "modelAccuracy",
            )),
            ("rl-visit-optimism", (
                "probability_span", "adaptive_estimate", "planned_range",
                "optimism_and_prediction",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_episode_regret_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-episode-history", (
                "known_policy_test", "transition_average", "state_occupancy",
                "knownBefore", "followsModel",
            )),
            ("rl-episode-occupancy", (
                "pair_occupancy", "visits_known", "occupancy_price",
                "expected_visit_cost",
            )),
            ("rl-episode-return", (
                "reward_by_occupancy", "weighted_reward", "expected_episode_reward",
            )),
            ("rl-episode-regret", (
                "episode_gap_range", "regret_reward_identity", "expected_regret_range",
                "regret_by_visit_cost", "expectedRegret",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_regret_rows_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-exploration-price", (
                "bonus_state_bound", "bonus_with_error", "planned_charge_bound",
                "visitCoefficient",
            )),
            ("rl-greedy-episode", (
                "selected_episode", "charge_average_le", "episode_charge_le",
                "greedy_episode_regret", "greedyEpisode", "episodePrice",
            )),
            ("rl-regret-comparison", (
                "simultaneous_comparison", "price_rate_identity", "regret_from_comparison",
            )),
            ("rl-regret-on-rows", (
                "regret_on_rows", "reward_shortfall_on_rows", "inverse_failure_budget",
                "tuned_regret_on_rows",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_sampling_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-product-selection", (
                "cell_exchange_mass", "refresh_integral", "branch_preserved",
                "selected_integral",
            )),
            ("rl-visit-address", (
                "later_visit_strict", "address_agrees", "address_injective",
                "rowAddress",
            )),
            ("rl-table-history", (
                "prefix_agrees", "past_preserved", "decision_preserved",
                "address_preserved", "pastAgrees", "tableExecution",
            )),
            ("rl-table-transition", (
                "history_transition", "product_follows_model", "product_experiment",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_run_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-empirical-policy", (
                "counts_agree", "empirical_agrees", "empirical_policy_causal",
                "empirical_policy_greedy", "empiricalPolicy",
            )),
            ("rl-episode-log", (
                "record_path_step", "earlier_log", "written_episode",
                "recordPath", "recordEpisodes",
            )),
            ("rl-generated-execution", (
                "earlier_record", "generated_pair", "generated_read",
                "generated_table",
            )),
            ("rl-tabular-ucbvi", (
                "generated_ucbvi", "greedy_table_regret", "ucbvi_from_empty",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_coordinate_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-hit-deviation", (
                "hit_stats", "hit_tail", "coordinate_loosen",
                "coordinate_prefix", "coordinateRadius",
            )),
            ("rl-coordinate-event", (
                "refined_budget", "all_coordinates", "empty_coordinate",
                "lemma_6_8", "refinedLog",
            )),
            ("rl-transition-charge", (
                "root_charge", "bounded_charge", "coordinate_sum",
                "lemma_6_9", "rowCorrection",
            )),
            ("rl-uniform-charge", (
                "uniform_charges", "table_charges",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_tabular_gap_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-weighted-episode", (
                "horizon_power", "power_cost_sum", "scaled_step",
            )),
            ("rl-restarted-rollout", (
                "weighted_episode", "weighted_tail", "terminal_gap",
                "restartModel", "optimismGap",
            )),
            ("rl-optimism-gap", (
                "target_optimism", "true_value_bonus", "gap_box",
                "refined_charge", "targetAccuracy",
            )),
            ("rl-gap-recursion", (
                "gap_step", "gap_iteration", "gap_estimate",
                "lemma_6_10",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_refined_episode_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-excess-weight", (
                "excess_increment", "excess_series", "excess_horizon",
                "excessPower",
            )),
            ("rl-gap-transfer", (
                "transfer_mean", "transfer_step", "gap_transfers",
                "future_average", "tailTransfer",
            )),
            ("rl-episode-charges", (
                "charge_total", "charge_budget", "optimal_charge",
                "refined_episode", "refinedCost",
            )),
            ("rl-refined-episode", (
                "greedy_episode_cost", "penalty_nonnegative", "lemma_6_11",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_refined_ucbvi_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-refined-event", (
                "half_refined_log", "split_remainder", "refined_event",
                "refinedPrice",
            )),
            ("rl-refined-counting", (
                "refined_price_nonneg", "refined_coefficient", "refined_path_cost",
                "refinedScale",
            )),
            ("rl-refined-occupancy", (
                "refined_occupancy", "mean_refined_charge", "charged_expectation",
                "refined_comparison", "occupiedCosts",
            )),
            ("rl-refined-ucbvi", (
                "refined_regret_on_rows", "refined_table_regret", "theorem_6_7",
                "tuned_ucbvi",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRLProof.RL.TabularExploration." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning"], nodes[key]["books"])

    def test_sparseleader_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-known-penalty", (
                "past_conflict", "unknown_linear_loss", "known_penalty",
            )),
            ("online-shrinkage", (
                "threshold_middle", "threshold_right", "threshold_left",
                "threshold_stationary", "softThreshold",
            )),
            ("online-threshold-minimum", (
                "abs_cost_growth", "threshold_growth", "threshold_characterization",
                "threshold_optimality", "absCost",
            )),
            ("online-sparse-leader", (
                "sparse_separation", "sparse_thresholds", "example_7_24",
                "l1Objective",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_exactleader_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-loss-curvature", (
                "curved_restrict", "positive_totals", "curved_total",
                "chord_restriction", "curvedLosses",
            )),
            ("online-exact-decisions", (
                "curved_cast", "closed_prefix", "empty_choices",
                "exact_decisions",
            )),
            ("online-exact-stability", (
                "exact_stability", "chain_comparator", "exact_regret",
            )),
            ("online-exact-bounds", (
                "corollary_7_25", "exact_logarithm", "affine_zero_curvature",
                "zero_start_failure",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_quadraticfeedback_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-quadratic-trace", (
                "quad_objective", "algorithm_7_5", "quad_past",
                "quad_append", "quadLoss", "quadTrace",
            )),
            ("online-quadratic-transfer", (
                "quad_gap", "quad_transfer", "quad_chord",
                "quad_tangent",
            )),
            ("online-weighted-projection", (
                "quad_expand", "quad_square", "quad_order",
                "equation_7_9", "quadCenter",
            )),
            ("online-quadratic-leader", (
                "quad_generate", "quad_family", "quad_regret",
                "quad_empty_penalty",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_meanleader_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-guessing-dual", (
                "guess_support", "guess_norm", "guess_dual_bound",
                "guess_losses", "guessDual",
            )),
            ("online-mean-leader", (
                "guess_objective", "guess_choices", "guess_trace",
                "guess_descent",
            )),
            ("online-guessing-leader", (
                "guess_charge", "guess_adaptive", "guess_log",
                "example_7_26",
            )),
            ("online-residual-identity", (
                "residual_step", "residual_sum", "residual_best",
                "residual_comparator",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_proximaloperator_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-proximal-cost", (
                "prox_finite", "prox_domain", "prox_closed",
                "prox_shape", "proxCost",
            )),
            ("online-proximal-minimum", (
                "prox_contact", "prox_attained", "prox_growth",
                "prox_optimality",
            )),
            ("online-proximal-operator", (
                "prox_spec", "equation_7_8", "prox_descent",
                "prox_implicit", "prox",
            )),
            ("online-proximal-geometry", (
                "prox_indicator", "prox_firm", "prox_lipschitz",
                "prox_fixed",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineConvex." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_newtongeometry_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-local-matrix", (
                "semidefinite_square", "semidefinite_reverse", "equation_7_10",
                "zero_local_matrix", "matrixLower", "matrixModel",
            )),
            ("online-matrix-surrogate", (
                "matrix_model_support", "matrix_square_chord", "matrix_model_chord",
                "matrix_model_transfer",
            )),
            ("online-newton-geometry", (
                "newton_matrix_succ", "newton_positive", "matrix_half_curvature",
                "remark_7_27", "newtonMatrix",
            )),
            ("online-newton-prefix", (
                "newton_square", "newton_prefix_succ", "newton_prefix_chord",
                "newton_prefix_curvature", "newtonPrefix",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_newtoncharge_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-newton-choice", (
                "newton_obj", "newton_choices", "newton_strong",
                "newton_argmin", "newtonPenalty", "newtonLoss",
            )),
            ("online-newton-path", (
                "newton_causal", "newton_append", "newton_generate",
                "newton_initial",
            )),
            ("online-newton-stability", (
                "norm_support_growth", "newton_point_support", "newton_step_growth",
                "newton_stability",
            )),
            ("online-newton-regret", (
                "newton_model_gap", "regularized_chain", "newton_regret",
                "equation_7_11",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_quarticexample_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-quartic-remainder", (
                "first_loss_remainder", "second_loss_remainder", "quartic_uniform",
                "quartic_supports", "quarticPair", "quarticFeedback",
            )),
            ("online-quartic-witness", (
                "quartic_origin", "quartic_selected", "quartic_not_uniform",
                "quartic_initial_cost", "quarticLocal",
            )),
            ("online-direct-path", (
                "direct_prefix_formula", "direct_pair_play", "model_prefix_formula",
                "different_second_decisions",
            )),
            ("online-direct-charge", (
                "direct_pair_regret", "direct_pair_charge", "direct_pair_obstruction",
                "model_pair_check", "scalarInverseCharge",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_onsdirection_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-ons-matrix", (
                "ons_psd", "ons_square", "ons_zero_direction",
                "ons_model", "onsIncrement",
            )),
            ("online-ons-curvature", (
                "ons_gap", "equation_7_12", "directional_smaller",
                "directional_pair", "directionalGrowth",
            )),
            ("online-ons-decisions", (
                "ons_objective", "ons_play", "ons_argmin",
                "ons_causal", "onsPrefix", "onsDecisions",
            )),
            ("online-ons-guarantee", (
                "ons_generate", "algorithm_7_6", "ons_matrix",
                "ons_regret",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_onsspectrum_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-rank-update", (
                "outer_identity_det", "det_add_outer", "det_remove_gram",
                "slope_matrix_positive", "slopeMatrix",
            )),
            ("online-updated-charge", (
                "slope_det_step", "updated_charge_identity", "updated_charge_range",
                "updated_charge_log",
            )),
            ("online-gram-spectrum", (
                "prefix_gram_psd", "shifted_spectrum_det", "slope_det_ratio",
                "slope_log_spectrum",
            )),
            ("online-newton-potential", (
                "updated_cost_sum", "updated_log_bound", "lemma_7_29",
                "updated_norm_bound",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_onsdimension_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-slope-trace", (
                "slope_spectrum_nonneg", "slope_spectrum_trace", "slope_spectrum_le",
                "slope_trace_zero", "slopeSpectrum",
            )),
            ("online-spectral-mean", (
                "log_arithmetic_mean", "log_shift_mean", "spectral_subset_bound",
                "spectral_linear_bound", "slopeLogSum",
            )),
            ("online-slope-dimension", (
                "spectral_energy_bound", "spectral_positive_count", "spectral_dimension_bound",
                "spectrum_cost_zero", "positiveModes",
            )),
            ("online-ons-regret", (
                "ons_spectral_regret", "ons_energy_regret", "ons_dimension_regret",
                "ons_bounded_run",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.Leader." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_exp_concavity_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-newton-comparison", (
                "ons_square_slope", "ons_square_model", "ons_square_curvature",
                "ons_increment_ne_hessian",
            )),
            ("online-exp-concavity", (
                "exp_weight_top", "exp_weight_real", "exp_weight_nonneg",
                "exp_concave_iff", "expWeight", "IsExpConcaveOn",
            )),
            ("online-exp-concavity-rules", (
                "exp_weight_power", "exp_concave_smaller", "exp_concave_affine",
                "exp_concave_linear_shift",
            )),
            ("online-exp-convexity", (
                "exp_weight_height_iff", "exp_concave_epigraph", "exp_concave_finite",
                "exp_concave_global",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.ExpConcavity." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_exp_normal_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-normal-segment", (
                "plane_axis_inner", "vertical_unit", "vertical_vanishes",
                "horizontal_geometry", "planeAxis", "horizontalSegment",
                "verticalLoss",
            )),
            ("online-normal-loss", (
                "vertical_smooth", "vertical_weight", "vertical_exp_concave",
                "vertical_gradient",
            )),
            ("online-normal-obstruction", (
                "vertical_hessian", "vertical_strict", "vertical_failure",
                "exp_hessian_counterexample",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.ExpConcavity." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_exp_square_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-weight-path", (
                "weight_path_mem", "concave_on_paths", "weight_slope_deriv",
                "weight_bend_deriv", "weightPath", "weightSlope",
                "weightBend",
            )),
            ("online-weight-curvature", (
                "weight_rate_deriv", "weight_second_deriv", "concave_on_unit_iff",
                "weight_path_criterion", "weightRate",
            )),
            ("online-exp-hessian", (
                "exp_concave_chords", "exp_concave_of_hessian", "square_loss_gradient",
                "square_loss_hessian",
            )),
            ("online-square-exp", (
                "square_loss_chord", "square_loss_rank_one", "square_loss_exp_iff",
                "square_loss_exp_ball",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.ExpConcavity." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_exp_logistic_ownership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-margin-score", (
                "margin_score_deriv", "margin_rate_deriv", "margin_sigmoid_bound",
                "margin_score_concave", "marginScore", "marginRate",
            )),
            ("online-logistic-exp", (
                "exp_concave_subset", "margin_halfspace", "margin_score_ball",
                "logistic_exp_ball",
            )),
            ("online-exp-constant", (
                "exp_weight_injective", "global_concave_nonneg", "global_exp_constant",
                "global_exp_cases",
            )),
            ("online-exp-ray", (
                "ray_log_value", "ray_log_weight", "ray_log_exp_concave",
                "ray_log_example", "rayLogLoss",
            )),
        ):
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:BanditRL.OnlineLearning.ExpConcavity." + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_sleeping_kt_and_policy_comparisons_have_distinct_owners(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-sleeping-kt", ("sleeper", "stake_past", "stake_round", "awake_results")),
            ("online-countable-kt", ("streamPlay", "visits", "visited_charge", "stream_results")),
            ("rl-performance-difference", ("signed_results", "stationary_difference", "contrast_results")),
        ):
            is_rl = slug == "rl-performance-difference"
            prefix = "BanditRLProof.DiscountedRL." if is_rl else "BanditRL.OnlineExperts."
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + prefix + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["reinforcement-learning" if is_rl else "online-learning"], nodes[key]["books"])

    def test_sleeping_reduction_components_have_distinct_chapters(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("online-ray-reduction", ("raySlope", "ray_regret", "raw_refuted", "branch_result")),
            ("online-sleeping-reduction", ("activePlay", "sleep_equal", "sleep_transfer", "simplex_sleep")),
            ("online-skipping-kt", ("skipPlay", "skip_update", "skip_regret", "unit_domain", "unit_bound")),
        ):
            prefix = "BanditRL.OnlineKT." if slug == "online-skipping-kt" else "BanditRL.OnlineExperts."
            chapter = "teaching:" + slug
            for name in names:
                key = "declaration:" + prefix + name
                self.assertIn(key, by_id[chapter])
                self.assertEqual([chapter], nodes[key]["chapters"])
                self.assertEqual(["online-learning"], nodes[key]["books"])

    def test_horizon_results_have_unique_book_membership(self):
        registry = self.registry(verified=True)
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        for slug, names in (
            ("rl-stage-suffix", ("greedyTail", "tail_exact", "self_iff", "sweep_tail", "finite_self")),
            ("online-paced-betting", ("fraction", "log_path", "ftrl_estimate", "pace_growth", "pace_expert")),
            ("online-paced-oco", ("pacePlay", "play_past", "play_update", "play_regret", "play_sqrt")),
        ):
            is_rl = slug == "rl-stage-suffix"
            book = "reinforcement-learning" if is_rl else "online-learning"
            prefix = "BanditRLProof.StageControl." if is_rl else "BanditRL.OnlineExperts."
            for name in names:
                key = "declaration:" + prefix + name
                self.assertIn(key, by_id["teaching:" + slug])
                self.assertEqual(["teaching:" + slug], nodes[key]["chapters"])
                self.assertEqual([book], nodes[key]["books"])

    def test_stationary_rl_preserves_shared_finite_horizon_membership(self):
        registry = self.registry()
        nodes = membership_index(registry)
        by_id = {c["id"]: set(c["node_ids"]) for c in registry["chapters"]}
        stationary = by_id["teaching:rl-stationary"]
        finite = by_id["teaching:finite-horizon-rl"]
        self.assertTrue(stationary.isdisjoint(finite))
        for name in ("stationary_consistency", "deterministic_consistency",
                     "stationary_resolvent", "countable_stationary_resolvent",
                     "finite_stationary_occupation", "countable_stationary_occupation"):
            key = "declaration:BanditRLProof.DiscountedRL." + name
            self.assertIn(key, stationary)
            self.assertEqual(["reinforcement-learning"], nodes[key]["books"])
        for decl in self.declarations:
            if decl["module"].startswith(("BanditRLProof.RL.FiniteHorizon",
                                          "BanditRLProof.RL.StoppedReturnJointError")):
                self.assertIn("declaration:" + decl["full_name"], finite)

    def test_online_integration_keeps_one_registry_and_bounded_scope(self):
        nodes = membership_index(self.registry(verified=True))
        online_modules = {
            "BanditRLProof.OnlineConvexExtended",
            "BanditRLProof.OnlineConvexExamples",
            "BanditRLProof.OnlineConvexClosures",
            "BanditRLProof.OnlineConvexSums",
            "BanditRLProof.OnlineConstraintFiniteLoss",
            "BanditRLProof.OnlineConvexOptimality",
            "BanditRLProof.OnlineConvexBarycenter",
            "BanditRLProof.OnlineExpectation",
            "BanditRLProof.OnlineConvexMinorant",
            "BanditRLProof.OnlineJensen",
            "BanditRLProof.OnlineClosedProper",
            "BanditRLProof.OnlineSubgradientBasic",
            "BanditRLProof.OnlineSubgradientInterior",
            "BanditRLProof.OnlineSubgradientDifferentiability",
            "BanditRLProof.OnlineSubgradientSum",
            "BanditRLProof.OnlineSubgradientAbsolute",
            "BanditRLProof.OnlineNormalCone",
            "BanditRLProof.OnlineSubgradientMax",
            "BanditRLProof.OnlineHinge",
            "BanditRLProof.OnlineAffineSubgradient",
            "BanditRLProof.OnlineLipschitzSubgradient",
            "BanditRLProof.OnlineConvexNondifferentiability",
            "BanditRLProof.OnlineConvexUncountability",
            "BanditRLProof.OnlineSubgradientDescent",
            "BanditRLProof.OnlineLearningAsymptotic",
            "BanditRLProof.OnlineLearningFTL",
            "BanditRLProof.OnlineFTLFailure",
            "BanditRLProof.OnlineGuessingOGD",
            "BanditRLProof.OnlineGuessingLower",
            "BanditRLProof.OnlineGuessingComparison",
            "BanditRLProof.OnlineHuber",
            "BanditRLProof.OnlineLearningFoundations",
            "BanditRLProof.OnlineLearningHistory",
            "BanditRLProof.OnlineLearningIID",
            "BanditRLProof.OnlineLearningInformation",
            "BanditRLProof.OnlineLearningMean",
            "BanditRLProof.OnlineLearningRegret",
            "BanditRLProof.OnlineLearningStochastic",
            "BanditRLProof.OnlineConvexFirstOrder",
            "BanditRLProof.OnlineGradientDescent",
            "BanditRLProof.OnlineGradientDescentVariable",
            "BanditRLProof.OnlineGradientDescentSource",
        }
        declarations = [d for d in self.declarations if d["module"] in online_modules]
        self.assertEqual(275, len(declarations))
        for declaration in declarations:
            key = "declaration:" + declaration["full_name"]
            self.assertIn("online-learning", nodes[key]["books"])
        for name in ("BanditRL.OnlineConvex.example_2_5",
                     "BanditRL.OnlineConvex.example_2_6"):
            self.assertIn("online-learning", nodes["declaration:" + name]["books"])
        self.assertIn("bandit", nodes["declaration:BanditRLProof.FiniteBanditModel"]["books"])

    def test_closed_proper_source_uses_shared_extended_indicator(self):
        registry = self.registry()
        nodes = membership_index(registry)
        chapter = next(c for c in registry["chapters"] if c["id"] == "teaching:online-closed-proper")
        for name in ("sourceClosed_iff_lowerSemicontinuous", "sourceClosed_indicator_iff", "sourceProper_indicator_iff"):
            key = "declaration:BanditRL.OnlineConvex." + name
            self.assertIn(key, chapter["node_ids"])
            self.assertEqual(["online-learning"], nodes[key]["books"])
        self.assertIn("declaration:BanditRL.OnlineConvex.extendedIndicator", nodes)
        scope = next(c for c in self.chapters if c["slug"] == "online-closed-proper")
        self.assertIn("Chapter 2 and the whole book remain incomplete.", scope["completion_definition"])

    def test_subgradient_basic_source_uses_global_support_registry(self):
        registry = self.registry()
        nodes = membership_index(registry)
        chapter = next(c for c in registry["chapters"] if c["id"] == "teaching:online-subgradient-basic")
        for name in ("SourceSubdifferential", "subgradient_point_finite", "theorem_2_21"):
            key = "declaration:BanditRL.OnlineConvex." + name
            self.assertIn(key, chapter["node_ids"])
            self.assertEqual(["online-learning"], nodes[key]["books"])
        scope = next(c for c in self.chapters if c["slug"] == "online-subgradient-basic")
        self.assertIn("Chapter 2 and the whole book remain incomplete.", scope["completion_definition"])

    def test_interior_subgradient_uses_shared_producer(self):
        registry = self.registry()
        nodes = membership_index(registry)
        chapter = next(c for c in registry["chapters"] if c["id"] == "teaching:online-subgradient-interior")
        key = "declaration:BanditRL.OnlineConvex.subgradient_exists_of_domain_interior"
        self.assertIn(key, chapter["node_ids"])
        self.assertEqual(["online-learning"], nodes[key]["books"])
        self.assertIn("declaration:BanditRL.OnlineConvex.affine_support_of_domain_interior", nodes)
        scope = next(c for c in self.chapters if c["slug"] == "online-subgradient-interior")
        self.assertIn("Chapter 2 and the whole book remain incomplete.", scope["completion_definition"])

    def test_online_foundations_use_the_shared_registry(self):
        registry = self.registry()
        nodes = membership_index(registry)
        chapter = next(c for c in registry["chapters"] if c["id"] == "teaching:online-foundations")
        for name in ["lemma_1_2", "theorem_1_3", "meanPredict_noRegret", "iid_meanPredict_excess"]:
            key = "declaration:BanditRL.OnlineLearning." + name
            self.assertIn(key, chapter["node_ids"])
            self.assertEqual(["online-learning"], nodes[key]["books"])
        self.assertIn("teaching:online-ogd", next(b for b in self.config["books"]
                      if b["id"] == "online-learning")["chapter_refs"])


    def test_chapter_two_recurrences_stop_before_the_next_declaration(self):
        nodes = membership_index(self.registry())
        declarations = {d["full_name"]: d for d in self.declarations}
        for name, next_name in (
            ("BanditRL.OnlineGradientDescent.iterate", "regret"),
            ("BanditRL.OnlineGradientDescent.iterateVariable", "regretVariable"),
            ("BanditRL.OnlineSubgradientDescent.iterate", "regret"),
            ("BanditRL.OnlineLearning.prefixCoefficient", "linearFTLPredict"),
        ):
            with self.subTest(name=name):
                declaration = declarations[name]
                lines = (site.ROOT / declaration["file"]).read_text(encoding="utf-8").splitlines()
                start = declaration["line"] - 1
                expected = "\n".join(lines[start:start + 3])
                self.assertEqual(2, expected.count("\n  | "))
                self.assertEqual(expected, declaration["statement"])
                self.assertNotIn("def " + next_name, expected)
                key = "declaration:" + name
                self.assertEqual(hashlib.sha256(expected.encode()).hexdigest(),
                                 nodes[key]["statement_sha256"])
                following = name.rsplit(".", 1)[0] + "." + next_name
                self.assertIn("declaration:" + following, nodes)
                self.assertTrue(declarations[following]["statement"].startswith("def " + next_name + " "))

    def test_ftl_failure_source_uses_shared_registry_with_chapter_boundary(self):
        registry = self.registry()
        nodes = membership_index(registry)
        chapter = next(c for c in registry["chapters"] if c["id"] == "teaching:online-ftl-failure")
        key = "declaration:BanditRL.OnlineLearning.example_2_10"
        self.assertIn(key, chapter["node_ids"])
        self.assertEqual(["online-learning"], nodes[key]["books"])
        scope = next(c for c in self.chapters if c["slug"] == "online-ftl-failure")
        self.assertIn("not an all-algorithm lower bound or Chapter 2/book completion.", scope["completion_definition"])

    def test_derived_guessing_statements_do_not_claim_printed_source_attribution(self):
        readings = site.load_json(site.CONTENT_DIR / "readings.json")["readings"]
        reading = copy.deepcopy(next(r for r in readings if r["slug"] == "online-guessing-ogd"))
        chapter = next(c for c in self.chapters if c["slug"] == "online-guessing-ogd")
        rendered = site.render_reading_guide("chapters/online-guessing-ogd/index.html", chapter, reading)
        self.assertIn("Derived instantiation of source guarantee", rendered)
        self.assertIn("Derived library result", rendered)
        self.assertEqual(3, rendered.count("Source context at"))
        self.assertNotIn("Source theorem · faithful restatement", rendered)
        self.assertNotIn("for the original statement and full assumptions", rendered)
        for theorem in reading["source_theorems"]:
            theorem.pop("statement_provenance")
        source_default = site.render_reading_guide("chapters/online-guessing-ogd/index.html", chapter, reading)
        self.assertEqual(3, source_default.count("for the original statement and full assumptions"))
        reading["source_theorems"][0]["statement_provenance"] = "unreviewed"
        with self.assertRaises(ValueError):
            site.render_reading_guide("chapters/online-guessing-ogd/index.html", chapter, reading)

    def test_guessing_ogd_source_uses_shared_registry_with_chapter_boundary(self):
        registry = self.registry()
        nodes = membership_index(registry)
        chapter = next(c for c in registry["chapters"] if c["id"] == "teaching:online-guessing-ogd")
        key = "declaration:BanditRL.OnlineGradientDescent.example_2_14"
        self.assertIn("declaration:BanditRL.OnlineGradientDescent.guessing_squared_horizon_lower", chapter["node_ids"])
        self.assertIn(key, chapter["node_ids"])
        self.assertEqual(["online-learning"], nodes[key]["books"])
        scope = next(c for c in self.chapters if c["slug"] == "online-guessing-ogd")
        self.assertIn("not completion of Chapter2", scope["completion_definition"])

    def test_huber_source_uses_shared_registry_with_chapter_boundary(self):
        registry = self.registry()
        nodes = membership_index(registry)
        chapter = next(c for c in registry["chapters"] if c["id"] == "teaching:online-huber")
        for name in ("huber_linear_hasGradientAt", "huber_regret_fixed", "huber_average_eventually"):
            key = "declaration:BanditRL.OnlineHuber." + name
            self.assertIn(key, chapter["node_ids"])
            self.assertEqual(["online-learning"], nodes[key]["books"])
        scope = next(c for c in self.chapters if c["slug"] == "online-huber")
        self.assertIn("does not complete Chapter 2", scope["completion_definition"])

    def test_preview_badge_cannot_borrow_evidence_from_another_declaration(self):
        source = ('<details class="declaration" id="a"><summary>'
                  '<span class="status source">Source indexed</span></summary></details>'
                  '<details class="declaration" id="b"><summary>'
                  '<span class="status compiled">Compiled</span></summary></details>')
        self.assertTrue(declaration_has_expected_badge(source, "a", False))
        self.assertFalse(declaration_has_expected_badge(source, "a", True))
        self.assertTrue(declaration_has_expected_badge(source, "b", True))
        self.assertFalse(declaration_has_expected_badge(source, "b", False))
        self.assertFalse(declaration_has_expected_badge(source, "missing", True))

    def test_navigation_has_one_current_page_and_shared_chapter_context(self):
        saved = (site.SITE_CHAPTERS, site.SITE_BOOKS, site.SITE_TEXTBOOK_SPINE, site.SITE_REGISTRY)
        try:
            site.SITE_CHAPTERS, site.SITE_BOOKS = self.chapters, self.config
            site.SITE_TEXTBOOK_SPINE, site.SITE_REGISTRY = self.spine, self.registry()
            for path, key in [("chapters/finite-horizon-rl/index.html", "finite-horizon-rl"),
                              ("chapters/online-ogd/index.html", "online-ogd"),
                              ("textbook-spine/chapter-17-high-probability/index.html", "textbook-spine"),
                              ("books/bandit/index.html", "bandit")]:
                source = site.layout(path, "Fixture", "", [], key, False, "fixture")
                nav = source.split('<nav class="sidebar-nav"', 1)[1].split('</nav>', 1)[0]
                self.assertEqual(1, nav.count('aria-current="page"'))
                self.assertNotIn("Learn · Book map", nav)
                self.assertNotIn("Textbook spine · Part IV", nav)
                self.assertEqual(len(self.chapters), nav.count('class="book-nav-link"'))
                self.assertEqual(5, nav.count('class="spine-nav-link"'))
                collector = LinkCollector()
                collector.feed(source)
                expected_groups = expected_navigation_groups(self.config["books"], {c["slug"] for c in self.chapters})
                self.assertEqual(expected_groups, set(collector.nav_group_ids))
                self.assertEqual(len(expected_groups), collector.nav_group_count)
                bandit_nav = nav.split('data-nav-group="bandit-book"', 1)[1].split('</details>', 1)[0]
                self.assertNotIn('chapters/online-', bandit_nav)
                online_nav = nav.split('data-nav-group="online-learning-book"', 1)[1].split('</details>', 1)[0]
                online_links = LinkCollector()
                online_links.feed(online_nav)
                self.assertEqual(len(ONLINE_LEARNING_ROUTES), online_links.book_nav_link_count)
                self.assertCountEqual(
                    [site.href_from(path, f"chapters/{slug}/index.html") for slug in ONLINE_LEARNING_ROUTES],
                    [value for attr, value in online_links.links if attr == "href"],
                )
                self.assertNotIn('chapters/probability/', online_nav)
            breadcrumb = site.render_book_breadcrumb("chapters/finite-horizon-rl/index.html")
            self.assertIn("Reinforcement Learning Book", breadcrumb)
            online_breadcrumb = site.render_book_breadcrumb("chapters/online-ogd/index.html")
            self.assertIn("Online Learning Book", online_breadcrumb)
            self.assertNotIn("Bandit Book", online_breadcrumb)
        finally:
            site.SITE_CHAPTERS, site.SITE_BOOKS, site.SITE_TEXTBOOK_SPINE, site.SITE_REGISTRY = saved

    def test_entropy_pairing_reference_is_local_and_escaped(self):
        anchor = site.decl_anchor("BanditRL.OnlineEntropy.weightedEntropy_pairing")
        url = f"../online-entropy-gap/index.html#{anchor}-teaching"
        step = {"references": [{"label": "Pairing <proof>", "url": url}]}
        self.assertEqual(site.render_proof_step_references(step),
                         f'<p class="proof-bridge-references"><a href="{url}">Pairing &lt;proof&gt;</a></p>')
        self.assertEqual(site.render_proof_step_references({}), "")
        for refs in ("invalid", [None], [{"url": url, "label": " "}],
                     [{"url": "https://example.invalid/", "label": "external"}]):
            with self.subTest(refs=refs), self.assertRaises(ValueError):
                site.render_proof_step_references({"references": refs})

    def test_kt_wealth_and_endpoints_keep_distinct_module_owners(self):
        chapters = {chapter["slug"]: chapter for chapter in self.chapters}
        self.assertEqual(
            ["BanditRLProof/OnlineKTPotential.lean"],
            chapters["online-kt-endpoints"]["module_globs"],
        )
        wealth_names = {"ktPrefix", "ktWealth", "ktPrefix_succ", "ktPotential_interpolate",
                        "ktPotential_le_wealth", "ktPotential_exp_lower", "ktWealth_two_step"}
        owners = {decl["full_name"]: decl["chapter"] for decl in self.declarations}
        for name in wealth_names:
            self.assertEqual("online-kt-wealth", owners["BanditRL.OnlineKT." + name])
        for name in ("ktPotential", "ktPotential_initial", "ktPotential_endpoint"):
            self.assertEqual("online-kt-endpoints", owners["BanditRL.OnlineKT." + name])

    def test_online_routes_preserve_bandit_coverage_and_shared_identity(self):
        with patch.multiple(site, SITE_CHAPTERS=self.chapters, SITE_BOOKS=self.config,
                            SITE_TEXTBOOK_SPINE=self.spine):
            banner = site.render_primary_textbook_banner()
            self.assertIn("10 source-mapped routes", banner)
            self.assertIn("9 canonical cores compiled", banner)
            self.assertNotIn("13 source-mapped routes", banner)
            self.assertEqual("online-learning", site.primary_teaching_book("online-ogd")["id"])
            self.assertEqual("bandit", site.primary_teaching_book("probability")["id"])
            online = site.teaching_chapters_for_book("online-learning", owned_only=True)
            self.assertEqual(ONLINE_LEARNING_ROUTES,
                             {chapter["slug"] for chapter in online})
            shared = site.teaching_chapters_for_book("online-learning")
            self.assertIn("probability", {chapter["slug"] for chapter in shared})
            chapter_slugs = {chapter["slug"] for chapter in self.chapters}
            bandit_chapters = expected_book_chapters(self.config["books"], "bandit", chapter_slugs)
            self.assertEqual(10, len(bandit_chapters))
            self.assertIn("probability", bandit_chapters)
            self.assertFalse(any(slug.startswith("online-") for slug in bandit_chapters))
            self.assertIn("online-learning-book", expected_navigation_groups(self.config["books"], chapter_slugs))
            shared_only = copy.deepcopy(self.config)
            online_book = next(b for b in shared_only["books"] if b["id"] == "online-learning")
            online_book["chapter_refs"] = ["teaching:probability", "teaching:exp3"]
            self.assertNotIn("online-learning-book", expected_navigation_groups(shared_only["books"], chapter_slugs))

    def test_cucb_mapping_uses_canonical_nodes_without_preview_promotion(self):
        registry = self.registry()
        topic = next(t for t in self.wiki["topics"] if t["id"] == "combinatorial")
        setting = next(t for t in registry["settings"] if t["id"] == "combinatorial")
        self.assertEqual("mapped-reviewed-partial", setting["status"])
        self.assertFalse(setting["formalization"]["topic_complete"])
        expected = {"declaration:" + r["name"] for r in topic["formalization"]["declarations"]}
        self.assertEqual(expected, set(setting["node_ids"]))
        nodes = membership_index(registry)
        for key in expected:
            self.assertEqual("source", nodes[key]["status"])
            self.assertIn("combinatorial", nodes[key]["settings"])

    def test_topic_mapping_rejects_stale_or_dangling_references(self):
        for mutation, message in [("hash", "statement hash drift"), ("name", "unknown topic declaration"), ("duplicate", "duplicate topic declaration")]:
            with self.subTest(mutation=mutation):
                wiki = copy.deepcopy(self.wiki)
                refs = next(t for t in wiki["topics"] if t["id"] == "combinatorial")["formalization"]["declarations"]
                if mutation == "hash":
                    refs[0]["statement_sha256"] = "0" * 64
                elif mutation == "name":
                    refs[0]["name"] = "Not.A.Declaration"
                else:
                    refs.append(copy.deepcopy(refs[0]))
                with self.assertRaisesRegex(ValueError, message):
                    self.registry(wiki=wiki)

    def test_topic_mapping_cannot_claim_independent_acceptance(self):
        wiki = copy.deepcopy(self.wiki)
        next(t for t in wiki["topics"] if t["id"] == "combinatorial")["formalization"]["semantic_status"] = "accepted"
        with self.assertRaisesRegex(ValueError, "pending independent review"):
            self.registry(wiki=wiki)

    def test_reviewed_heavy_tail_membership_does_not_promote_preview_or_topic(self):
        registry = self.registry()
        setting = next(t for t in registry["settings"] if t["id"] == "heavy-tailed")
        self.assertEqual("mapped-reviewed-partial", setting["status"])
        self.assertFalse(setting["formalization"]["topic_complete"])
        names = {r["name"] for r in setting["formalization"]["declarations"]}
        self.assertIn("BanditRLProof.HeavyTail.SourcePolicy.robust_expected_regret", names)
        self.assertIn("BanditRLProof.HeavyTail.SourceCounterexample.literal_printed_bound_false", names)
        nodes = membership_index(registry)
        for key in setting["node_ids"]:
            self.assertEqual("source", nodes[key]["status"])
            self.assertIn("heavy-tailed", nodes[key]["settings"])

    def test_reviewed_mapping_rejects_proof_body_drift_with_same_statement(self):
        original_read = Path.read_bytes
        def changed_proof(path):
            if path.as_posix().endswith("BanditRLProof/HeavyTailSourceConfidence.lean"):
                return b"changed proof, same indexed statement"
            return original_read(path)
        with patch.object(Path, "read_bytes", changed_proof):
            with self.assertRaisesRegex(ValueError, "reviewed module hash drift"):
                self.registry()

    def test_reviewed_mapping_accepts_line_ending_renderings_of_reviewed_modules(self):
        original_read = Path.read_bytes
        for rendering in ("crlf", "lf"):
            def rerendered(path, rendering=rendering):
                data = original_read(path)
                if path.suffix == ".lean" or (path.suffix == ".json" and "runs" in path.parts):
                    data = data.replace(b"\r\n", b"\n")
                    if rendering == "crlf":
                        data = data.replace(b"\n", b"\r\n")
                return data
            with self.subTest(rendering=rendering), patch.object(Path, "read_bytes", rerendered):
                self.registry()

    def test_reviewed_module_matches_is_line_ending_independent_but_content_bound(self):
        import hashlib
        lf = b"theorem a : 1 = 1 := rfl\nexample : True := trivial\n"
        crlf = lf.replace(b"\n", b"\r\n")
        mixed = b"theorem a : 1 = 1 := rfl\r\nexample : True := trivial\n"
        for recorded_source in (lf, crlf, mixed):
            recorded = hashlib.sha256(recorded_source).hexdigest()
            for on_disk in (lf, crlf):
                with self.subTest(recorded=recorded_source[:12], on_disk=on_disk[:12]):
                    expected = recorded_source is not mixed
                    self.assertEqual(expected, reviewed_module_matches(on_disk, recorded, "M.lean", "runs/r.json", []))
        changed = lf.replace(b"1 = 1", b"1 = 2")
        self.assertFalse(reviewed_module_matches(changed, hashlib.sha256(lf).hexdigest(), "M.lean", "runs/r.json", []))
        recorded_mixed = hashlib.sha256(mixed).hexdigest()
        canonical = hashlib.sha256(lf).hexdigest()
        record = {"kind": "review-receipt-hash-normalization", "receipts": [{"receipt": "runs/r.json", "entries": [
            {"path": "M.lean", "recorded_sha256": recorded_mixed, "canonical_lf_sha256": canonical, "bound": True}]}]}
        self.assertTrue(reviewed_module_matches(crlf, recorded_mixed, "M.lean", "runs/r.json", [record]))
        self.assertFalse(reviewed_module_matches(changed, recorded_mixed, "M.lean", "runs/r.json", [record]))
        self.assertFalse(reviewed_module_matches(crlf, recorded_mixed, "M.lean", "runs/other.json", [record]))
        unbound = copy.deepcopy(record)
        unbound["receipts"][0]["entries"][0]["bound"] = False
        self.assertFalse(reviewed_module_matches(crlf, recorded_mixed, "M.lean", "runs/r.json", [unbound]))

    def test_reviewed_mapping_rejects_unbound_receipts_and_topic_promotion(self):
        for mutation, message in [("hash", "receipt hash drift"),
                                  ("path", "receipt path"),
                                  ("reference", "lacks bound review receipt"),
                                  ("coverage", "does not cover declaration"),
                                  ("complete", "incomplete topic boundary")]:
            with self.subTest(mutation=mutation):
                wiki = copy.deepcopy(self.wiki)
                mapping = next(t for t in wiki["topics"] if t["id"] == "heavy-tailed")["formalization"]
                if mutation == "hash":
                    mapping["review_receipts"][0]["sha256"] = "0" * 64
                elif mutation == "path":
                    mapping["review_receipts"][0]["path"] = "runs/../../README.md"
                elif mutation == "reference":
                    mapping["declarations"][0]["review_receipt"] = "runs/missing.json"
                elif mutation == "coverage":
                    mapping["declarations"][-1]["review_receipt"] = mapping["review_receipts"][0]["path"]
                else:
                    mapping["topic_complete"] = True
                with self.assertRaisesRegex(ValueError, message):
                    self.registry(wiki=wiki)


if __name__ == "__main__":
    unittest.main()

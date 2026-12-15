import unittest
from copy import deepcopy

from website.scripts import colt_frontier as atlas


class TestAtlas(unittest.TestCase):
    def setUp(self):
        self.data = atlas.load()

    def test_packets(self):
        for p in self.data["problems"]:
            task = atlas.packet(self.data, p["id"])
            self.assertEqual(set(p["watch"]), {u["id"] for u in task["intake"]})
            self.assertIn("Discovery only", task["status"])
        with self.assertRaises(ValueError):
            atlas.packet(self.data, "unknown")

    def test_reject_promotion_and_drift(self):
        for group, key, value in [
            ("upstreams", "pin", "main"), ("problems", "watch", ["unseen"]),
            ("problems", "gap", ""), ("problems", "follow", "2610.34045"),
            ("problems", "effect", "Solved"), ("problems", "id", "colombo-code"),
        ]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                data = deepcopy(self.data)
                data[group][0][key] = value
                atlas.validate(data)
        with self.assertRaises(ValueError):
            next(x for x in self.data["upstreams"] if x["id"] == "colombo-lean")["mode"] = "candidate"
            atlas.validate(self.data)

    def test_unchanged(self):
        pins = {u["repo"]: u["pin"] for u in self.data["upstreams"]}
        report = atlas.watch(self.data, lambda path: {"sha": pins[path.split("/commits")[0]]})
        self.assertTrue(all(r["status"] == "unchanged" for r in report["observations"]))

    def test_hidden_changes_and_deletion(self):
        original = deepcopy(self.data)

        def get(path):
            if "/commits/" in path:
                return {"sha": "a" * 40}
            if "/compare/" in path:
                return {"status": "diverged", "files": [{"filename": "other"}] * 300}
            u = next(u for u in self.data["upstreams"] if path.startswith(u["repo"] + "/"))
            baseline = u["pin"] in path
            if "?" not in path:
                return {"truncated": False, "tree": [
                    {"type": "tree", "path": part, "sha": u["pin"] if baseline else "a" * 40}
                    for part in u["path"].split("/")]}
            return {"truncated": False, "tree": [
                {"type": "blob", "path": "A", "sha": "old" if baseline else "new"},
                {"type": "blob", "path": "Old" if baseline else "New", "sha": "x"},
                {"type": "tree", "path": "Other", "sha": path},
            ]}
        for r in atlas.watch(self.data, get)["observations"]:
            self.assertEqual(r["status"], "review")
            self.assertEqual(r["watched_path"]["count"], 3)
        self.assertEqual(self.data, original)

    def test_api_failure_and_truncation(self):
        def fail(path):
            raise TimeoutError()
        def truncated(path):
            if "/commits/" in path:
                return {"sha": "b" * 40}
            return {"truncated": True}
        for get in (fail, truncated):
            self.assertTrue(all(r["status"] == "unavailable" for r in atlas.watch(self.data, get)["observations"]))


if __name__ == "__main__":
    unittest.main()

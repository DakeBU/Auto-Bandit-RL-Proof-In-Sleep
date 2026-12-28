import copy
import json
import tempfile
import unittest
from pathlib import Path

from tools import bench_retrieval as br
from tools import proof_paths
from website.scripts.proof_paths import READER_MODULES, ROUTES, STEPS


class RetrievalTest(unittest.TestCase):
    def test_source_line_links_are_separate_and_pinned(self):
        from website.scripts import check_site, proof_finder
        decls = {d['full_name']: d for m in READER_MODULES
                 for d in br.scan_module(br.ROOT / 'BanditRLProof' / (m.replace('.', '/') + '.lean'))['declarations']}
        commit = 'a' * 40
        def link(path, line):
            return f'{check_site.GITHUB_REPO}/blob/{commit}/{path}#L{line}'
        collector = check_site.LinkCollector()
        for key in STEPS:
            collector.feed(proof_finder.uses_in_source(key, decls, link))
        calls = collector.proof_calls
        self.assertEqual(collector.source_links, [])
        self.assertEqual(len(calls), 20)
        self.assertEqual(check_site.check_proof_calls(calls, commit), [])
        self.assertTrue(check_site.check_proof_calls(calls[:-1], commit))
        self.assertTrue(check_site.check_proof_calls(calls, 'b' * 40))
        key, url = calls[0]
        wrong_line = url.split('#')[0] + '#L1'
        self.assertTrue(check_site.check_proof_calls([(key, wrong_line)] + calls[1:], commit))

    def test_catalog_and_graph(self):
        catalog, prompts, answers, families = br.load()
        graph = json.loads(br.GRAPH.read_bytes())
        self.assertEqual(br.current_catalog(), catalog)
        self.assertEqual(set(graph), set(catalog))
        self.assertEqual(len(catalog), 37)
        self.assertEqual(len(prompts), 6)
        self.assertEqual(len(set(families.values())), 3)
        for goal, parents in graph.items():
            self.assertEqual(sorted(set(parents)), parents)
            self.assertTrue(set(parents) <= set(catalog) - {goal})
        visited = set()

        def walk(key, route):
            self.assertNotIn(key, visited)
            visited.add(key)
            step = STEPS[key]
            self.assertEqual(step.route, route)
            for parent in step.uses:
                if step.full_name in graph:
                    self.assertIn(STEPS[parent].full_name, graph[step.full_name])
                walk(parent, route)
        for route, (_, _, _, root) in ROUTES.items():
            walk(root, route)
        self.assertEqual(visited, set(STEPS))
        for a in answers.values():
            self.assertIn(a['premise'], graph[a['goal']])

    def test_lean_receipt_rejects_missing_edges_and_axioms(self):
        graph = json.loads(br.GRAPH.read_bytes())

        for step in STEPS.values():
            graph.setdefault(step.full_name, [STEPS[key].full_name for key in step.uses])

        def receipt():
            return '\n'.join(f"'{name}' depends on axioms: [propext]\nPROOF_PATH {i} {json.dumps(graph[name])}"
                             for i, name in enumerate(proof_paths.PROBE_NAMES))
        self.assertEqual(len(proof_paths.check(receipt())), 50)
        with self.assertRaisesRegex(ValueError, 'Unexpected axioms'):
            proof_paths.check(receipt().replace('propext', 'sorryAx'))
        graph[STEPS['expectation'].full_name] = []
        with self.assertRaisesRegex(ValueError, 'no direct'):
            proof_paths.check(receipt())

    def test_prepare_and_controls_per_task_and_access(self):
        for mode in br.ACCESS:
            data = br.load(mode)
            catalog, prompts, answers, families = data
            with tempfile.TemporaryDirectory() as tmp:
                output = Path(tmp) / 'inputs'
                br.prepare(output, catalog, prompts)
                with self.assertRaises(FileExistsError):
                    br.prepare(output, catalog, prompts)
                self.assertEqual((output / 'edges.json').exists(), mode == br.ACCESS[1])
                for p in prompts.values():
                    self.assertEqual(set(p), {'id', 'contract_sha256', 'title', 'goal', 'premise', 'access', 'budgets'})
                    self.assertNotIn('BanditRLProof.', str(p))
                self.assertEqual(br.score((output / 'responses.jsonl').read_bytes(), *data)['overall']['pair_top1'], 0)
            refs = [dict(br.template(p), **{r: [answers[p['id']][r]] for r in br.ROLES}) for p in prompts.values()]
            self.assertEqual(br.score(br.lines(refs), *data)['overall']['pair_top1'], 1)
            for n, row in enumerate(refs):
                tid = row['id']
                with self.subTest(task=tid, mode=mode):
                    for bad in ([], [answers[tid]['near_miss']]):
                        rows = copy.deepcopy(refs)
                        rows[n]['premise'] = bad
                        result = br.score(br.lines(rows), *data)
                        self.assertEqual(result['ranks'][tid]['premise'], 0)
                        self.assertEqual(result['overall']['pair_top1_count'], len(refs) - 1)
                    for field, value in [('goal', ['sorry']), ('goal', row['goal']*2),
                                         ('premise', list(catalog)[:4]), ('contract_sha256', 'stale'),
                                         ('access', 'closed-book')]:
                        rows = copy.deepcopy(refs)
                        rows[n][field] = value
                        with self.assertRaises(ValueError):
                            br.score(br.lines(rows), *data)
            for raw in (br.lines(refs[:-1]), br.lines(refs+refs[:1]), b'{"id":"A","id":"B"}'):
                with self.assertRaises(ValueError):
                    br.score(raw, *data)

    def test_reproduce_reader_table(self):
        for access, expected in zip(br.ACCESS, [(1, 2, 0), (5, 3, 3)]):
            data = br.load(access)
            graph = json.loads(br.GRAPH.read_bytes()) if access == br.ACCESS[1] else None
            raw = br.lines(br.baseline(*data[:2], graph))
            result = br.score(raw, *data)
            self.assertEqual(tuple(result['overall'][r]['top1']*6 for r in br.ROLES) +
                             (result['overall']['pair_top1_count'],), expected)

"""Offline regressions. Only the Linux job exercises actual process isolation."""
import hashlib
import json
import unittest

from tools import bench_isolated as isolated, bench_review as review
from tools.bench_receipt import validate_receipt

REPLAY = review.BASE/'agent/first-replay.json'


def candidate():
    return dict(id='fixture', family='hypothetical', aliases=['family one'], anchors=[],
                split='private-candidate', question='What is one half?', answer='Half',
                near_miss='Whole', why_wrong='Two halves', expected=[1, 2], foil=[1, 1])


class TestControls(unittest.TestCase):
    def test_pinned_probe(self):
        task, statement = isolated.package()
        raw = REPLAY.read_bytes()
        r = json.loads(raw)
        validate_receipt(r)
        self.assertEqual(hashlib.sha256(raw).hexdigest(),
                         'ff0b4a6ad5218155f57e8fb06f4a39b4a31c914a36698370dc2aad9a77821219')
        self.assertEqual(task['contract_sha256'], r['contract'])
        self.assertEqual(isolated.IMAGE, r['image'])
        self.assertEqual(isolated.sha(statement.encode()), r['statement_sha256'])
        for step in r['trajectory'][1:]:
            code = isolated.proof_source(statement, step['request']['proof'])
            self.assertEqual(isolated.sha(code.encode()), step['result']['source_sha256'])

    def test_corrupt_receipt(self):
        for key, bad in [('cpu', False), ('separate_roles', False), ('network', False)]:
            r = json.loads(REPLAY.read_bytes())
            r['trajectory'][1]['result']['boundary'][key] = bad
            with self.assertRaises(ValueError):
                validate_receipt(r)
        r = json.loads(REPLAY.read_bytes())
        r['trajectory'][-1]['result']['axioms'].append('sorryAx')
        with self.assertRaises(ValueError):
            validate_receipt(r)

    def test_actions(self):
        for proof in ('exact sorry', 'exact ⟨⟩\n#eval 1', 'import Lean', 'exact a\naxiom bad : False',
                      'exact a\n  run_tac foo', 'exact a' * 1000):
            with self.assertRaises(ValueError):
                isolated.proof_source(' : True', proof)
        with self.assertRaises(ValueError):
            isolated.action(dict(tool='lean', proof='exact foo', statement='True'))
        log = """'Selected' depends on axioms: [sorryAx]
BRB_VALUE []"""
        self.assertFalse(isolated.verdict(0, log)['accepted'])
        self.assertFalse(isolated.verdict(0, (log*2).replace('sorryAx', 'propext'))['accepted'])

    def test_family_alias_and_overlap(self):
        a = candidate()
        b = dict(a, id='other', family='different', aliases=['FAMILY-ONE'])
        self.assertIn('family-or-alias', review.conflicts(a, b))
        self.assertIn('family-or-alias', review.conflicts(
            dict(a, aliases=['estimator-semantics']), dict(b, family='confidence-schedules')))
        self.assertIn('shared-anchor', review.conflicts(dict(a, anchors=['D']), dict(b, anchors=['D'])))
        long = 'once twice three four five six seven eight nine ten'
        self.assertIn('near-answer', review.conflicts(dict(a, answer=long), dict(b, answer=long+' more')))
        self.assertEqual(review.check_private([a], [b])['decision'], 'quarantine')

    def test_review_gate(self):
        a = candidate()
        self.assertEqual(review.check_private([a], [])['decision'], 'human-review-required')
        self.assertEqual(set(review.prompts([a])[0]), {'question', 'id'})
        with self.assertRaises(ValueError):
            review.check_private([dict(a, foil=[2, 4])], [])
        self.assertEqual(review.grade([a], {'item-0001': [3, 6]}), 1)
        self.assertEqual(review.grade([a], {'item-0001': a['foil']}), 0)
        for answers in ({}, {'item-0001': [1, 0]}, {'item-0001': [True, 2]}):
            with self.assertRaises(ValueError):
                review.grade([a], answers)

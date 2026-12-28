"""Public scripted protocol check. This is neither a model nor a benchmark score."""
import json
import sys

prompt = json.load(sys.stdin)
history = prompt['history']
if not history:
    print(json.dumps(dict(tool='search', query='meanGap_le_two_radius')))
else:
    matches = history[0]['result']['matches']
    # Contrast the per-round lemma with the one accepting a simultaneous event.
    candidates = [m for m in matches if 'confidenceBadEvent' in m['statement'] or
                  'finiteHorizonConfidenceBadEvent' in m['statement']]
    if len(history) == 1:
        rule = next(m for m in candidates if 'finiteHorizon' not in m['statement'])
    else:
        feedback = history[-1]['result']
        if feedback['accepted'] or 'error' not in feedback['diagnostic']:
            raise RuntimeError('Expected Lean feedback for the wrong event shape')
        rule = next(m for m in candidates if 'finiteHorizon' in m['statement'])
    name = rule['name'].split('.')[-1]
    proof = f'''have point : ∀ t ∈ Finset.range T, meanGap μ b (a t) ≤ 2 * r t (a t) := by
  intro t ht
  exact {name} μ m r T ω t b (a t) (Finset.mem_range.mp ht) good (greedy t (Finset.mem_range.mp ht))
have total := Finset.sum_le_sum point
rw [← Finset.mul_sum] at total
exact total.trans (mul_le_mul_of_nonneg_left budget (by norm_num))'''
    print(json.dumps(dict(tool='lean' if len(history) == 1 else 'submit', proof=proof)))

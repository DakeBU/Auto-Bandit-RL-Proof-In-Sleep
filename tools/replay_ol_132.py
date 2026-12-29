"""Decimal illustration of Orabona v10 Eq. (13.2). The proof is OnlineKTCounterexample.lean.

Run python tools/replay_ol_132.py for totals or add --trace for a CSV of all rounds.
"""

import argparse
import csv
from decimal import Decimal, localcontext
import json
import sys


def replay(trace=None):
    """Use the multiplicative wealth update independently of Lean's additive recurrence."""
    with localcontext() as ctx:
        ctx.prec = 80
        one = Decimal(1)
        wealth = one
        v = coins = gradients = cost = Decimal(0)
        if trace:
            trace.writerow(["round", "direction", "scale", "play", "gradient", "slope",
                            "wealth_after", "regret_so_far"])
        for t in range(1, 513):
            z = wealth * coins / t
            x = z * v
            if t > 354:
                g = -one
            elif t <= 2 or t % 2 == 0:
                g = one
            else:
                g = -(Decimal(t) / (t + 1)).sqrt()
            s = g * v
            assert abs(s) <= one and abs(g) <= one
            cost += g * x
            gradients += g
            wealth *= one - s * coins / t
            coins -= s
            if trace:
                trace.writerow([t, v, z, x, g, s, wealth, cost - 100 * gradients])
            v = max(-one, min(one, v - g / Decimal(2 * t).sqrt()))

        scalar = cost + 100 * coins
        direction = -coins - gradients
        regret = cost - 100 * gradients
        upper = 3200 * ((51200 * one.exp() + 1).ln().sqrt() + 1) + 1
        assert abs(regret - (scalar + 100 * direction)) < Decimal("1e-65")
        assert abs(cost - (1 - wealth)) < Decimal("1e-65")
        assert upper < 14401 < 15005 < regret
        return {"loss": cost, "comparator_loss": 100 * gradients, "regret": regret,
                "printed": upper, "excess": regret - upper, "scalar": scalar,
                "direction": direction, "scalar_allowance": upper - 3200,
                "direction_allowance": 32}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace", action="store_true", help="emit per-round CSV instead of totals")
    args = parser.parse_args()
    result = replay(csv.writer(sys.stdout, lineterminator="\n") if args.trace else None)
    if not args.trace:
        print(json.dumps({k: str(v) for k, v in result.items()}, indent=2))

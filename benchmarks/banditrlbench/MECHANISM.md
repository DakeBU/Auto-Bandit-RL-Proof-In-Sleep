# Optimism with imperfect maximization

Internal transfer experiment on library revision `daa006dc9d485aa17bdc9e725b39848df76e1e3d`. Freeze the score comparison before attempting the proof. The goal is to recover the same error term under scalar UCB and finite-dimensional OFUL.

Let `v` be the true value and `s` an upper score. For a comparator `b` and choice `a`, assume

\[
 v(b)\le s(b),\quad s(b)\le s(a)+\tau,\quad s(a)\le v(a)+w(a).
\]

Chaining the inequalities and subtracting the chosen value gives

\[
 v(b)-v(a)\le w(a)+\tau.
\]

A nonnegative optimization tolerance costs one copy of that tolerance. Even with zero width this coefficient is necessary. Take two actions with values and exact scores 1 and 0, select the latter, and set the tolerance to 1. The loss is 1.

* In scalar UCB use the upper comparison at the comparator and the lower band at the choice, giving width twice the selected radius.
* In the linear model use a positive definite design and the parameter error in its matrix norm. Duality gives both comparisons with width twice the confidence scale times the selected inverse-design norm.

The project supplies these local inequalities in `Algorithms/UCB.lean` and `OFULFiniteActionOptimism.lean`. The transport is deterministic. Confidence probabilities, cumulative rates and model estimation require their own proofs. The two implementations need no categorical equivalence. No claim of literature novelty is made.

## Search and falsification

[OptimismTransfer.lean](OptimismTransfer.lean) defines `BenchTransfer.comparison`, `scalar`, `linear` and `toleranceNecessary`. In the linear case the author supplies the candidate comparisons. Lean's bounded `solve_by_elim` fails with the choice comparison withheld and succeeds when it is restored. This discovers a proof within a supplied set of facts. Failure of this search alone has no logical force. The separate counterexample proves that every uniform coefficient below one fails, including with nonnegative tolerance.

## A separate PAC consequence

[BatchPAC.lean](BatchPAC.lean) proves `BanditRLProof.FiniteHorizonRL.MarkovPolicy.batchPolicyPAC` by combining `iidEpisodeBatch_allCoordinate_optimism_and_expectedRegret` with `occupancySumRemaining_const`. Use a finite MDP of horizon H, bounded deterministic rewards, finite measurable states and actions with measurable singletons, an initial probability law and a fixed data policy. The law of the positive number of independent episodes is the library's IID batch measure. Take a failure budget in (0,1] and a nonnegative transition budget b.

Every expected visit count must exceed the simultaneous count radius. At every stage, state and action, the sum over successor states of the transition radius times the remaining-value envelope must be at most b. The library bounds the exceptional set by the failure budget. Almost surely outside this set, the returned optimistic policy has expected loss under the initial law bounded by its occupancy sum of twice the selected radius. The plan assigns the constant radius b. Each stage contributes 2b, so 2Hb at most the desired tolerance suffices. This implication does not discharge the coverage conditions, solve for an episode count or bound online mistakes.

## Replay

After building the library, run `python3 tools/check_bench_examples.py`. The check compiles both files, inspects all five axiom lists and tests the indicated direct proof constants. The examples live outside the production module tree. The [guided routes](https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep/proof-finder/) select existing library proof edges. [Mechanism links](https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep/functor-hypergraph/#family-optimism-confidence-regret) are conceptual comparisons.

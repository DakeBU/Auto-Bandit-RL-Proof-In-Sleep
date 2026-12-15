# COLT problem atlas

Start with a published question. Check what a later paper actually changes, then try to break the proposed algorithm under exactly the same feedback model. A failed comparison can be valuable evidence for the next attempt.

| Original question | Later claim to audit | First task |
| --- | --- | --- |
| [Genalti & Metelli, 2025](https://proceedings.mlr.press/v291/genalti25a.html) | [Adaptation trade-off](https://arxiv.org/abs/2607.29460v1) | Check that the exploration clock cannot see the hidden scale. |
| [Vakili, 2024](https://proceedings.mlr.press/v247/vakili24a.html) | [Sobolev subclass](https://arxiv.org/abs/2610.34045v2) | Locate the crossover between action and state exponents. |
| [Azize & Basu, 2024](https://proceedings.mlr.press/v247/azize24a.html) | [Private confidence oracles](https://arxiv.org/abs/2611.40126v1) | Define which outputs remain visible after a user is removed. |
| [Qin, 2022](https://proceedings.mlr.press/v178/open-problem-qin22a.html) | [Static-oracle impossibility](https://arxiv.org/abs/2607.11635v1) | Start with two independent fixed-count Gaussian means. |

These are selected **historical questions**. No claim of comprehensive coverage, global open status or local resolution is made. The [2026 proceedings](https://proceedings.mlr.press/v336/#Open%20Problems) also contain adjacent work. Screen the actual information model before admitting another case.

## Run a bounded investigation

Run from the repository root with Python 3.11 or newer. Only the last command needs network access.

```sh
python website/scripts/colt_frontier.py list
python website/scripts/colt_frontier.py packet kernel-rl > kernel-rl.json
python -m unittest website.scripts.test_colt_frontier
python website/scripts/colt_frontier.py watch > upstream-report.json
```

1. Pick one [registry](../../website/content/colt_frontier.json) ID. Check the original problem, later versions, corrections and intervening results. Record page, theorem, instance class, unknowns, transcript, adaptivity, cost, metric, probability and regime. Distinguish inequalities for error from inequalities for its decay exponent.
2. Write down an algorithm and a hard family. Explain what the algorithm can infer before each choice and what the family conceals. If they use different models, preserve the mismatch and split the tasks. A packet is a starting point for a researcher or agent. It carries no proof authority.
3. Search existing declarations. Before formalizing a source result, follow the [Statement Seal and publication protocol](../../docs/theorem-publication-protocol.md). Supply the proof ingredients, run the library gate, inspect axioms and obtain the independent blind reconstruction and source review. Record negative results and salvage with the [memory protocol](../../docs/evidence-routed-memory-protocol.md).
4. Return a bounded PR with a [contribution manifest](../contribution-contracts/). Update literature, Lean dependencies, teaching exposition and QA admission independently. Accepted dependencies enter the Lean Graph. Related work remains a navigation link. Refresh the next task from the surviving gap.

## Upstream review

The [read-only workflow](../../.github/workflows/colt-watch.yml) requests a daily check at 01:23 UTC on the default branch. Manual runs use the same code. On PRs the workflow runs offline tests only. Fetch the JSON artifact from the run summary. For local runs, an optional read-only GitHub token in the environment variable `GITHUB_TOKEN` increases the API allowance.

- Compare each head to the **reviewed pin**, never to a silently replaced baseline. A persistent delta recurs until review. An unchanged head means only that the revision matches. A failed probe is unavailable and fails the job. It cannot erase a prior finding.
- Inspect `watched_path` for the exact count and a bounded sample of changed file blobs under the selected subtree. This compares both snapshots directly, including deletions. The separate repository comparison is a limited sample, particularly for divergent branches. Never infer absence of a change outside the watched subtree.
- For a candidate, record the old and new commits, exact declaration, license and notices at the proposed pin, toolchain, statement delta, downstream consumer and rejected alternatives. Keep the old pin until a separate reviewed PR. No upstream code is executed, copied, merged or used for QA by this watcher.
- [OpenAI Math intake](../../docs/openai-math-assimilation-protocol.md) and the Lake lock remain authoritative. [Colombo Lean](https://github.com/Colombo-frontier/Colombo_Lean/tree/00bdc02a4c602e4069f6de67484baa0848effad5) is reference-only. A similar theorem requires permission where applicable and a locally compiled adapter or independent proof before dependency admission.

See the [first comparison report](2026-12-15.json). The report records file differences only. It does not establish new or compatible mathematical facts.

## Design credit

The separation of setting profiles, algorithm versus hard-family investigations, review and reusable evidence draws on Zhang et al., [Colombo, v2](https://arxiv.org/abs/2611.23080v2), the [project presentation](https://colombo-frontier.github.io/) and [released system](https://github.com/Colombo-frontier/Colombo_Code/tree/34cb2f84bdc760f00467d41b8fd6f761c1cdadf7). This implementation uses the existing BanditRLwiki and ABRL gates. It does not run an autonomous solver or import external proofs.

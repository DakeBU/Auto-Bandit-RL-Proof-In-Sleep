# Finding a proof in BanditRLlib

**Public development diagnostic, draft v1.** [Try six questions](https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep/banditrlbench/retrieval/) · [Explore a proof](https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep/proof-finder/)

## What does the picture buy a reader?

Suppose you need expected regret in terms of expected arm counts. Search for **expected regret**, then choose **Exchange sum and integral**. The highlighted branch identifies the missing equality. Its sibling supplies the pathwise decomposition. A theorem proving only integrability cannot exchange the sum and integral.

1. Check that your counts are integrable and your gaps are fixed. Adaptive action choices are allowed.
2. Open **Where is this lemma used?** to see the call in the consuming proof and jump to that exact source line.
3. Open **Read the Lean proof** to inspect the selected theorem. Use **Lean Graph** to move to its surrounding library, or **Declaration** for the module card.

An arrow means that the premise occurs directly in the elaborated proof value. The diagram includes only selected references. A reference need not be logically necessary or unique. The mathematical explanations are editorial. The module graph also contains imports and containment, which cannot establish theorem usage.

## Try the distinction in your browser

Open [question 003](https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep/banditrlbench/retrieval/#BRB-FIND-003). Search the headers, choose the theorem bounding all failures and then select **Filter premises by direct references**. Two lemmas remain. One combines bad events and the other adds a numerical series. Question 004 asks for the other role in the same proof. **Check pair** gives separate feedback on the conclusion and the step. The solution links lead to the relevant proof nodes and call sites.

The web exercise is open-book practice. It keeps choices in page memory, includes public solutions and lets readers switch filters. Use clean, separate input directories for the two scored conditions below.

## Frozen question and access contract

The six `BRB-FIND-*` packages are public reasoning **drafts** in the [task intake](TASK_PROTOCOL.md). Their automatic diagnostic scores two retrieval decisions only. For each question, rank the exact catalog names for the concluding theorem (`goal`) and the specific role in its proof (`premise`). Give zero to three distinct names per role in descending order. An empty list means abstention. A different valid proof or an explanation needs separate expert assessment.

The [source snapshot](https://github.com/DakeBU/Auto-Bandit-RL-Proof-In-Sleep/tree/a0cc32b7c6f7fd0bd68c286ba74e0efe7f38aa40) contributes all 37 public theorem headers from six modules listed in [proof_paths.py](../../website/scripts/proof_paths.py). These compact excerpts can omit section variables. Read the original module before reuse. Both profiles receive the same [catalog](retrieval/catalog.json). The default is `text-retrieval`. The separately sealed environment profile `graph-retrieval` adds the entire [induced graph](retrieval/edges.json), mapping each declaration to all its direct proof-value references **within that catalog**. All 29 references are extracted uniformly, independently of the 11 arrows selected for teaching. Mathlib, definitions and other modules are outside this graph.

The seed QA, solution pages, diagrams, reference files and verifier stay outside both input bundles. Solutions are public. A clean export does not prevent prior exposure. Keep questions 001–002 together with BRB-001/002, 003–004 with BRB-003/004, and 005–006 with related finite-horizon Bellman material during any split audit. Questions 003–004 deliberately share a conclusion. Do not pool profiles, treat the six questions as independent examples, or use them for a held-out score.

## Reproduce from the repository root

Use Python 3.11+ and a clean checkout. Record `git rev-parse HEAD`. For the Lean check, build the library first with the pinned toolchain and dependencies. The pure Python commands require no model or network.

```sh
python tools/bench_task_contract.py validate-all
python -m unittest tools.test_bench_retrieval
python tools/bench_retrieval.py prepare _out/text-input
python tools/bench_retrieval.py prepare _out/graph-input --access graph-retrieval
python tools/bench_retrieval.py baseline _out/text.jsonl
python tools/bench_retrieval.py baseline _out/graph.jsonl --access graph-retrieval
python tools/bench_retrieval.py score _out/text.jsonl --system lexical
python tools/bench_retrieval.py score _out/graph.jsonl --access graph-retrieval --system lexical-graph
lake build BanditRLProof.RealMeanRegretPullCount BanditRLProof.ConcentrationFintypeGeometricAllTime BanditRLProof.RL.FiniteHorizonOptimality
python tools/proof_paths.py --report _out/proof-paths.json
```

For your own trial give the participant only the chosen input directory and the ranking instruction above. Copy `responses.jsonl` to a fresh file and fill its two arrays per line. Preserve IDs, access labels and contract hashes. Run `score` with the same access and a unique system label. Missing tasks, repeated keys or IDs, stale hashes, mixed access, placeholders, fabricated names and duplicate choices within a role invalidate a submission. The local scorer executes no submitted code. It records input and scorer hashes, per-item ranks, family counts, task-weighted metrics and the equal-family mean of pair accuracy. The prepare and baseline commands require fresh paths.

The caps in each package are declared, not enforced by this diagnostic. Log the model, revision, harness, seed, tools, trajectory, time and token consumption separately. There is no untrusted-code isolation, automatic prose judgment, independent gold approval, model comparison or agentic Lean score here.

## Controlled example

Split camel case and punctuation, lowercase and remove common words. Score each request against the declaration name and compact header by cosine similarity of binary word vectors. Text access ranks the two roles independently. Graph access ranks the 29 admissible ordered pairs by the sum of those same scores, breaking ties by name, then takes the first three distinct entries per role. This changes both the information and the ranking constraint. It does not isolate the effect of a visual layout.

| Method | Goal first | Premise first | Both first | Goal in top 3 | Premise in top 3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Word overlap | 1/6 | 2/6 | 0/6 | 6/6 | 3/6 |
| Word overlap with graph constraint | 5/6 | 3/6 | 3/6 | 6/6 | 6/6 |

A hit at rank `r` earns reciprocal rank `1/r`, and absence from the first three earns zero. A pair succeeds only when both first choices match. Graph search misses the first-choice pair on 004 (budget sum), 005 (averaging over actions) and 006 (attaining policy). On 004 both the union argument and the geometric identity occur directly. The reader still has to decide which one closes the numerical budget. Each task has reference, abstention, near-miss and malformed-answer controls. The small catalog and the direct-reference design favor graph filtering.

## Priorities before expanding

1. **Reader evidence.** Counterbalance ordinary declaration search and the proof finder across disjoint, difficulty-matched questions. Start the clock on the question, stop on the correct declaration and call site, and record unsuccessful attempts at the time limit. Separately ask readers to explain a missing hypothesis and reject a near miss. Report denominators, timeouts and results by Lean familiarity. No human study has run yet.
2. **Review and transfer.** Have independent reviewers check mathematical scope, role ambiguity, omitted equivalent answers and split contamination. Freeze a successor before changing sealed content. Add unseen families and legitimate multi-hop questions, then compare against stronger retrieval baselines.
3. **Agentic evaluation.** Require a fixed target, an isolated executable verifier, restricted imports, reference and adversarial controls, axiom receipts, recorded searches and Lean calls. Name retrieval cannot certify proof construction.

[LeanDojo](https://arxiv.org/abs/2306.15626) motivates premise retrieval with close distractors. [Lean Graph Search](https://arxiv.org/abs/2610.22339) motivates a future multi-hop comparison. [Explorable Proofs](https://andrewhead.info/assets/pdf/explorable-proofs.pdf) motivates linking explanations to formal evidence at the level of individual steps. [Terminal-Bench](https://arxiv.org/abs/2601.11868) and [Harbor](https://docs.harborframework.com/tasks/overview) inform task packaging and control design. No external task data, platform compatibility or performance equivalence is claimed.

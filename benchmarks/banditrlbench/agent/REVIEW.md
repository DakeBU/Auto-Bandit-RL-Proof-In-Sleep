# Review record and private evaluation procedure

[Public exercise](../tasks/BRB-AGENT-OPT-001/instruction.md) · [Target](../tasks/BRB-AGENT-OPT-001/environment/workspace/statement.txt) · [Library source](https://github.com/DakeBU/Auto-Bandit-RL-Proof-In-Sleep/blob/daa006dc9d485aa17bdc9e725b39848df76e1e3d/BanditRLProof/Algorithms/UCB.lean) · [Run](first-replay.json)

## Independent reconstruction of the public draft

On 2026-12-28 the author (Codex, root) supplied neutral definitions and the formal target to a separate AI decoder (decoder). It saw no source identity, reference proof or task instruction. A distinct AI reviewer (source_review) compared the reconstruction with the instruction, fixed target and UCB definitions. The following is the author's summary of that exchange. These are role-separated AI checks, with no human gold approval.

| Slot | Blind reconstruction | Comparison with the exercise |
| --- | --- | --- |
| Objects | Finite arms, arbitrary outcome space, real means, time-dependent estimates and radii | Same types. “Empirical” is an interpretation without an estimator construction. |
| Quantifiers | Fix one outcome, one comparator, a choice trace and horizon. Every time strictly below the horizon. | Same range, including zero horizon. |
| Assumptions | Both bands cover all arms at all those times. Each selected score dominates the comparator's. Selected radii sum to at most B. | Same weak inequalities. No extra sign premises. The two bands imply nonnegative radii on the range. |
| Conclusion | Signed comparator gaps summed over that trace are at most twice B. | No positive part or maximum over comparators. |
| Constants | Each selected radius enters twice. | Sharp already in one round. |
| Probability | One outcome outside a bad event. | No probability law, independence or tail estimate. |
| Boundary | No optimal comparator, adaptedness or sampling algorithm needed. | Accept this pathwise inequality only. |

**Near miss.** In a single round use triples (mean, estimate, radius) of (1, 1, 0) for the comparator and (0, 1/2, 1/2) for the choice. Both scores are 1. The gap is 1 with B = 1/2. Replacing 2B by B fails even with valid confidence bands. The [compiler controls](../tasks/BRB-AGENT-OPT-001/tests/contract.json) additionally distinguish an actual bad proof from a statement edit. The scripted repair distinguishes the quantification over time.

## Private intake

Use an access-controlled offline directory outside the checkout, site, CI artifacts and model-visible storage. Keep the author key and all solutions separate from the solver. The public repository carries no private questions, answer keys or per-item hashes. The current pilot is a private natural-language candidate pool. It has no release status.

1. Freeze a JSON array of records with `id`, `split` equal to `private-candidate`, `family`, nonempty `aliases`, `anchors` (graph IDs where applicable), `question`, `answer`, `near_miss`, `why_wrong`, `expected` and `foil`. The last two encode the exact numerical component as integer numerator and positive denominator. The foil must differ as a rational. A correct number alone does not earn reasoning credit.
2. Include every relevant frozen public branch or pending contribution. Use full local commit IDs for `--also-commit`, repeated as needed. Record private digests locally. Run the commands below on the evaluator machine. Never expose the grading interface as a query oracle.
3. Give the solver only the question export. Collect workings separately. For the component check submit a JSON object mapping every exported ID to a rational pair. A missing, extra or repeated ID invalidates the submission.
4. Quarantine any flag. Also perform a manual semantic comparison of techniques, equivalent parameterizations, alternate solutions and source dependencies against all public material and training sets. Rotate the whole related family if contamination is plausible. Run the same assessment again after additions to the library. Public drafts can never become hidden merely by renaming them.

```sh
python3 tools/bench_review.py --private "$KEY" --also-commit "$PEER_SHA" --export "$PROMPTS"
python3 tools/bench_review.py --private "$KEY" --also-commit "$PEER_SHA" --responses "$SUBMISSION"
```

The screen compares identifiers, normalized families and aliases, graph anchors, identical questions or answers, and four-word shingles covering at least half the smaller set when both have at least five distinct shingles. It covers the local core and task catalog plus task packages from the additional commits. This cannot establish semantic independence or exclude pretraining exposure. It may miss equivalent proofs. The pilot manually quarantined a candidate that passed the automatic screen. Clear screens always return `human-review-required`.

## Human review form

Use a private copy per item. A subject expert should solve the prompt independently before seeing the authored reference or controls. A second reviewer compares that solution with the frozen source, checks the seven slots above and challenges the near miss. Keep the author separate. Record the exact missing or false step, and accept alternate valid solutions. For formal tasks require an unchanged statement, verified axiom closure and an independent source comparison.

| Required field | Evidence to record privately |
| --- | --- |
| Frozen inputs | Item revision, source locator and version, catalog digests, permitted tools |
| Reviewers | Distinct identities, roles and conflicts of interest |
| Blind solve | Dated derivation, uncertainty, possible ambiguities and alternatives |
| Source comparison | Each slot, the actual difference and its mathematical impact |
| Discrimination | Correct control, plausible wrong answer, first invalid step and adjudication |
| Leakage | Family aliases, overlap report, manual comparisons, all training exclusions |
| Disposition | Accept, revise or quarantine, with rationale, signatures and appeal history |

Pending, incomplete or disputed reviews stay out of any scored release. A maintainer must independently inspect the evidence and create a separately versioned manifest under the [task protocol](../TASK_PROTOCOL.md). Do not publish private records in that manifest.

# Agentic Lean • a public UCB exercise

[Walk through the repair](https://dakebu.github.io/Auto-Bandit-RL-Proof-In-Sleep/banditrlbench/agentic/) · [Fixed task](tasks/BRB-AGENT-OPT-001/instruction.md) · [Review](agent/REVIEW.md) · [Task protocol](TASK_PROTOCOL.md)

Can a solver distinguish a confidence bound for one time from a simultaneous bound and use the right premise in a cumulative proof? This development exercise tests the interaction protocol. The public [script](agent/probe.py) knows the proof structure and deliberately tries the wrong lemma first. Its success is an integration check. It gives no model score or training-independent evidence.

## Reproduce the probe

Use a clean, trusted checkout on a disposable Linux x86-64 runner with Docker, cgroup v2, Git, Python 3.11+, Elan and the repository's locked dependencies. Prepare the build and image with network access before starting the offline steps. Use a fresh output path each time.

```sh
lake build BanditRLProof.Algorithms.UCB
docker pull "$(python3 -c 'from tools.bench_isolated import IMAGE; print(IMAGE)')"
python3 tools/bench_isolated.py --controls --agent benchmarks/banditrlbench/agent/probe.py --output _out/isolated
python3 tools/bench_receipt.py _out/isolated/receipt.json
```

The receipt validator checks this specific scripted trajectory and its controls. The workflow uploads a run artifact. [First Linux execution](https://github.com/DakeBU/Auto-Bandit-RL-Proof-In-Sleep/actions/runs/52290695989) used the test merge `e74308b77c46ffafc2e55cd9527b74e4d27ec55c` of PR 316. The [archived receipt](agent/first-replay.json) has SHA-256 `ff0b4a6ad5218155f57e8fb06f4a39b4a31c914a36698370dc2aad9a77821219`. Future times and commit IDs will differ. Verify the archive with `python3 -m unittest tools.test_bench_isolation`. The [workflow](../../.github/workflows/bench-isolation.yml) repeats the experiment independently of that file.

## Write an action adapter

Supply a single Python file via `--agent`. The controller never imports it. Each fresh process reads one JSON object from stdin with `instruction`, `statement`, `imports` and `history`. Past entries contain the request and filtered result. State must be reconstructed from history. Write exactly one action to stdout.

| Action | Example | Feedback |
| --- | --- | --- |
| Search | `{"tool":"search","query":"meanGap_le_two_radius"}` | Up to eight public theorem signatures in the UCB module matching all name fragments |
| Check | `{"tool":"lean","proof":"exact budget"}` | Acceptance or diagnostic. This example deliberately has the wrong type. |
| Finish | `{"tool":"submit","proof":"exact budget"}` | A new compile decides the trial. Rejection ends it. |

The exercise accepts a small [tactic fragment](../../tools/bench_isolated.py) with at most 4,096 proof bytes. The search uses no answer body. The controller supplies the fixed imports and statement, audits the compiled proof's direct constants and rejects unexpected axioms, warnings or ambiguous receipts. The allowed logical dependencies are `propext`, `Classical.choice` and `Quot.sound`. A different valid proof may use a different lemma. The scripted replay check alone expects this specific direct constant.

## Isolation and measurements

* The trusted host owns the package, source index, verifier, controls, Docker socket and log. The action container receives only its script, worker and input. A different container for each Lean call receives the worker, read-only toolchain, compiled dependency paths and generated source. Neither receives a checkout, reference, credentials or host socket. Compiled **public** library facts are available to Lean.
* Each container uses UID 65534, an offline network namespace, no capabilities, a read-only root, seccomp, no new privileges and 64 MiB temporary storage. The worker checks its boundary before starting. Limits are two CPUs, 128 processes, 256 MiB for the agent and 4 GiB for the checker. The host removes timed-out containers.
* Eight calls and 600 seconds cover the trial after setup, including controls when requested. The worker allows 12 seconds for each action and 90 seconds for Lean. The outer controller also enforces timeouts. Receipts separate wall time, CPU microseconds, cgroup peak bytes, child RSS and invocation time. CLI startup, image pulls and the initial build are outside the trial.
* The probe checks a reference, wrong answer, near miss, empty proof, placeholder, import, statement change, axiom, spoofed output, verifier mutation and timeout. The receipt distinguishes policy rejection from actual compiler failure. A missing boundary check, crash or incomplete trace cannot qualify as a successful replay.
* The 8,192-token field is reserved. This script does no inference and reports `null` tokens. No token enforcement, adversarial containment certification, external model API, hidden evaluation, Harbor runner or general untrusted-code service is claimed. Use a disposable runner with no secrets. The host and the image are trusted. Never run a contributor's controller or build scripts as trusted code solely because they pass this test.

See the [worker](../../tools/bench_worker.py), [Docker runtime options](https://docs.docker.com/reference/cli/docker/container/run/), [resource constraints](https://docs.docker.com/engine/containers/resource_constraints/) and [Lean validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

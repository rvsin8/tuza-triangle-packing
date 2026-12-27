# Experiment and Reproduction Log

## Environment

* Platform: Linux.
* Python: `Python 3.12.3`.
* Repository dependencies: Python standard library only.
* Lean: neither `lean` nor `lake` is installed.
* No solver, network download, or package installation was needed for the local baseline.
* Resource measurement: shell `time` reported elapsed/user/system time. `/usr/bin/time` was unavailable, so peak memory was not measured.

## Existing experiment: Higman–Sims cone baseline

From the repository root, run:

```sh
python3 -B baseline/verify_hs_integer.py
```

Observed output:

```text
PASS  Witt S(3,6,22), SRG(100,22,0,6), 77000 independent triples, alpha=22, perfect matching=50, cone (nu,tau)=(50,78)
```

Observed timing in this environment:

```text
real 0m0.089s
user 0m0.078s
sys  0m0.004s
```

The run performs exact finite checks: all design triples, graph parameters/common-neighbor counts, 77,000 independent triples, an independent-set witness, a perfect matching, and the cone values/cover witness. The precise arguments and limits are in `PROOF_STATUS.md`.

The JSON file has 51,856 bytes and SHA-256:

```text
216da55d326a03ecaa4eda81483a389f070a591561298bb9488e93aff4c35537
```

There is no expected checksum in the repository to compare against. The digest is a newly recorded audit value, not an upstream authenticity check.

## Adversarial input-mutation experiment

**Question.** Does the checked-in verifier reject representative corruptions rather than merely print stored result fields?

**Falsification criterion.** Any of the four corrupted inputs passes `check`.

Run this from the repository root; it leaves no files:

```sh
python3 -B - <<'PY'
import copy
import importlib.util
import json
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "baseline_checker", "baseline/verify_hs_integer.py"
)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
source = json.loads(Path("baseline/higman_sims_baseline.json").read_text())
mutations = {
    "duplicate Witt block point":
        lambda d: d["witt_blocks"][0].__setitem__(0, d["witt_blocks"][0][1]),
    "delete H edge": lambda d: d["H"]["edge_list"].pop(),
    "delete matching edge": lambda d: d["H"]["perfect_matching"].pop(),
    "corrupt independent-set certificate":
        lambda d: d["H"]["independent_set"].__setitem__(0, 100),
}
for label, mutate in mutations.items():
    data = copy.deepcopy(source)
    mutate(data)
    try:
        checker.check(data)
    except (ValueError, KeyError, TypeError):
        print("REJECTED", label)
    else:
        raise SystemExit("ACCEPTED mutation: " + label)
PY
```

Observed result: all four cases printed `REJECTED`. This tests selected validation paths, not all possible corruptions and not the verifier's correctness in general. A temporary bytecode cache from the first run was removed; the command above uses `-B` to avoid regenerating it.

## Failures and blocked work

* An initial attempt to use `/usr/bin/time` failed because that executable is absent. The experiment was rerun successfully using Bash's `time` keyword.
* Requests to `https://export.arxiv.org/api/query` and both requested `https://arxiv.org/abs/...` pages failed with DNS resolution errors. The papers were not retrieved or checked.
* GitHub access to the linked `rvsin8/tuza-five` project succeeded; a pinned clone and full reproduction are now recorded in `FIVE_SIX_AUDIT.md`.
* No Lean build, broader graph enumeration, or solver-backed search was possible or justified from the available repository. No result is claimed for those experiments.

## Exact reproduction boundary

The only experiment in the checked-out repository is the baseline checker above. There are no expected-output files beyond its printed success line, no generated datasets, and no independent implementation against which to cross-check the result. The timing is specific to this host and includes normal Python startup.

## Follow-up: separate five-versus-six project

The complete source, exact theorem statement, certificate hashes, full replay output, independent 23-label computation, and trust boundary are in [`FIVE_SIX_AUDIT.md`](FIVE_SIX_AUDIT.md). In summary, the external `SHA256SUMS` manifest passed, `bash reproduce.sh` matched the expected `replay.log` byte-for-byte in 7.760 seconds, and the added `audit_five_six.py` independently verified the host assumptions, `(nu,tau)=(10,12)`, minimum six exceptions, and pairwise intersection of all 48 simple odd cycles (44 distinct vertex supports).

External revision: `rvsin8/tuza-five@1b4b7bac2e507a44a8b22fa6158cdfa6281ef8e9`. The external clone is in `/tmp/tuza-five-audit`, outside the Git worktree. No external artifact was copied over an existing repository file.

The independent checker now rejects duplicate entries in the red/blue host-edge arrays instead of silently normalizing them. Run `test_audit_five_six.py` against the same `host23.json` to check that duplicate red/blue entries, overlapping color classes, a deleted edge, and a deleted red witness are all rejected. These mutation tests pass; the source input also passes both checker commands.

An adversarial re-read found that the initial odd-cycle counter keyed cycles only by vertex support, collapsing distinct cycles with the same support: 44 supports concealed 48 simple cycles. The checker now stores canonical cycle sequences and separately counts supports. This correction changes the reported count only; the no-disjoint-cycles conclusion remains true.

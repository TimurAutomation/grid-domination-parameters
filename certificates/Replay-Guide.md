# Proof and replay guide

The article and mathematical supplement state the scope. The following notes provide the retained mathematical arguments. The numerical source and evidence directories contain the exact computations used for the finite steps, not newly asserted formal verification.

- [Demand-Evaluations-Proofs](../Demand-Evaluations-Proofs.md)
- [Demand-Two-Finite-Proof](../Demand-Two-Finite-Proof.md)
- [Distance-Six-Global-Proof](../Distance-Six-Global-Proof.md)
- [Evaluated-Demand-Proofs](../Evaluated-Demand-Proofs.md)
- [Torus-Seam-Proofs](../Torus-Seam-Proofs.md)
- [Torus-Width-10-Proof](../Torus-Width-10-Proof.md)
- [Torus-Width-9-Proof](../Torus-Width-9-Proof.md)
- [Torus-Width-Proofs](../Torus-Width-Proofs.md)
- [Wide-Rectangle-Proofs](../Wide-Rectangle-Proofs.md)

## Reproducing finite computations

Use Python 3 and the dependencies imported by the original programs (including NumPy where applicable); Rust-backed programs require rustc. Run prepare-replay.py STAGE OUTPUT_DIRECTORY to prepare an isolated copy of the corresponding family and its stage-specific input bank. The command prints the entry point; add --run only to execute it. Some computations are substantial. A successful process exit does not by itself establish the analytical reductions. The two finite exception LRAT certificates have separate replay instructions in rectangle-computation/finite-exception-certificates/README.md.

| Stage | Entry |
|---|---|
| upper | [programs/2026-12-07-rectangle-backextension-replay.py](rectangle-computation/programs/2026-12-07-rectangle-backextension-replay.py) |
| deficit11 | [programs/2026-12-08-rectangle-deficit-frontier.py](rectangle-computation/programs/2026-12-08-rectangle-deficit-frontier.py) |
| deficit12 | [programs/2026-12-08-rectangle-deficit-width12.py](rectangle-computation/programs/2026-12-08-rectangle-deficit-width12.py) |
| coupled13to17 | [programs/2026-12-08-rectangle-coupled-strict-native.py](rectangle-computation/programs/2026-12-08-rectangle-coupled-strict-native.py) |
| perimeter | [programs/2026-12-08-rectangle-wide-narrow-final.py](rectangle-computation/programs/2026-12-08-rectangle-wide-narrow-final.py) |
| paired | [programs/2026-12-08-rectangle-narrow-pair-proof.py](rectangle-computation/programs/2026-12-08-rectangle-narrow-pair-proof.py) |
| budget12 | [programs/2026-12-08-rectangle-b12-coupled-proof.py](rectangle-computation/programs/2026-12-08-rectangle-b12-coupled-proof.py) |
| width18 | [programs/2026-12-08-rectangle-width18-proof.py](rectangle-computation/programs/2026-12-08-rectangle-width18-proof.py) |
| square18 | [programs/2026-12-08-rectangle-square18-proof.py](rectangle-computation/programs/2026-12-08-rectangle-square18-proof.py) |
| budget14 | [programs/2026-12-08-rectangle-b14-proof.py](rectangle-computation/programs/2026-12-08-rectangle-b14-proof.py) |
| final-nine | [programs/2026-12-08-rectangle-demand-two-final-closure.py](rectangle-computation/programs/2026-12-08-rectangle-demand-two-final-closure.py) |
| all-length | [programs/2026-12-08-rectangle-demand-open-recurrence.py](rectangle-computation/programs/2026-12-08-rectangle-demand-open-recurrence.py) |
| all-demand | [programs/2026-12-09-rectangle-full-slack-replay.py](rectangle-computation/programs/2026-12-09-rectangle-full-slack-replay.py) |
| hard-pairs | [programs/2026-12-09-rectangle-hard-final-replay.py](rectangle-computation/programs/2026-12-09-rectangle-hard-final-replay.py) |
| phase-1 | [programs/2026-12-10-torus-closed-phase-cycle.py](torus-computation/programs/2026-12-10-torus-closed-phase-cycle.py) |
| phase-2 | [programs/2026-12-10-torus-joint-anchor-cycle.py](torus-computation/programs/2026-12-10-torus-joint-anchor-cycle.py) |
| phase-3 | [programs/2026-12-10-torus-triple-anchor-width14.py](torus-computation/programs/2026-12-10-torus-triple-anchor-width14.py) |
| phase-4 | [programs/2026-12-10-torus-four-anchor-width14.py](torus-computation/programs/2026-12-10-torus-four-anchor-width14.py) |
| phase-5 | [programs/2026-12-10-torus-five-anchor-width14.py](torus-computation/programs/2026-12-10-torus-five-anchor-width14.py) |
| phase-6 | [programs/2026-12-10-torus-six-anchor-width14.py](torus-computation/programs/2026-12-10-torus-six-anchor-width14.py) |
| second-affine | [programs/2026-12-10-torus-final-affine-bridge-check.py](torus-computation/programs/2026-12-10-torus-final-affine-bridge-check.py) |
| first-affine | [programs/2026-12-10-torus-small-first-affine.py](torus-computation/programs/2026-12-10-torus-small-first-affine.py) |
| cut52 | [programs/2026-12-10-torus-cut52-check.py](torus-computation/programs/2026-12-10-torus-cut52-check.py) |
| run-payment | [programs/2026-12-10-torus-all-defect-run-payment-check.py](torus-computation/programs/2026-12-10-torus-all-defect-run-payment-check.py) |
| q3-perimeter | [programs/2026-12-09-rectangle-q3-perimeter.py](rectangle-computation/programs/2026-12-09-rectangle-q3-perimeter.py) |
| q3-grammar | [programs/2026-12-09-rectangle-q3-global-grammar.py](rectangle-computation/programs/2026-12-09-rectangle-q3-global-grammar.py) |
| fixed-six-eight | [programs/2026-12-07-rectangle-demand-6x8-exact.py](rectangle-computation/programs/2026-12-07-rectangle-demand-6x8-exact.py) |
| fixed-threshold | [programs/2026-12-09-rectangle-inverse-threshold-law.py](rectangle-computation/programs/2026-12-09-rectangle-inverse-threshold-law.py) |
| q3-compatible | [q3-final-paired.py](integer-demand/q3-final-paired.py) |

Identical numerical input banks are stored once. The stage preparation script restores all required paths in its scratch copy and verifies their SHA-256 digests. For manual replay of the entire companion, run python certificates/restore-data.py NEW_DIRECTORY from the distribution root; the original distribution remains unchanged. The manifest certificates/data-aliases.json lists the exact shared data.

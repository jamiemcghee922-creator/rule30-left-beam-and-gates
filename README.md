# Left-Beam Shifts, White-Diagonal Gates, and the S16 Tail-Map Decomposition in Rule 30

**Author:** Jamie McGhee  
**Date:** 25 December 2026 (ACST, UTC+9:30)

This package accompanies the note [PAPER.md](PAPER.md) ([PDF](PAPER.pdf)).

**Scope.** These are partial structural results on the left side of single-seed Rule 30. They do **not** solve Wolfram Rule 30 Prize Problems 1, 2, or 3, and this package is **not** a Prize submission.

The note joins three pieces:

1. Left-beam shifts after a one-cell flip, and white-diagonal gates, with 42 Lean 4.35.0 headline theorems in `lean/Rule30LeftBeamGates.lean`.
2. The white-gate trigger, infinitely many white gates with an explicit gap bound, an independent reproduction of the known gates through `d = 87,866`, and an exhaustive map of the 4,294,836,225-state period-16 tail-map space `S_16`.
3. A self-contained Lean 4.35.0 proof of infinitely many eventually all-white left diagonals, with 27 headline theorems in `lean/Rule30InfiniteWhiteGates.lean`.

**Prior art.** Gates `53,207`, `58,286`, and `87,866`, and the period-32 channel at `87,867`, were already known (Wolfram, *A New Kind of Science*, 2002, p. 871; Rowland, *Complex Systems* 16, 2006, §5; Brunnbauer 2019; OEIS A363345 and A364239; mishmesh, 16 October 2026; and `Rule30PrizeKit` modules `Rule30SeedLeftSide` and `Rule30AperiodicBand`). Unbounded least left-diagonal periods were already proved by Nersissian (arXiv:2609.25077, 18 September 2026) and in `Rule30LeftUnbounded`. The paper states what is distinct only in a narrow sense, and makes no novelty claim.

**Caveat.** The shift-adding gate formula applies only to odd-parity white gates (`7`, `28`, `399`, and `87,866` on branch `A0`). At the even-parity gates `53,207` and `58,286`, complementing the next channel forks the left side onto a distinct Rowland strip (`B` or `A1`).

## Layout

```
.
├── README.md
├── LICENSE
├── PAPER.md
├── PAPER.pdf
├── verify_all.sh
├── SHA256SUMS.txt
├── figures/
├── lean/
│   ├── Rule30LeftBeamGates.lean
│   ├── Rule30InfiniteWhiteGates.lean
│   ├── check_lean_output_beam.json
│   └── check_lean_output_gates.json
├── vendor/Rule30PrizeKit/     official kit, build environment only
├── repro/                     beam-shift audit, scripts, and datasets
├── scripts/                   gate-formation and S_16 programs
└── data/                      gate-formation reference data
```

## Quick start

Requires Lean 4.35.0 (`elan`), Python 3.8 or later, `gcc`, and `bash`.

```bash
bash verify_all.sh
```

The script rebuilds both Lean modules inside the bundled kit, reruns Wolfram's `Check.lean` kernel replay, checks the beam-shift datasets, recompiles and reruns the gate-formation programs, and checks `SHA256SUMS.txt`. It uses relative paths only.

The exhaustive `S_16` map is the slowest computational step, on the order of a few seconds to under a minute. The Lean builds take longer on a cold cache.

## License

- Source code, scripts, and data: MIT License.
- The note (`PAPER.md`, `PAPER.pdf`) and figures: Creative Commons Attribution 4.0 International (CC BY 4.0).
- `vendor/Rule30PrizeKit/` is Wolfram's official Rule 30 Prize kit and remains under its own terms. It is included so the Lean modules can be rebuilt without a network fetch.

Copyright (c) 2026 Jamie McGhee.

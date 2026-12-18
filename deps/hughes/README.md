# Two-point Chowla and multiplicative functions at shifted primes (Lean 4)

[![Lean Build & Axiom Audit](https://github.com/scottdhughes/chowla-shifted-primes-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/scottdhughes/chowla-shifted-primes-lean/actions/workflows/ci.yml)

Lean 4 formalization of the main theorems, proposition, and corollaries of the paper
*Two-point Chowla and multiplicative functions at shifted primes* by Scott D. Hughes.

Every result listed in the paper's *Formal verification* paragraph—Theorems 1, 2, 3, 5, 7, 12,
and 36, Proposition 4, and Corollaries 6, 8, 9, 10, 11, 13, and 37—is stated in Lean 4 with
Mathlib and proved with no axioms beyond Lean's three standard ones (`propext`, `Classical.choice`,
`Quot.sound`). Each formal statement is the printed one, with the conventions of Section 1 written
out, or implies it.

The proofs assume no statement of Lü–Wang–Wu `[LWW]` or OpenAI `[PD]`. The only unproved
mathematical statements taken as hypotheses are the eight published literature inputs tabulated
below (and none for Proposition 4). Every other theorem quoted in the paper—including the
Bombieri–Vinogradov theorem, Selberg's sieve, and the fundamental lemma of sieve theory—is proved
in Lean or avoided (for instance, Shiu's theorem is not used).

## Summary of formalized results

`FOUR` denotes the four core analytic inputs (`ArcsZS.FordZeta`, `ArcsMS.FordHurwitz`,
`ArcsMS.KhaleZF`, `ArcsMS.SWIK`). Full details and exact file locations are in
[`docs/STATEMENTS.md`](docs/STATEMENTS.md).

| Paper result | Audit entry point(s) | Literature hypotheses |
|---|---|---|
| Theorem 1 (uniform Möbius correlation) | `AuditNoShiuFinal.mobBody` | `FOUR` |
| Theorem 2 (two-point Chowla) | `AuditNoShiuFinal.chowBody` | `FOUR` |
| Theorem 3 (Cramér model at shifted primes) | `AuditCramerFinal.cramerBody` | `FOUR` |
| Proposition 4 (sharpness: $x/L$ for $\mu$, $x(\log L)/L$ for Theorem 3, all $\nu \ne 0$) | `AuditSharp.body1`, `AuditOpenItems.prop_sharp_log`, `AuditOpenItems.prop_sharp_log_B0` | None |
| Theorem 5 (divisor-bounded $f$) | `AuditWMobFinal.divMobBody`, `AuditWCramFinal.divCramBody` | `FOUR`, `Trunc.Pollack11` |
| Corollary 6 (Titchmarsh divisor problem for $d_k(p+h)$) | `FinalTitch.titchBody` | `FOUR`, `Trunc.Pollack11` |
| Theorem 7 (general majorant $F \le d_C$) | `AuditWMobFinal.wMobBody`, `AuditWCramFinal.wCramBody` | `FOUR`, `Trunc.Pollack11` |
| Corollary 8 (primes $p$ with $p+\nu$ a sum of two squares) | `FinalSqEval.corSquares` | `FOUR`, `Trunc.Pollack11`, `SqEval.LandauShanks` |
| Corollary 9 (two-point $\lambda$, $\mu$, and sign patterns) | `AuditNoShiuFinal.twoLam`, `twoMu`, `twoSignLam`, `twoSignMu` | `FOUR` |
| Corollary 10 (parity of $p+\nu$ and rough shifted primes) | `AuditNoShiuFinal.parMuPi`, `parLamPi`, `lww`, `AuditPar2.body` | `FOUR` |
| Corollary 11 (additive functions and $\Omega(p+2)=k$) | `AuditParFinal.add`, `AuditOmFinal.finalPiBody` | `FOUR` (part 1); `FOUR`, `Trunc.Pollack11`, `OmegaSD.MV717`, `OmFinal.PNT` (part 2) |
| Theorem 12 (cofactor estimate, single $K_0$) | `AuditOpenItems.thm_cofactor_joint` | `FOUR` |
| Corollary 13 (least prime in APs and large $P^+(p+2)$) | `AuditModuli.moduliBody`, `AuditModuli2.body` | `FOUR` |
| Theorem 36 (low-start cofactor estimate, single $K_0$) | `AuditOpenItems.thm_low_joint` | `FOUR` |
| Corollary 37 (small primes in APs at polynomial scale) | `AuditModuliLow.body` | `FOUR` |

## Repository layout

- `src/` — 2,050 Lean 4 modules implementing the amplifier, bilinear/moment bounds, cofactor
  estimates, Cramér model, applications, and audit entry points (`src/ChowlaShiftedPrimes.lean`
  aggregates all 14 headline audit roots).
- `vendor/bv_goldbach/` — local Lake subpackage containing the 118-module Lean 4.35.0 port of
  Steve Hubbard's Bombieri–Vinogradov formalization (`GoldbachLean`, `entries/bombierivinogradov1965`,
  namespace renamed `LeanLab` to `LeanLabBV` to coexist in one environment with `src/GLs*.lean`).
- `scripts/AuditAll.lean` — standalone probe checking the elaborated signatures and `#print axioms`
  of all 32 headline audit terms; recorded output is in `scripts/AuditAll.out`.
- `scripts/check_audit.py` — mechanical verifier (Python 3 standard library only) checking module
  completeness, absence of `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` and diagnostic commands
  in Lean code, standard axioms, and exact literature hypotheses.
- `scripts/run_nanoda.sh`, `scripts/nanoda_record.json`, `scripts/nanoda.log` — reproducible
  independent-kernel replay script, run metadata (export SHA-256, pinned commits), and verbatim
  `nanoda_bin 0.4.24` transcript (documented in [`docs/NANODA-REPLAY.md`](docs/NANODA-REPLAY.md)).
- `docs/STATEMENTS.md` — full table of statements, definitions, literature hypotheses, and route
  notes.
- `docs/ERRATA-AND-DEVIATIONS.md` — summary counts and record of statement fidelity and route
  deviations.
- `docs/NANODA-REPLAY.md` — reproducible independent second-kernel replay record.

## Building and verifying

Toolchain: Lean `v4.35.0` (`lean-toolchain`) and Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, pinned in `lake-manifest.json`). With
[elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get                    # download prebuilt Mathlib oleans
lake build                            # build vendor/bv_goldbach and all 2,050 src/ modules
python3 scripts/check_audit.py --lean # verify live signatures, axioms, and zero sorry/extra inputs
```

To inspect the recorded audit output without running Lean:

```sh
python3 scripts/check_audit.py
```

All 32 headline audit terms have also been replayed in a single run of a second, independent kernel
([`nanoda_lib`](https://github.com/ammkrn/nanoda_lib) / `nanoda_bin 0.4.24` via
`lean4export v4.35.0`: `99,132` declarations checked with no errors), checking only the three
standard axioms `propext`, `Quot.sound`, and `Classical.choice`. The exact command, pinned tool
revisions, exported NDJSON SHA-256, and verbatim checker transcript are archived in
[`docs/NANODA-REPLAY.md`](docs/NANODA-REPLAY.md) (with [`scripts/run_nanoda.sh`](scripts/run_nanoda.sh),
[`scripts/nanoda_record.json`](scripts/nanoda_record.json), and [`scripts/nanoda.log`](scripts/nanoda.log)).

## Errata and deviations

[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) records **0 errata** and
**6 deviations** (3 route/presentation deviations relative to the paper proofs, 1 explicit
$x \ge 2$ range supplied on `ArcsMS.SWIK`, and 2 deliberate scope tightenings on the internal
proved sieve interface `FundLemmaDefs.lean`). Every formal headline statement matches or implies the
printed statement of the paper.

## Attribution and license

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Copyright 2026 Scott D. Hughes.

Third-party Lean formalizations included under the Apache License 2.0 (see [`NOTICE`](NOTICE) for
full details):

- Bombieri–Vinogradov and large sieve modules ported from S. Hubbard's `GoldbachLean`, which
  includes code from the `PrimeNumberTheoremAnd` project and `LinearCombinationPrime` from Mathlib
  v4.34.0.
- Selberg sieve formalization (`src/SS4*.lean`) adapted from A. Mellendijk's `selberg-sieve4` via
  `LeanPool`.
- Combinatorial sieve lemmas (`src/FundLemma*.lean`) adapted from J. Davies's `LeanPool` files.

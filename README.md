# Infinitude and asymptotic count of BCC primes

[aiXiv:2612.07092](https://aixiv.online/abs/2612.07092) · [Paper](paper/BCC.pdf) · [LaTeX](paper/BCC.tex) · [Main declaration](src/BCCInfinitude.lean) · [Quantitative result](src/BCCQuantitative.lean) · [Check the statement](src/BCCTarget.lean) · [Review guide](REVIEW.md)

Are there infinitely many primes `p` such that every prime divisor of `p+2` is congruent to 3 modulo 4? Jones and Zvonkin state this as [Conjecture 1, p. 2, INTEGERS 25 (2025), A75](https://math.colgate.edu/~integers/z75/z75.pdf#page=2). This is the High Impact problem [arxiv-2401.00270](https://lefttosolve.com/p/arxiv-2401.00270). Both 5 and 7 qualify. In particular, 7 qualifies through the repeated factor in 9. The prime 2 fails.

**Yes.** The main theorem is

```lean
theorem OMA.solution : {p : ℕ | p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3}.Infinite :=
  BCC.of_nonvanishing LFunction_ne_zero_of_half_lt_re
```

### Scope

The theorem uses the literal proposition from the [pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/edb36c897a058b5c3e58d24f45a231d6799adeb7/statements/arxiv-2401.00270.lean). The upstream statement file is excluded from the build. The proof also gives one fixed integer `k ≥ 2` and a constant `d > 0` such that every sufficiently large real `x` satisfies

> At least `d x / (log x)²` of the primes `x < p ≤ 2x` meet the condition, with `p+2` squarefree and having exactly `k` distinct prime factors.

The argument does not specify the integer `k`. The third formal conclusion, `BCC.band_estimate`, is the estimate in Proposition 3 of the paper. The accompanying paper separately derives an asymptotic count and encloses its leading constant. These supplementary calculations are outside the formal theorem.

### Verification

Lean 4.35.0 checked the proof. The [axiom report](evidence/full-audit.log) contains only `propext`, `Classical.choice` and `Quot.sound`. [con-ron](evidence/con-ron.log) accepted the full export in verified mode after the statement comparison. The [receipt](evidence/certificate.json) identifies the export. No prime distribution estimate, nonvanishing statement or other mathematical hypothesis remains as a premise of the infinitude theorem.

This is a standalone project. It proves the proposition specified by Left to Solve using additional libraries and makes no claim of acceptance by that platform. The [provenance and credits](NOTICE) identify the source materials.

The [Left to Solve pull request](https://github.com/lefttosolve2/open-math-agents/pull/315151) contains a reduction and a proof of its third step. The [supplementary check](platform/README.md) compares the submitted statements and proves all three steps in the standalone project. See the [audit](evidence/reduction-audit.log).

All [six proof replays](evidence/full-replay.log) passed on the same export from the compressed certificate.

The [clean build](evidence/rebuild.log) compiled all 2,234 modules from source with only the pinned Mathlib dependencies cached. The resulting 5,470,496,284-byte proof export matched the original byte for byte.

### Check the certificate

Use Python 3.9 or later and the official [Lean 4.35.0 toolchain](https://github.com/leanprover/lean4/releases/tag/v4.35.0). Run all commands from this directory. Elan will select the pinned version. The scripts use only the Python standard library and the verification tools bundled in Lean's `bin` directory.

Download the [compressed proof export](https://github.com/FelixDou/bcc-primes/releases/download/v1.0.0/BCC.ndjson.gz). If `BCC.ndjson.gz` is alongside this directory, a proof replay requires no Mathlib download, compilation of the project or network connection after installing Lean. It reads the compressed file, checks the recorded byte count and SHA-256, compares the exported statements, then runs Nanoda and the default Lean kernel.

```sh
python3 -B check_certificate.py ../BCC.ndjson.gz
```

For a single check use `--checker con-ron` or `--nanoda-only`. Add `--paranoid` for Nanoda and the two Lean kernels. Use `--all-checkers` for con-ron, con-leche, Nanoda, the Lean default and paranoid kernels, and lean4lean in sequence. Each runs in its own process. The success marker is `BCC CERTIFICATE VERIFIED`. Allow at least 7 GB of free temporary space for the uncompressed export. Timings and memory depend on the machine.

### Build the source

First, `python3 -B verify.py --sources` checks the file hashes, the pinned proposition and the import closure. This quick check needs no Lean installation and does no mathematics.

For a full source build, use the pinned manifest and a clean copy of this directory. The first command downloads dependencies and the Mathlib cache. The second compiles all the project and library modules, checks the target and the axioms, then exports the proof and runs all six checkers. Replacing `--all-checkers` with `--replay` selects just Nanoda and the default Lean kernel.

```sh
lake exe cache get
python3 -B verify.py --jobs 4 --all-checkers
```

* The bounded builder compiles 2,234 modules plus the separate checks. Allow hours for the build on a laptop and several GB for the Mathlib cache. Use `--jobs 1` or `--jobs 2` on machines with less RAM. Repeating the command resumes work in `.verification`. The per-module logs are in `.verification/log`.
* The builder discards inherited Lean import paths. It uses the pinned dependencies in `.lake/packages`, Lean's standard library and the current output folder. An existing Git checkout of a dependency must have the recorded commit.
* Use `python3 -B verify.py --statements` after the cache download to compile only the independent definitions. Use `python3 -B verify.py --jobs 4` to build and audit without a proof replay. To use a finished `lake build` instead of the bounded builder, replace `--jobs 4` with `--from-lake`.
* Success markers for the full command are `EXACT TARGET MATCH`, `EXACT QUANTITATIVE MATCH`, `LEAN TYPE AND AXIOM CHECKS PASSED`, `EXPORT REPLAY PASSED` and `BCC VERIFICATION COMPLETE`. The generated export is `.verification/BCC.ndjson`.

### What is checked

1. [BCCTarget](src/BCCTarget.lean) and [BCCTransferStatement](src/BCCTransferStatement.lean) each import only Mathlib. [Challenge](Challenge.lean) imports these two files and independently defines the quantitative family and bound. An isolated process exports these definitions with their transitive dependencies.
2. [Audit](Audit.lean) compares the elaborated type of `OMA.solution` with the value of `BCC.Target`. It also checks the quantitative type and the transitive axioms. The permitted set is `propext`, `Classical.choice` and `Quot.sound`.
3. [compare_export.py](compare_export.py) checks that the *entire* isolated export appears byte for byte at the start of the combined export. The compressed-certificate path uses its [recorded digest](evidence/reference.json). It then checks the four theorem types by their expression indices in the combined export. The separate kernel replays check the proof terms. The SHA-256 receipts identify files within this distribution and carry no digital signature.

### Mathematical guide

The key is to average over products of small prime factors in disjoint intervals. Select only factors congruent to 3 modulo 4 and require the remaining cofactor to be a larger prime in the same class. A cofactor estimate allows this selection. A lower sieve gives enough mass after the averaging. The large prime and the order of the smaller intervals determine the factorization uniquely.

| Files | Role |
|---|---|
| [R2](src/R2.lean), [BCCAtCofactor](src/BCCAtCofactor.lean) | Reduce the claim to a comparison, a lower bound for the model and a harmonic prime sum. |
| [BCCCofactor](src/BCCCofactor.lean), [BCCTransfer](src/BCCTransfer.lean) | Insert the residue selectors and control prime powers. Specialize the comparison for arbitrary bounded cofactor weights. |
| [BCCResidue](src/BCCResidue.lean), [BCCModel](src/BCCModel.lean), [BCCProgressions](src/BCCProgressions.lean), [BCCBand](src/BCCBand.lean) | Prove the required lower sieve and harmonic mass with the extra congruence. |
| [BCCGrowth](src/BCCGrowth.lean), [BCCCircles](src/BCCCircles.lean), [BCCLogBound](src/BCCLogBound.lean), [BCCInverse](src/BCCInverse.lean) | Derive growth and reciprocal estimates for Dirichlet L-functions from the nonvanishing theorem. |
| [BCCZeta](src/BCCZeta.lean), [BCCMobius](src/BCCMobius.lean), [BCCEngine](src/BCCEngine.lean), [BCCComparison](src/BCCComparison.lean) | Supply the analytic estimates in Hughes's argument and establish the second cofactor estimate. |
| [BCCPairs](src/BCCPairs.lean), [BCCCount](src/BCCCount.lean) | Count distinct primes and recover the squarefree lower bound with a single fixed number of factors. |
| [BCCInfinitude](src/BCCInfinitude.lean), [BCCQuantitative](src/BCCQuantitative.lean) | Close all remaining inputs using the [nonvanishing theorem](deps/grh/src/Main.lean). |

### Provenance

See [NOTICE](NOTICE), [LICENSE](LICENSE), [upstream checks](evidence/upstream.log) and the [archive receipts](evidence/archives.json). The 22 proof modules in `src` include adaptations credited in the sources and notices. The 2,212 imported Lean files under `deps` are unmodified selections. Mathlib is pinned to [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).

* Scott D. Hughes, [Two-point Chowla and multiplicative functions at shifted primes](https://arxiv.org/abs/2612.15815v1), Theorem 12 and Corollary 13. The [v1.0.0 source](https://github.com/scottdhughes/chowla-shifted-primes-lean/tree/3bf815d9b2b0d058bfa353e9a12ff611e55888d8) includes a port from Steve Hubbard's GoldbachLean. We use the port and replace the analytic hypotheses of the relevant assembly by proved estimates.
* Levent Alpöge with Claude, [Dirichlet nonvanishing, compact edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact). See A. V. Sutherland's [independent verification materials](https://math.mit.edu/~drew/shortgrh/) for the upstream proof.

To compare the selected source files against the original archives, obtain the [Hughes tarball](https://codeload.github.com/scottdhughes/chowla-shifted-primes-lean/tar.gz/refs/tags/v1.0.0) and the [compact proof repository tarball](https://codeload.github.com/lsernau/grh-lean/tar.gz/72fead10). Run `python3 -B check_upstream.py path/to/hughes.tar.gz path/to/grh.tar.gz`. This verifies the embedded Git revisions and all selected file contents.

### Numerical checks

[certify.py](numerics/certify.py) uses integer intervals for the leading constant. [check_finite.py](numerics/check_finite.py) tests the counting weights, the local products and the first five rows of the counts by trial division. [constant.py](numerics/constant.py) additionally requires `mpmath` and compares the numerical values at two precisions. The table in [counts.csv](numerics/counts.csv) can be regenerated using a C++17 compiler.

```sh
python3 -B numerics/certify.py
python3 -B numerics/check_finite.py
python3 -B numerics/constant.py
c++ -O3 -std=c++17 numerics/count.cpp -o bcc-count
./bcc-count 10 > counts-check.csv
cmp counts-check.csv numerics/counts.csv
```

### Authorship and licensing

Félix Doublet, project initiator and publisher. OpenAI Codex (GPT-6) developed the arguments, adapted the cited formalizations, ran the checks and wrote the paper.

The release code uses the Apache License 2.0, with third-party notices in [NOTICE](NOTICE). The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

# Checking the Left to Solve reduction against the full proof

[PR #315151](https://github.com/lefttosolve2/open-math-agents/pull/315151) contains two Lean files. [R2](../lts/reductions/arxiv-2401.00270.R2.lean) proves the infinitude statement from H1, H2 and H3. The [step proof](../lts/proofs/arxiv-2401.00270.R2.H3.lean) proves H3. Both passed the local Left to Solve checker on Lean 4.33.1. The links go to exact copies of the submitted files. The [record](submission.json) identifies their commit and SHA-256 digests. The platform independently adjudicates them.

The standalone project proves all three inputs on Lean 4.35.0. It uses analytic libraries outside the platform's permitted imports. This directory lets you check the correspondence.

## Compare the sources

From the repository root run

```sh
python3 -B platform/check.py --sources
```

To use your own checkout of the [submitted revision](https://github.com/FelixDou/open-math-agents/tree/55b96fa906d91ce763f4b096a8d320472814a77d), append `--checkout /path/to/open-math-agents`. This comparison reads files as text. It never executes files in the checkout.

The definitions of H1, H2 and H3 are byte-for-byte identical in the PR, [the standalone reduction](../src/R2.lean) and [the separate copy](PortedReduction.lean). Inside the namespace, the port replaces the upstream type reference with the [literal proposition](../evidence/target.json) and updates three lemma names. The copies of the band argument also agree after the two conditional-expression lemma renamings.

| Lean 4.33.1 | Lean 4.35.0 |
|---|---|
| `Finset.prod_le_prod` | `Finset.prod_le_prod₀` |
| `if_pos` | `ite_eq_left` |
| `if_neg` | `ite_eq_right` |

## Check the proofs of all three inputs

After the [standalone source build](../README.md#build-the-source), run

```sh
python3 -B platform/check.py
```

[PortedReduction.lean](PortedReduction.lean) imports only Mathlib. It elaborates a second copy of the reduction in a fresh namespace. [Check.lean](Check.lean) establishes equality of the corresponding propositions by `rfl`. It also compares their elaborated bodies after aligning the names of the three auxiliary proofs that Lean generated in each namespace. The [audit](../evidence/reduction-audit.log) shows the result. The final declarations prove all three inputs without hypotheses.

| Declaration | Proof |
|---|---|
| `BCC.Platform.proof1` | [Cofactor comparison](../src/BCCComparison.lean) and [removal of higher prime powers](../src/BCCCofactor.lean) |
| `BCC.Platform.proof2` | [Progression estimates](../src/BCCProgressions.lean) and [lower sieve](../src/BCCModel.lean) |
| `BCC.Platform.proof3` | [Prime harmonic mass in the class 3 modulo 4](../src/BCCBand.lean) |

Finally, `BCC.Platform.result` applies the copied reduction to these proofs. The audit checks the transitive axioms of each equality, each input and the result. The success line is `ALL THREE INPUTS AND INFINITUDE CHECKED IN LEAN 4.35.0`. This supplementary check runs separately from the original [proof export](../evidence/certificate.json).

import VsumDefs

/-!
# MertensV1: target V1 of Mertens

the paper (sha256 306c6a03fb491f70...), line 640: `c ≥ 2` is fixed; `w_1 < ... < w_K` are
reals with `w_1 ≥ log f` and `L ≤ f`; `P_i = {p : e^{w_i} < p ≤ e^{c w_i}}` and
`V_i = sum_{p in P_i} 1/p = log c + o(1)`. The top-level audit's composition needs only the lower bound
`v_0 ≤ V_i` for large `w_i`; that is V1.

The band sum is `Band.Vsum` from `VsumDefs` (imported, not written again). This file holds
closed propositions and no proofs.

* `V1Bound` : for every real `c ≥ 2` there are reals `v0 > 0` and `W0` with
 `v0 ≤ Band.Vsum c w` for every real `w ≥ W0`; `v0` and `W0` are chosen after
 `c` and before `w`.
* `V1Controls` : two closed controls showing the conclusion is not automatic: without `W0` it
 fails at `c = 2` (`Vsum 2 0 = 0`), and at `c = 1` it fails for every `W0`
 (`Vsum 1 w = 0` for all `w`).
* `V1` : `Band.VsumPins ∧ V1Controls ∧ V1Bound`. The pins carry V1's non-vacuity pin
 `Band.Vsum 2 (Real.log 5) ≠ 0` (pin (4) of `Band.VsumPins`); V1's hypothesis
 `2 ≤ c` holds at `c = 2`.
-/

namespace MertensV1

/-- V1, the lower bound (line 640, `V_i ≥ v_0` for large `w_i`): for every real `c ≥ 2` there
are reals `v0` and `W0` with `0 < v0` such that `v0 ≤ Band.Vsum c w` for every real `w ≥ W0`. -/
def V1Bound : Prop :=
  ∀ c : ℝ, 2 ≤ c → ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum c w

/-- Controls. (a) Dropping `W0` makes the conclusion false at `c = 2`: `Band.Vsum 2 0 = 0`.
(b) At `c = 1` the conclusion fails for every `v0 > 0` and `W0`: `Band.Vsum 1 w = 0` for all
`w`, the band `(e^w, e^w]` being empty. -/
def V1Controls : Prop :=
  (¬ ∃ v0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, v0 ≤ Band.Vsum 2 w) ∧
  (¬ ∃ v0 W0 : ℝ, 0 < v0 ∧ ∀ w : ℝ, W0 ≤ w → v0 ≤ Band.Vsum 1 w)

/-- Target V1 with the band-sum pins and the controls. -/
def V1 : Prop := Band.VsumPins ∧ V1Controls ∧ V1Bound

end MertensV1

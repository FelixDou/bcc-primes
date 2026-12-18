import EndWeights577

/-! Proof of `EngineEndPlan.Weights` (paper line 1031): `C_*^2 * edgeC = ∏_i (V_i^(J+2))⁻¹ J!`.
No hypothesis on `V_i`: at `V_i = 0` both sides of the per-band identity are `0` (`inv_zero`). -/

namespace EngineEndWeights588
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- `V_i = ∑_{p ∈ P_i} 1/p ≥ 0`. -/
theorem vb_nonneg (X : Data) (i : Fin X.K) : 0 ≤ Vb X i :=
  Finset.sum_nonneg (fun p _ => by positivity)

/-- `C(setup X)^2 = ∏_i (V_i^(J+1))⁻¹ (J+1)!`, using `0 ≤ V_i` for `sqrt`. -/
theorem c_sq (X : Data) :
    C (setup X) ^ 2 = ∏ i : Fin X.K, ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ)) := by
  show (∏ i : Fin X.K, Real.sqrt ((Vb X i ^ (X.J + 1))⁻¹ * ((X.J + 1).factorial : ℝ))) ^ 2 = _
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (pow_nonneg (vb_nonneg X i) _)) (by positivity))

/-- The per-band identity `(V^(J+1))⁻¹ (J+1)! (V (J+1))⁻¹ = (V^(J+2))⁻¹ J!`, for every real `V`. -/
theorem band_id (V : ℝ) (J : ℕ) :
    (V ^ (J + 1))⁻¹ * ((J + 1).factorial : ℝ) * (V * ((J : ℝ) + 1))⁻¹
      = (V ^ (J + 2))⁻¹ * (J.factorial : ℝ) := by
  have hJ : ((J : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ((J : ℝ) + 1) * ((J : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hJ
  have h2 : (V ^ (J + 2))⁻¹ = (V ^ (J + 1))⁻¹ * V⁻¹ := by
    rw [show J + 2 = (J + 1) + 1 from rfl, pow_succ, mul_inv]
  rw [h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
  calc (V ^ (J + 1))⁻¹ * (((J : ℝ) + 1) * (J.factorial : ℝ)) * (V⁻¹ * ((J : ℝ) + 1)⁻¹)
      = (V ^ (J + 1))⁻¹ * V⁻¹ * (J.factorial : ℝ) * (((J : ℝ) + 1) * ((J : ℝ) + 1)⁻¹) := by ring
    _ = (V ^ (J + 1))⁻¹ * V⁻¹ * (J.factorial : ℝ) := by rw [h1, mul_one]

theorem weights : EngineEndPlan.Weights := by
  intro X
  rw [c_sq X]
  unfold edgeC
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => band_id (Vb X i) X.J)

end EngineEndWeights588

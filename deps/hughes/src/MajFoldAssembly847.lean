import MajFoldPlan

/-!
Proof of the frozen MajAssembly (n36), the paper lines 889-892 and 1081.
Adapted from the graph evidence of n35 after checking the frozen SHA256 and binders.
Only the ten-file frozen ArcsFold/MajFold closure is imported.
Cflat0 is chosen from ArcPointBody before nu; Ch = 4*Cp is chosen after nu.
-/

namespace MajFoldAssembly847

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL ArcsFold.ArcsMJ Complex MeasureTheory

/-- `RootHyp` contains `BHyp`, whose fifth conjunct is `1 ≤ k.Y`. -/
theorem root_Y_ge_one {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ θ A0 Cflat cY cθ ηm L : ℝ}
    {ψ : ℝ → ℝ} {X : Data} {hX : X.K = K0} {k : Kern}
    (h : RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k) : 1 ≤ k.Y := by
  obtain ⟨hB, -⟩ := h
  obtain ⟨-, -, -, -, hY, -⟩ := hB
  exact hY

/-- Line 1081: `(4 L^(3 A0) / Y) * (Cp * (Y^2 M N) * L^(-(E + 3 A0))) = 4 Cp (Y M N) L^(-E)`. -/
theorem scalar_cancel (L Y M N Cp A0 E : ℝ) (hL : 0 < L) (hY : Y ≠ 0) :
    4 * L ^ (3 * A0) / Y * (Cp * (Y ^ (2 : ℕ) * M * N) * L ^ (-(E + 3 * A0))) =
      4 * Cp * (Y * M * N) * L ^ (-E) := by
  have hexp : L ^ (3 * A0) * L ^ (-(E + 3 * A0)) = L ^ (-E) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [← hexp]
  field_simp

/-- The frozen n36 MajAssembly, the paper lines 889-892 and 1081. -/
theorem majAssembly : MajAssembly := by
  intro hQ hP hMeas K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη0 hη0s hψ hψc hc hκ hθ hθκ hA0 hC
    hE hcY hcθ hcX hv0
  obtain ⟨Cflat0, -, hCf⟩ := hP K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη0 hη0s hψ hψc hc hκ hθ
    hθκ hA0 hC hE hcY hcθ hcX hv0
  refine ⟨Cflat0, fun Cflat hCflat ν hν => ?_⟩
  obtain ⟨Cp, x0, hCp, hx0, hpt⟩ := hCf Cflat hCflat ν hν
  refine ⟨4 * Cp, x0, fun x hx X hX k M N ξ α β hRoot hη hV hM hN hMN hξ hα hβ hβC => ?_⟩
  have hx1 : Real.exp 1 ≤ x := le_trans hx0 hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx1
  have hLpos : 0 < Real.log x := by linarith
  have hY1 : 1 ≤ k.Y := root_Y_ge_one hRoot
  have hYpos : 0 < k.Y := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hM
  have hNpos : 0 < N := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hN
  have hG := hpt x hx X hX k M N ξ α β hRoot hη hV hM hN hMN hξ hα hβ hβC
  obtain ⟨-, -, -, -, -, -, -, hB⟩ := hQ X k (Real.log x) A0 ν M N ξ α β
  have hW : 0 ≤ k.Y ^ (2 : ℕ) * M * N :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hMpos.le) hNpos.le
  have hB0 : 0 ≤ Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0)) :=
    mul_nonneg (mul_nonneg hCp.le hW) (Real.rpow_nonneg hLpos.le _)
  have hvol := hMeas (Real.log x) A0 k.Y ν hν hLpos.le hYpos.le
  calc ‖QMaj X k (Real.log x) A0 ν M N ξ α β‖
      ≤ volume.real (M1nu (Real.log x) A0 k.Y ν) *
          (Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))) := hB _ hB0 hG
    _ ≤ 4 * Real.log x ^ (3 * A0) / k.Y *
          (Cp * (k.Y ^ (2 : ℕ) * M * N) * Real.log x ^ (-(E + 3 * A0))) :=
        mul_le_mul_of_nonneg_right hvol hB0
    _ = 4 * Cp * (k.Y * M * N) * Real.log x ^ (-E) := scalar_cancel _ _ _ _ _ _ _ hLpos hYpos.ne'

end MajFoldAssembly847

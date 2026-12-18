import ProductFinite415
import ProductScalar415

namespace ProductProof415
open scoped BigOperators
open Dirty Engine EngineBParts

theorem productCount (ho : OmissionCount) : ProductCount := by
  classical
  refine ⟨products_empty, products_mem ho, ?_⟩
  intro K hK c κ Cflat cY L hc hκ hC _hcY hL X hX k G hG hB
  obtain ⟨hb, hstep, hstart, hJ, _hY, _hf⟩ := hB
  obtain ⟨_hLp, _hlog, hlog0, hC1⟩ := start_bounds K hK κ Cflat L hκ hC hL
  have hw : ∀ i, 0 ≤ X.w i := fun i =>
    (mul_nonneg (by linarith) hlog0).trans (hstart i)
  have hmono := weights_monotone X.K X.w c hc hw hstep
  have hfirst : Real.log (BFirst K hK X hX) =
      X.w (Fin.cast hX.symm (⟨0, hK⟩ : Fin K)) := by
    exact Real.log_exp _
  refine ⟨hfirst ▸ hw _, ?_, ?_⟩
  · intro i
    rw [hfirst]
    exact hmono (by show (0 : ℕ) ≤ i.val; omega)
  · intro I hI
    let m := I.max' hI
    have hO : ((X.J + 1 : ℕ) : ℝ) ^ X.K ≤ Real.exp (X.w m / 30) := by
      rw [hX]
      exact choices_bound K hK κ Cflat L (X.w m) X.J hκ hC hL (hstart m) hJ
    have hZ := z_card X c (by linarith) hw (band_card X c hb) I hI
    have hsum := weighted_prefix_bound X.K X.w c hc hw hstep m
    calc
      ((products X G I (I.max' hI)).card : ℝ) ≤
          ((X.J + 1 : ℕ) : ℝ) ^ X.K * ((ZTuples X I m).card : ℝ) :=
        products_card ho X G hG I m
      _ ≤ Real.exp (X.w m / 30) *
          Real.exp (c * ∑ i ∈ Finset.univ.filter (fun i : Fin X.K => i < m), X.w i) :=
        mul_le_mul hO hZ (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (X.w m / 30 +
          c * ∑ i ∈ Finset.univ.filter (fun i : Fin X.K => i < m), X.w i) :=
        (Real.exp_add _ _).symm
      _ ≤ Real.exp (X.w m / 6) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (X.w (I.max' hI) / 5) := Real.exp_le_exp.mpr (by dsimp [m]; nlinarith [hw m])

end ProductProof415

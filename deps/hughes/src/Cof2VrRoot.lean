import Cof2Vr

/-! Local proof: `Cof2Plan.VrMain` (n52) from `Cof2Vr.VrSum`, `Cof2Vr.VrW1aPt`,
`Cof2Vr.VrW2Pt` and `Cof2Vr.VrW1modPt`, in this order, with `c0 = 3`. `κ < 1` comes from `0 < θ` and
`2θ + 3κ < 1`. The first two main terms are compared with the zero weight (`MT lam 0 = 0`). -/

namespace Cof2VrRoot

open Dirty EngineEnd Finset Cof2Plan Cof2Vr

lemma vr_zero (Q r N : ℕ) : TypeI.Vr Q (fun _ => (((0 : ℝ) : ℝ) : ℂ)) r N = 0 := by
  simp [TypeI.Vr]

lemma mt_zero (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam : ℕ → ℝ) (R0 : ℝ) :
    MT X ξ γ fa ν x lam (fun _ => 0) R0 = 0 := by
  simp [MT, TypeI.Vr]

lemma wt_nonneg (r N : ℕ) (w u : ℝ) (hu : 0 ≤ u) :
    0 ≤ ((r.divisors.card : ℝ) / (r.totient : ℝ)) * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
      (u + ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) := by
  apply mul_nonneg
  · apply mul_nonneg
    · positivity
    · exact Finset.prod_nonneg (fun p _ => by positivity)
  · exact add_nonneg hu (Finset.sum_nonneg (fun p _ => by positivity))

theorem vrMain (hS : VrSum) (h1 : VrW1aPt) (h2 : VrW2Pt) (h3 : VrW1modPt) : Cof2Plan.VrMain := by
  intro hR hV
  refine ⟨3, ?_⟩
  intro c κ θ A fa K0 B1 hc hκ hθ hθκ hA hfa _hK0 hB1 Cflat hCflat ν hν
  have hκ1 : κ < 1 := by linarith
  obtain ⟨CS, xS, hCS, hSum⟩ := hS hV c θ A fa K0 B1 hc hA hfa hB1 Cflat hCflat ν hν
  obtain ⟨K1, x1, hK1, hP1⟩ := h1 hR κ A fa B1 hκ hκ1 hA hfa hB1 ν hν
  obtain ⟨K2, x2, hK2, hP2⟩ := h2 hR κ A fa B1 hκ hκ1 hA hfa hB1 ν hν
  obtain ⟨K3, x3, hK3, hP3⟩ := h3 hR κ A fa B1 hκ hκ1 hA hfa hB1 ν hν
  refine ⟨CS * (K1 + K2 + K3), max (max xS x1) (max (max x2 x3) 3), ?_⟩
  intro x hx X hXK ξ γ w hB hξ hγ hw1 hw2
  have hxS : xS ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx3 : x3 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hx5 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxnn : 0 ≤ x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hu1 : 0 ≤ Real.log x ^ (-A - B1 - 2) := Real.rpow_nonneg hLpos.le _
  have hXL : 0 ≤ x * Real.log x ^ (-A) := mul_nonneg hxnn hLA
  have hmono : ∀ K : ℝ, 0 ≤ K → K ≤ K1 + K2 + K3 →
      CS * K * x * Real.log x ^ (-A) ≤ CS * (K1 + K2 + K3) * x * Real.log x ^ (-A) := by
    intro K _ hK
    have : CS * K ≤ CS * (K1 + K2 + K3) := mul_le_mul_of_nonneg_left hK hCS
    calc CS * K * x * Real.log x ^ (-A) = (CS * K) * (x * Real.log x ^ (-A)) := by ring
      _ ≤ (CS * (K1 + K2 + K3)) * (x * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right this hXL
      _ = CS * (K1 + K2 + K3) * x * Real.log x ^ (-A) := by ring
  have hS' := hSum x hxS X hXK ξ γ w hB hξ hγ hw1
  refine ⟨?_, ?_, ?_⟩
  · -- `T1`, the `log n` part: compare with the zero weight
    have h := hS' (fun n : ℕ => Real.log (n : ℝ)) (W1a x κ fa ν) (fun _ => 0) K1 (Or.inr rfl) hK1
      (by
        intro r hr1 hr N hN1 hN
        rw [vr_zero, sub_zero]
        exact le_trans (hP1 x hx1 r hr1 hr N hN1 hN)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wt_nonneg r N w _ hu1)) hK1))
    rw [mt_zero, sub_zero] at h
    exact le_trans h (hmono K1 hK1 (by linarith))
  · -- `T2`: compare with the zero weight
    have h := hS' (fun _ => 1) (W2 x κ fa ν) (fun _ => 0) K2 (Or.inl rfl) hK2
      (by
        intro r hr1 hr N hN1 hN
        rw [vr_zero, sub_zero]
        exact le_trans (hP2 x hx2 r hr1 hr N hN1 hN)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wt_nonneg r N w _ hu1)) hK2))
    rw [mt_zero, sub_zero] at h
    exact le_trans h (hmono K2 hK2 (by linarith))
  · -- `T1`, the `-log d` part, against the model
    have h := hS' (fun _ => 1) (W1 x κ fa ν) (Wmod x fa ν w) K3 (Or.inl rfl) hK3
      (fun r hr1 hr N hN1 hN => hP3 x hx3 w hw1 hw2 r hr1 hr N hN1 hN)
    exact le_trans h (hmono K3 hK3 (by linarith))

end Cof2VrRoot

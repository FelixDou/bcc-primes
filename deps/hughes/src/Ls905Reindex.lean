import Ls905Basic

namespace Ls905
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section
set_option maxHeartbeats 1000000

def indSum (b : ℕ → ℂ) (lo hi d r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ N ∈ Icc lo hi, b N * ψ (N : ZMod r) * if Nat.Coprime N d then 1 else 0

lemma shift_sum {M : Type} [AddCommMonoid M] (Q : ℕ) (F : ℕ → M) :
    ∑ j ∈ range Q, F (j + 1) = ∑ y ∈ Icc 1 Q, F y := by
  apply sum_bij (fun j _ => j + 1)
  · intro j hj
    simp only [mem_range] at hj
    exact mem_Icc.mpr (by omega)
  · intro j hj k hk he
    omega
  · intro y hy
    have hy' := mem_Icc.mp hy
    refine ⟨y - 1, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

lemma sub_sum {α M : Type} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (F : α → M) :
    (∑ a : {a // p a}, F a) = ∑ a ∈ univ.filter p, F a := by
  exact (Finset.sum_subtype (univ.filter p) (by simp) F).symm

lemma fiber_sum (hI : Induced) (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    [NeZero r] [NeZero (r * d)] (b : ℕ → ℂ) (lo hi : ℕ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (r * d))).filter
       (fun χ => χ.conductor = r), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod (r * d))‖) =
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
       (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d r ψ‖ := by
  obtain ⟨e, he⟩ := hI.2 r d hr hd
  calc
    _ = ∑ χ : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r},
        ‖∑ N ∈ Icc lo hi, b N * χ.1 (N : ZMod (r * d))‖ :=
      (sub_sum (fun χ : DirichletCharacter ℂ (r * d) => χ.conductor = r)
        (fun χ => ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod (r * d))‖)).symm
    _ = ∑ χ : {χ : DirichletCharacter ℂ (r * d) // χ.conductor = r},
        ‖indSum b lo hi d r (e χ).1‖ := by
      apply sum_congr rfl
      intro χ hχ
      congr 1
      unfold indSum
      apply sum_congr rfl
      intro N hN
      rw [he χ N]
      ring
    _ = ∑ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
        ‖indSum b lo hi d r ψ.1‖ := Equiv.sum_comp e (fun ψ => ‖indSum b lo hi d r ψ.1‖)
    _ = _ := sub_sum (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive)
      (fun ψ => ‖indSum b lo hi d r ψ‖)

lemma divisor_sum_le (r Q : ℕ) (hr : 1 ≤ r) (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) :
    ∑ y ∈ Icc 1 Q, (if r ∣ y then F (y / r) else 0) ≤ ∑ d ∈ Icc 1 Q, F d := by
  rw [← sum_filter]
  apply sum_le_sum_of_injOn (fun y => y / r)
  · intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hea : r * (a / r) = a := Nat.mul_div_cancel' ha'
    have heb : r * (b / r) = b := Nat.mul_div_cancel' hb'
    change a / r = b / r at he
    rw [← hea, ← heb, he]
  · intro d hd
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
    obtain ⟨hy, hry⟩ := mem_filter.mp hy
    have hp : 1 ≤ y / r := by
      have he := Nat.mul_div_cancel' hry
      have := (mem_Icc.mp hy).1
      nlinarith
    exact mem_Icc.mpr ⟨hp, (Nat.div_le_self _ _).trans (mem_Icc.mp hy).2⟩
  · intro y hy
    rfl
  · intro d hd hn
    exact hF d

lemma fiber_weighted (hI : Induced) (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    [NeZero r] [NeZero (r * d)] (b : ℕ → ℂ) (lo hi : ℕ) :
    (1 / ((r * d).totient : ℝ)) *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (r * d))).filter
        (fun χ => χ.conductor = r), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod (r * d))‖) ≤
    (1 / (d.totient : ℝ)) * (1 / (r.totient : ℝ)) *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d r ψ‖ := by
  rw [fiber_sum hI r d hr hd]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun ψ hψ => norm_nonneg _))
  have ht : (0 : ℝ) < (r.totient : ℝ) * (d.totient : ℝ) := by
    have htr : 0 < r.totient := Nat.totient_pos.mpr (by omega)
    have htd : 0 < d.totient := Nat.totient_pos.mpr (by omega)
    positivity
  have hphi : (r.totient : ℝ) * (d.totient : ℝ) ≤ ((r * d).totient : ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative r d
  simpa [one_div, mul_inv_rev] using one_div_le_one_div_of_le ht hphi

lemma char_sort (hI : Induced) (y : ℕ) (hy : 1 ≤ y) [NeZero y]
    (R : ℝ) (hR : 1 ≤ R) (b : ℕ → ℂ) (lo hi : ℕ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R),
        ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖) =
    ∑ j ∈ J R, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
      (fun χ => χ.conductor = j + 1), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖ := by
  have hm (χ : DirichletCharacter ℂ y) :
      χ.conductor - 1 ∈ J R ↔ R < (χ.conductor : ℝ) ∧ (χ.conductor : ℝ) ≤ 2 * R := by
    have hc := (hI.1 y hy χ).1
    have he : χ.conductor - 1 + 1 = χ.conductor := by omega
    have hf := Nat.le_floor_iff (show (0 : ℝ) ≤ 2 * R by linarith) (n := χ.conductor)
    simp only [J, mem_filter, mem_range, he]
    constructor
    · rintro ⟨hj, hRr⟩
      exact ⟨hRr, hf.mp (by omega)⟩
    · rintro ⟨hRr, hj⟩
      exact ⟨by have := hf.mpr hj; omega, hRr⟩
  calc
    _ = ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor - 1 ∈ J R), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖ := by
      congr 1
      ext χ
      simp only [mem_filter, mem_univ, true_and, hm]
    _ = ∑ j ∈ J R, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor - 1 = j), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖ :=
      (sum_fiberwise_eq_sum_filter _ _ _ _).symm
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      congr 1
      ext χ
      have hc := (hI.1 y hy χ).1
      simp only [mem_filter, mem_univ, true_and]
      omega

lemma fiber_y_bound (hI : Induced) (y : ℕ) (hy : 1 ≤ y) [NeZero y]
    (j : ℕ) (b : ℕ → ℂ) (lo hi : ℕ) :
    (1 / (y.totient : ℝ)) *
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor = j + 1), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖) ≤
    if (j + 1) ∣ y then
      (1 / ((y / (j + 1)).totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi (y / (j + 1)) (j + 1) ψ‖ else 0 := by
  by_cases hdv : (j + 1) ∣ y
  · rw [if_pos hdv]
    obtain ⟨d, rfl⟩ := hdv
    have hd : 1 ≤ d := by nlinarith
    simpa only [Nat.mul_div_cancel_left _ (by omega : 0 < j + 1)] using fiber_weighted hI (j + 1) d (by omega) hd b lo hi
  · rw [if_neg hdv]
    have he : (univ : Finset (DirichletCharacter ℂ y)).filter
        (fun χ => χ.conductor = j + 1) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro χ hχ hc
      have := (hI.1 y hy χ).2.1
      exact hdv (hc ▸ this)
    simp [he]

lemma mass_induced (hI : Induced) (X : Data) (Q : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (ξ γ : ℕ → ℂ) (lo hi : ℕ) :
    lsMass X Q R ξ γ lo hi ≤
      ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) *
        mean R (fun r ψ => ‖indSum (Fb X ξ γ) lo hi d r ψ‖) := by
  let b := Fb X ξ γ
  have heq : lsMass X Q R ξ γ lo hi =
      ∑ j ∈ J R, ∑ y ∈ Icc 1 Q,
        if hy : 1 ≤ y then
          (letI : NeZero y := ⟨by omega⟩
          (1 / (y.totient : ℝ)) *
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ y)).filter
              (fun χ => χ.conductor = j + 1), ‖∑ N ∈ Icc lo hi, b N * χ (N : ZMod y)‖)
        else 0 := by
    unfold lsMass
    have hs (k : ℕ) := char_sort hI (k + 1) (by omega) R hR b lo hi
    simp only [b] at hs
    simp_rw [hs, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← shift_sum]
    apply sum_congr rfl
    intro k hk
    simp only [show 1 ≤ k + 1 by omega, dite_true, b]
  rw [heq]
  calc
    _ ≤ ∑ j ∈ J R, ∑ y ∈ Icc 1 Q,
        if (j + 1) ∣ y then
          (1 / ((y / (j + 1)).totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
              (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi (y / (j + 1)) (j + 1) ψ‖ else 0 := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro y hy
      have hyp := (mem_Icc.mp hy).1
      simp only [dif_pos hyp]
      letI : NeZero y := ⟨by omega⟩
      exact fiber_y_bound hI y hyp j b lo hi
    _ ≤ ∑ j ∈ J R, ∑ d ∈ Icc 1 Q,
        (1 / (d.totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d (j + 1) ψ‖ := by
      apply sum_le_sum
      intro j hj
      apply divisor_sum_le (j + 1) Q (by omega)
        (fun d => (1 / (d.totient : ℝ)) * (1 / ((j + 1).totient : ℝ)) *
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
            (fun ψ => ψ.IsPrimitive), ‖indSum b lo hi d (j + 1) ψ‖)
      intro d
      exact mul_nonneg (by positivity) (sum_nonneg (fun ψ hψ => norm_nonneg _))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      unfold mean
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring

end
end Ls905

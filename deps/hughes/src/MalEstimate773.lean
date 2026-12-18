import MalReindex773
import MalRanges773

namespace MalWork773
open ArcsAL Complex Finset

lemma block_bound (x κ M M1 M2 w A Km : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (hM : 0 < M) (hMx : M ≤ 2*x)
    (hM1 : M ≤ M1) (hM2 : M2 ≤ 2*M) (hx : 1 ≤ x)
    (hU : 2*x^(1/6 : ℝ) ≤ x^(1/5 : ℝ))
    (hMel : ∀ D : ℝ, x^(1/6 : ℝ) ≤ D → D ≤ 2*x → ∀ a b : ℝ,
      D ≤ a → b ≤ 2*D →
      ‖∑ d ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          Km * D * Real.log x^(-A)) :
    ∀ h : ℕ, 0 < h →
      ‖∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) h,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          max Km 0 * (M/(h : ℝ)) * Real.log x^(-A) := by
  intro h hh
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hD : 0 < M/(h : ℝ) := div_pos hM hp
  have hDupper : M/(h : ℝ) ≤ 2*x := (div_le_self hM.le h1).trans hMx
  have hU0 : 0 ≤ x^(1/5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  let a0 : ℝ := max (M1/(h : ℝ)) (x^(1/5 : ℝ))
  let a : ℝ := (⌊a0⌋₊ + 1 : ℕ)
  let b : ℝ := M2/(h : ℝ)
  have ha0 : 0 ≤ a0 := hU0.trans (le_max_right _ _)
  have halt : a0 < a := by simpa only [a, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a0
  have hDa : M/(h : ℝ) ≤ a :=
    (div_le_div_of_nonneg_right hM1 hp.le).trans ((le_max_left _ _).trans halt.le)
  have hb : b ≤ 2*(M/(h : ℝ)) := by
    dsimp [b]
    calc M2/(h : ℝ) ≤ (2*M)/(h : ℝ) := div_le_div_of_nonneg_right hM2 hp.le
         _ = _ := by ring
  have ha : ⌈a⌉₊ = ⌊a0⌋₊+1 := Nat.ceil_natCast _
  by_cases hne : (block M1 M2 (x^(1/5 : ℝ)) h).Nonempty
  · obtain ⟨d, hd⟩ := hne
    have hi := (mem_block M1 M2 (x^(1/5 : ℝ)) h d hh hU0).mp hd
    have hd2 : (d : ℝ) ≤ 2*(M/(h : ℝ)) := by
      calc (d : ℝ) ≤ M2/(h : ℝ) := (le_div_iff₀ hp).mpr (by nlinarith [hi.2.1])
           _ ≤ _ := hb
    have hDlower : x^(1/6 : ℝ) ≤ M/(h : ℝ) := by linarith [hi.2.2]
    have hm := hMel (M/(h : ℝ)) hDlower hDupper a b hDa hb
    have he : Icc ⌈a⌉₊ ⌊b⌋₊ = block M1 M2 (x^(1/5 : ℝ)) h := by rw [ha]; rfl
    rw [he] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Km 0) hD.le) (Real.rpow_nonneg hlog0 _))
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right Km 0) hD.le) (Real.rpow_nonneg hlog0 _)

lemma outer_norm (s0 q : ℕ) (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hs0 : 0 < s0) (hg : ∀ n, ‖g n‖ ≤ 1) : ∀ s : ℕ, 0 < s →
      ‖outerTerm s0 q χ g w s‖ ≤ 1 := by
  intro s hs
  unfold outerTerm
  rw [norm_mul, norm_mul, phase_norm _ (Nat.mul_pos hs0 hs), mul_one]
  simpa using mul_le_mul (hg _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one

lemma assemble_bound (x κ M M1 M2 w A Km : ℝ) (q s0 : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (hM : 0 < M) (hMx : M ≤ 2*x)
    (hx : 0 < x) (hlog : 1+Real.log 4 ≤ Real.log x) (hs0 : 0 < s0)
    (hg : ∀ n, ‖g n‖ ≤ 1)
    (hb : ∀ h : ℕ, 0 < h →
      ‖∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) h,
        innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
          max Km 0 * (M/(h : ℝ)) * Real.log x^(-A)) :
    ‖(M : ℂ)⁻¹ *
      ∑ s ∈ smoothIndices (Real.exp (Real.log x^(1-κ))) ⌊2*M⌋₊ s0,
        outerTerm s0 q χ g w s *
          ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
            innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
      (2*max Km 0) * Real.log x^(1-A)/(s0 : ℝ) := by
  classical
  let S := smoothIndices (Real.exp (Real.log x^(1-κ))) ⌊2*M⌋₊ s0
  have hs0r : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hlog0 : 0 < Real.log x := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hkn : 0 ≤ max Km 0 := le_max_right _ _
  have hpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog0.le _
  have hsum : ∑ s ∈ S, ‖outerTerm s0 q χ g w s *
        ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
          innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ ≤
      (max Km 0 * M * Real.log x^(-A)/(s0 : ℝ)) *
        ∑ s ∈ S, (1/(s : ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    have hsp : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hsr : (0 : ℝ) < s := by exact_mod_cast hsp
    rw [norm_mul]
    calc
      _ ≤ 1 * (max Km 0 * (M/((s0*s : ℕ) : ℝ)) * Real.log x^(-A)) :=
        mul_le_mul (outer_norm s0 q χ g w hs0 hg s hsp) (hb (s0*s) (Nat.mul_pos hs0 hsp))
          (norm_nonneg _) zero_le_one
      _ = _ := by push_cast; field_simp <;> ring
  have hH : ∑ s ∈ S, (1/(s : ℝ)) ≤ 2*Real.log x := by
    calc
      _ ≤ ∑ s ∈ Icc 1 ⌊2*M⌋₊, (1/(s : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro s _ _; positivity
      _ ≤ _ := harmonic_full x M hx hlog hM hMx
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
  calc
    _ ≤ M⁻¹ * ∑ s ∈ S, ‖outerTerm s0 q χ g w s *
          ∑ d ∈ block M1 M2 (x^(1/5 : ℝ)) (s0*s),
            innerTerm (Real.exp (Real.log x^(1-κ))) w q χ d‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM.le)
    _ ≤ M⁻¹ * ((max Km 0 * M * Real.log x^(-A)/(s0 : ℝ)) * (2*Real.log x)) :=
      mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left hH (by positivity))) (by positivity)
    _ = _ := by
      have he : Real.log x^(-A) * Real.log x = Real.log x^(1-A) := by
        calc
          _ = Real.log x^(-A) * Real.log x^(1 : ℝ) := by rw [Real.rpow_one]
          _ = Real.log x^(-A+1) := (Real.rpow_add hlog0 (-A) 1).symm
          _ = _ := by congr 1; ring
      calc
        _ = (2*max Km 0) * (Real.log x^(-A) * Real.log x)/(s0 : ℝ) := by field_simp <;> ring
        _ = _ := by rw [he]

end MalWork773

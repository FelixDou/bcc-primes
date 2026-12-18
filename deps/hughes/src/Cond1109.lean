import Cof2VrB

/-!
# Cond1109: local proof of `Cof2VrB.CondCount` (Cofactor2)

Fresh namespace `Cond1109`. `#prim(r) ≤ #characters mod r = φ(r) ≤ r` gives the first bound;
`#prim(r) τ(r)/φ(r) ≤ τ(r)` and `∑_{r ≤ m} τ(r) = ∑_{d ≤ m} ⌊m/d⌋ ≤ m H_m ≤ m (1 + log m)` give the second.
-/

namespace Cond1109

open Finset

/-- `#prim(n) ≤ #characters mod n = φ(n)` (any `Fintype` and decidability instances). -/
theorem prim_card_le (n : ℕ) [NeZero n] [Fintype (DirichletCharacter ℂ n)]
    [DecidablePred (fun ψ : DirichletCharacter ℂ n => ψ.IsPrimitive)] :
    ((univ : Finset (DirichletCharacter ℂ n)).filter (fun ψ => ψ.IsPrimitive)).card ≤ n.totient := by
  calc ((univ : Finset (DirichletCharacter ℂ n)).filter (fun ψ => ψ.IsPrimitive)).card
      ≤ (univ : Finset (DirichletCharacter ℂ n)).card := Finset.card_filter_le _ _
    _ = Fintype.card (DirichletCharacter ℂ n) := Finset.card_univ
    _ = Nat.card (DirichletCharacter ℂ n) := Nat.card_eq_fintype_card.symm
    _ = n.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n

/-- Shift of the index: `∑_{j < m} f (j+1) = ∑_{0 < r ≤ m} f r`. -/
theorem sum_range_succ_eq_Ioc (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range m, f (j + 1) = ∑ r ∈ Ioc 0 m, f r := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 m 1]
  congr 1

/-- The divisor-count sum: `∑_{0 < r ≤ m} τ(r) = ∑_{0 < d ≤ m} ⌊m/d⌋`. -/
theorem sum_card_divisors (m : ℕ) :
    ∑ r ∈ Ioc 0 m, r.divisors.card = ∑ d ∈ Ioc 0 m, m / d := by
  have h1 : ∀ r ∈ Ioc 0 m, r.divisors.card = ∑ d ∈ r.divisors, 1 := by
    intro r _
    rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Ioc 0 m) (s' := fun d => (Ioc 0 m).filter (fun r => d ∣ r))]
  · apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.card_eq_sum_ones]
    exact Nat.Ioc_filter_dvd_card_eq_div m d
  · intro r d
    simp only [Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hr0, hrm⟩, hdr, -⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdr hr0
      have hdr' : d ≤ r := Nat.le_of_dvd hr0 hdr
      exact ⟨⟨⟨hr0, hrm⟩, hdr⟩, hd0, le_trans hdr' hrm⟩
    · rintro ⟨⟨⟨hr0, hrm⟩, hdr⟩, -, -⟩
      exact ⟨⟨hr0, hrm⟩, hdr, Nat.pos_iff_ne_zero.mp hr0⟩

/-- `∑_{0 < r ≤ m} τ(r) ≤ m (1 + log m)` in `ℝ`. -/
theorem sum_tau_le (m : ℕ) :
    ∑ r ∈ Ioc 0 m, (r.divisors.card : ℝ) ≤ m * (1 + Real.log m) := by
  have h1 : ∑ r ∈ Ioc 0 m, (r.divisors.card : ℝ) = ∑ d ∈ Ioc 0 m, ((m / d : ℕ) : ℝ) := by
    exact_mod_cast sum_card_divisors m
  rw [h1]
  have h2 : ∑ d ∈ Ioc 0 m, ((m / d : ℕ) : ℝ) ≤ ∑ d ∈ Ioc 0 m, (m : ℝ) * (d : ℝ)⁻¹ := by
    apply Finset.sum_le_sum
    intro d _
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  have h3 : ∑ d ∈ Ioc 0 m, (m : ℝ) * (d : ℝ)⁻¹ = (m : ℝ) * (harmonic m : ℝ) := by
    rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
    congr 1
    push_cast
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have h4 : (m : ℝ) * (harmonic m : ℝ) ≤ m * (1 + Real.log m) :=
    mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (Nat.cast_nonneg m)
  linarith

open Classical in
/-- `Cof2VrB.CondCount`, exactly as frozen. -/
theorem condCount : Cof2VrB.CondCount := by
  unfold Cof2VrB.CondCount
  intro R hR
  set m := ⌊R⌋₊ with hm
  have hR0 : 0 ≤ R := by linarith
  have hmR : (m : ℝ) ≤ R := Nat.floor_le hR0
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one]; exact hR)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  constructor
  · calc _ ≤ ∑ j ∈ range m, (m : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : j + 1 ≤ m := Finset.mem_range.mp hj
          have h1 := prim_card_le (j + 1)
          have h2 : (j + 1).totient ≤ j + 1 := Nat.totient_le (j + 1)
          exact_mod_cast le_trans h1 (le_trans h2 hj')
      _ = (m : ℝ) * m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ R ^ 2 := by nlinarith
  · have hterm : ∀ j ∈ range m,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) *
          (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) ≤ ((j + 1).divisors.card : ℝ) := by
      intro j _
      have hphi : (0 : ℝ) < ((j + 1).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos j)
      have hP : ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter
          (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) ≤ ((j + 1).totient : ℝ) := by
        exact_mod_cast prim_card_le (j + 1)
      calc _ ≤ ((j + 1).totient : ℝ) * (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) :=
            mul_le_mul_of_nonneg_right hP (div_nonneg (Nat.cast_nonneg _) hphi.le)
        _ = ((j + 1).divisors.card : ℝ) := mul_div_cancel₀ _ hphi.ne'
    have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1'
    have hlog : Real.log m ≤ Real.log R := Real.log_le_log (by linarith) hmR
    calc _ ≤ ∑ j ∈ range m, ((j + 1).divisors.card : ℝ) := Finset.sum_le_sum hterm
      _ = ∑ r ∈ Ioc 0 m, (r.divisors.card : ℝ) :=
          sum_range_succ_eq_Ioc m (fun r => (r.divisors.card : ℝ))
      _ ≤ m * (1 + Real.log m) := sum_tau_le m
      _ ≤ R * (1 + Real.log R) := by
          have e1 : 0 ≤ (R - m) * (1 + Real.log m) := mul_nonneg (by linarith) (by linarith)
          have e2 : 0 ≤ R * (Real.log R - Real.log m) := mul_nonneg hR0 (by linarith)
          nlinarith

end Cond1109

import ArcL2Plan

open Finset

namespace ArcsALTau766

/-- Counting step: `∑_{n ≤ N} τ(n)^2 = ∑_{d,e ≤ N} ⌊N / lcm(d,e)⌋`. -/
theorem countPairs766 (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, N / Nat.lcm d e := by
  have h1 : ∀ n ∈ Icc 1 N, (n.divisors.card) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (if d ∣ n ∧ e ∣ n then 1 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hdiv : n.divisors = (Icc 1 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn.2⟩, hd⟩
      · rintro ⟨-, hd⟩
        exact ⟨hd, by omega⟩
    rw [hdiv, sq, Finset.card_eq_sum_ones, Finset.sum_mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_filter]
    by_cases hd : d ∣ n
    · simp only [hd, ite_true, true_and, mul_one]
    · simp [hd]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  have hI : Icc 1 N = Ioc 0 N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI, ← Nat.Ioc_filter_dvd_card_eq_div N (Nat.lcm d e)]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact Nat.lcm_dvd_iff.symm

/-- `∑_{d,e ≤ N} 1/lcm(d,e) ≤ (H_N)^3`, by the injection `(d,e) ↦ (g, d/g, e/g)`, `g = gcd(d,e)`. -/
theorem reciprocalLcm766 (N : ℕ) :
    ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) ≤ ((harmonic N : ℚ) : ℝ) ^ 3 := by
  have hH : ((harmonic N : ℚ) : ℝ) = ∑ i ∈ Icc 1 N, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  set g : ℕ × ℕ × ℕ → ℝ := fun x => (1 : ℝ) / ((x.1 : ℝ) * (x.2.1 : ℝ) * (x.2.2 : ℝ)) with hg
  have hcube : ((harmonic N : ℚ) : ℝ) ^ 3 = ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := by
    rw [hH, Finset.sum_product, pow_three, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [hg]
    ring
  set φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
    with hφ
  have hinj : Set.InjOn φ ↑(Icc 1 N ×ˢ Icc 1 N) := by
    rintro ⟨d, e⟩ _ ⟨d', e'⟩ _ h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨hg1, hd, he⟩ := h
    have h1 : d = d' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_left d' e'),
        hd, hg1]
    have h2 : e = e' := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right d e), ← Nat.div_mul_cancel (Nat.gcd_dvd_right d' e'),
        he, hg1]
    rw [h1, h2]
  have hval : ∀ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) = g (φ p) := by
    rintro ⟨d, e⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hlcm : Nat.lcm d e = Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e) := by
      have hm := Nat.gcd_mul_lcm d e
      have hd : d = Nat.gcd d e * (d / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
      have he : e = Nat.gcd d e * (e / Nat.gcd d e) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
      apply Nat.eq_of_mul_eq_mul_left hgpos
      calc Nat.gcd d e * Nat.lcm d e = d * e := hm
        _ = (Nat.gcd d e * (d / Nat.gcd d e)) * (Nat.gcd d e * (e / Nat.gcd d e)) := by
          rw [← hd, ← he]
        _ = Nat.gcd d e * (Nat.gcd d e * (d / Nat.gcd d e) * (e / Nat.gcd d e)) := by ring
    simp only [hg, hφ]
    rw [hlcm]
    push_cast
    ring
  have hsub : (Icc 1 N ×ˢ Icc 1 N).image φ ⊆ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨d, e⟩, hp, rfl⟩ := hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
    have hgd : Nat.gcd d e ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)
    have hge : Nat.gcd d e ≤ e := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)
    simp only [hφ, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hgpos, by omega⟩, ⟨Nat.div_pos hgd hgpos, (Nat.div_le_self _ _).trans hp.1.2⟩,
      ⟨Nat.div_pos hge hgpos, (Nat.div_le_self _ _).trans hp.2.2⟩⟩
  have hnonneg : ∀ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), x ∉ (Icc 1 N ×ˢ Icc 1 N).image φ → 0 ≤ g x := by
    intro x _ _
    simp only [hg]
    positivity
  rw [← Finset.sum_product' (f := fun d e => (1 : ℝ) / (Nat.lcm d e : ℝ))]
  calc ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ)
      = ∑ p ∈ Icc 1 N ×ˢ Icc 1 N, g (φ p) := Finset.sum_congr rfl hval
    _ = ∑ x ∈ (Icc 1 N ×ˢ Icc 1 N).image φ, g x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), g x := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ = ((harmonic N : ℚ) : ℝ) ^ 3 := hcube.symm

/-- Tau2 with the constant 1: for every real `T ≥ 1`, `∑_{n ≤ T} τ(n)^2 ≤ T (1 + log T)^3`. -/
theorem bound766 (T : ℝ) (hT : 1 ≤ T) :
    ∑ n ∈ Icc 1 ⌊T⌋₊, ((n.divisors.card : ℝ)) ^ 2 ≤ T * (1 + Real.log T) ^ 3 := by
  set N := ⌊T⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff T |>.mpr hT
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hc : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ)) ^ 2 =
      ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (countPairs766 N)
    push_cast at this
    exact this
  have hHnn : (0 : ℝ) ≤ ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hHle : ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log T := by
    calc ((harmonic N : ℚ) : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log T := by
        gcongr
  rw [hc]
  calc ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, ((N / Nat.lcm d e : ℕ) : ℝ)
      ≤ ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by
        apply Finset.sum_le_sum; intro d _; apply Finset.sum_le_sum; intro e _
        calc ((N / Nat.lcm d e : ℕ) : ℝ) ≤ (N : ℝ) / (Nat.lcm d e : ℝ) := Nat.cast_div_le
          _ ≤ T / (Nat.lcm d e : ℝ) := by gcongr
          _ = T * ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by ring
    _ = T * ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, (1 : ℝ) / (Nat.lcm d e : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    _ ≤ T * ((harmonic N : ℚ) : ℝ) ^ 3 := by
        gcongr
        exact reciprocalLcm766 N
    _ ≤ T * (1 + Real.log T) ^ 3 := by
        gcongr

/-- The frozen statement `ArcsALPlan.Tau2`. -/
theorem tau2_766 : ArcsALPlan.Tau2 := fun T hT => by
  have h := bound766 T hT
  simpa using h

end ArcsALTau766

import ArcL2Plan

namespace CoefProof771

open Finset ArcsMV ArcsAL

set_option maxHeartbeats 800000

/-- Regroup a supported rectangle by the product of its positive indices. -/
theorem regroup771 (A B K : ℕ) (hAB : A * B ≤ K) (h : ℕ → ℕ → ℂ)
    (hs : ∀ m k, h m k ≠ 0 → m ≤ A ∧ k ≤ B) :
    (∑ m ∈ Icc 1 A, ∑ k ∈ Icc 1 B, h m k) =
      ∑ n ∈ Icc 1 K, ∑ m ∈ n.divisors, h m (n / m) := by
  classical
  symm
  simp_rw [← Nat.sum_divisorsAntidiagonal h]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  apply Finset.sum_bij_ne_zero (fun a _ _ => a.2)
  · intro a ha hz
    obtain ⟨han, hap⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hmul, hnz⟩ := Nat.mem_divisorsAntidiagonal.mp hap
    have hp : a.2.1 ≠ 0 ∧ a.2.2 ≠ 0 := mul_ne_zero_iff.mp (hmul.symm ▸ hnz)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hs _ _ hz).1⟩,
      Finset.mem_Icc.mpr ⟨by omega, (hs _ _ hz).2⟩⟩
  · intro a ha hza b hb hzb hab
    obtain ⟨_, hap⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_, hbp⟩ := Finset.mem_sigma.mp hb
    have he : a.1 = b.1 := by
      calc
        a.1 = a.2.1 * a.2.2 := (Nat.mem_divisorsAntidiagonal.mp hap).1.symm
        _ = b.2.1 * b.2.2 := by rw [hab]
        _ = b.1 := (Nat.mem_divisorsAntidiagonal.mp hbp).1
    exact Sigma.ext he (by simpa using hab)
  · intro b hb hz
    obtain ⟨hm, hk⟩ := Finset.mem_product.mp hb
    obtain ⟨hmpos, hmA⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hkpos, hkB⟩ := Finset.mem_Icc.mp hk
    have hp : b.1 * b.2 ≠ 0 := mul_ne_zero (by omega) (by omega)
    refine ⟨⟨b.1 * b.2, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hz, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hp, (Nat.mul_le_mul hmA hkB).trans hAB⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hp⟩
  · intro a ha hz
    rfl

/-- The exact Dirichlet-polynomial product for finitely supported coefficients. -/
theorem polyProduct771 (A B K : ℕ) (hAB : A * B ≤ K) (f g : ℕ → ℂ)
    (hf : ∀ m, f m ≠ 0 → m ≤ A) (hg : ∀ k, g k ≠ 0 → k ≤ B) (t : ℝ) :
    dpoly A f t * dpoly B g t =
      dpoly K (fun n => ∑ m ∈ n.divisors, f m * g (n / m)) t := by
  classical
  unfold dpoly
  rw [Finset.sum_mul_sum]
  calc
    _ = ∑ m ∈ Icc 1 A, ∑ k ∈ Icc 1 B,
        (f m * g k) * ((m * k : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      apply Finset.sum_congr rfl
      intro m hm
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    _ = ∑ n ∈ Icc 1 K, ∑ m ∈ n.divisors,
        (f m * g (n / m)) * ((m * (n / m) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      apply regroup771 A B K hAB
      intro m k hmk
      have hfg : f m * g k ≠ 0 := (mul_ne_zero_iff.mp hmk).1
      exact ⟨hf m (mul_ne_zero_iff.mp hfg).1, hg k (mul_ne_zero_iff.mp hfg).2⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]

/-- Divide the s-divisible divisors of n by s; this gives an injection. -/
theorem cardDivisible771 (n s : ℕ) (hs : 0 < s) (hsn : s ∣ n) :
    (n.divisors.filter (fun m => s ∣ m)).card ≤ (n / s).divisors.card := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  apply Finset.card_le_card_of_injOn (fun m => m / s)
  · intro m hm
    obtain ⟨hmd, hsm⟩ := Finset.mem_filter.mp hm
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hsm (Nat.dvd_of_mem_divisors hmd),
      (Nat.div_ne_zero_iff_of_dvd hsn).mpr ⟨hn, hs.ne'⟩⟩
  · intro m hm k hk hmk
    change m / s = k / s at hmk
    have hsm := (Finset.mem_filter.mp hm).2
    have hsk := (Finset.mem_filter.mp hk).2
    calc
      m = (m / s) * s := (Nat.div_mul_cancel hsm).symm
      _ = (k / s) * s := by rw [hmk]
      _ = k := Nat.div_mul_cancel hsk

/-- The unnormalized convolution bound; no support conditions are needed. -/
theorem normConvolution771 (R : ℝ) (hR : 0 ≤ R) (q s n : ℕ) (hs : 0 < s)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
    (hα : ∀ m : ℤ, ‖α m‖ ≤ 1) (hβ : ∀ k : ℤ, ‖β k‖ ≤ R) :
    ‖∑ m ∈ n.divisors,
      if s ∣ m ∧ Nat.Coprime (m / s) q then
        α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
      else 0‖ ≤ if s ∣ n then R * ((n / s).divisors.card : ℝ) else 0 := by
  classical
  by_cases hsn : s ∣ n
  · rw [ite_eq_left hsn]
    calc
      _ ≤ ∑ m ∈ n.divisors, ‖if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
          else 0‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ n.divisors, if s ∣ m then R else 0 := by
        apply Finset.sum_le_sum
        intro m hm
        by_cases hsm : s ∣ m
        · rw [ite_eq_left hsm]
          by_cases hcop : Nat.Coprime (m / s) q
          · rw [ite_eq_left ⟨hsm, hcop⟩]
            simp only [norm_mul]
            calc
              _ ≤ 1 * 1 * R * 1 := by
                gcongr
                · exact hα _
                · exact χm.norm_le_one _
                · exact hβ _
                · exact χk.norm_le_one _
              _ = R := by ring
          · simp [hcop, hR]
        · simp [hsm]
      _ = ((n.divisors.filter (fun m => s ∣ m)).card : ℝ) * R := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ((n / s).divisors.card : ℝ) * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cardDivisible771 n s hs hsn) hR
      _ = R * ((n / s).divisors.card : ℝ) := mul_comm _ _
  · rw [ite_eq_right hsn]
    have hz : (∑ m ∈ n.divisors,
        if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hsm : ¬s ∣ m := fun h => hsn (h.trans (Nat.dvd_of_mem_divisors hm))
      simp [hsm]
    rw [hz, norm_zero]

/-- Exact proof of the module's unchanged frozen coefficient statement. -/
theorem coefBound771 : ArcsALPlan.CoefBound := by
  classical
  intro C x M N hC hx hM hN q s χm χk α β hs hαs hα hβs hβ
  let f : ℕ → ℂ := fun m =>
    if s ∣ m ∧ Nat.Coprime (m / s) q then α (m : ℤ) * χm (m / s : ℕ) else 0
  let g : ℕ → ℂ := fun k => β (k : ℤ) * χk k
  have hf : ∀ m, f m ≠ 0 → m ≤ ⌊2 * M⌋₊ := by
    intro m hm
    have ham : α (m : ℤ) ≠ 0 := by
      intro hz
      simp [f, hz] at hm
    exact Nat.le_floor (by simpa using (hαs (m : ℤ) ham).2)
  have hg : ∀ k, g k ≠ 0 → k ≤ ⌊2 * N⌋₊ := by
    intro k hk
    have hbk : β (k : ℤ) ≠ 0 := by
      intro hz
      simp [g, hz] at hk
    exact Nat.le_floor (by simpa using (hβs (k : ℤ) hbk).2)
  have hAB : ⌊2 * M⌋₊ * ⌊2 * N⌋₊ ≤ ⌊4 * (M * N)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      (⌊2 * M⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) ≤ (2 * M) * (2 * N) :=
        mul_le_mul (Nat.floor_le (by positivity : 0 ≤ 2 * M))
          (Nat.floor_le (by positivity : 0 ≤ 2 * N)) (by positivity) (by positivity)
      _ = 4 * (M * N) := by ring
  have hfg (m k : ℕ) : f m * g k =
      if s ∣ m ∧ Nat.Coprime (m / s) q then
        α (m : ℤ) * χm (m / s : ℕ) * β (k : ℤ) * χk k else 0 := by
    dsimp [f, g]
    split_ifs <;> ring
  have hconv (n : ℕ) : (∑ m ∈ n.divisors, f m * g (n / m)) =
      ∑ m ∈ n.divisors,
        if s ∣ m ∧ Nat.Coprime (m / s) q then
          α (m : ℤ) * χm (m / s : ℕ) * β ((n / m : ℕ) : ℤ) * χk (n / m : ℕ)
        else 0 := by
    apply Finset.sum_congr rfl
    intro m hm
    exact hfg m (n / m)
  constructor
  · intro t
    change ((M : ℂ)⁻¹ * dpoly ⌊2 * M⌋₊ f t) *
      ((N : ℂ)⁻¹ * dpoly ⌊2 * N⌋₊ g t) = _
    calc
      _ = ((M * N : ℝ) : ℂ)⁻¹ *
          (dpoly ⌊2 * M⌋₊ f t * dpoly ⌊2 * N⌋₊ g t) := by
        push_cast
        rw [mul_inv]
        ring
      _ = ((M * N : ℝ) : ℂ)⁻¹ *
          dpoly ⌊4 * (M * N)⌋₊ (fun n => ∑ m ∈ n.divisors, f m * g (n / m)) t := by
        rw [polyProduct771 _ _ _ hAB f g hf hg t]
      _ = _ := by
        simp only [dpoly, Finset.mul_sum, ← mul_assoc, hconv]
  · intro n
    change ‖((M * N : ℝ) : ℂ)⁻¹ * _‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hM hN)]
    have hb := normConvolution771 (Real.log x ^ C) (le_trans (norm_nonneg (β 0)) (hβ 0)) q s n
      (by omega) χm χk α β hα hβ
    by_cases hsn : s ∣ n
    · rw [ite_eq_left hsn] at hb ⊢
      calc
        _ ≤ (M * N)⁻¹ * (Real.log x ^ C * ((n / s).divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hsn] at hb ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hb


end CoefProof771

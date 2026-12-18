import CharacterBounds907
import DivisorMoment907

namespace Conductor907
open Classical Finset TypeI TypeIPlan Dirty
noncomputable section

theorem reciprocal_le (y : ℕ) (hy : 1 ≤ y) :
    (1 : ℝ) / y ≤ (y.divisors.card : ℝ) / y.totient := by
  have hp : 0 < (y.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < y)
  have hyR : 0 < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hd : 1 ≤ y.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hdR : (1 : ℝ) ≤ y.divisors.card := by exact_mod_cast hd
  have ht : (y.totient : ℝ) ≤ y := by exact_mod_cast Nat.totient_le y
  apply (div_le_div_iff₀ hyR hp).mpr
  nlinarith

theorem moment_from_pointwise (k Q : ℕ) (B : ℝ) (hB : 0 ≤ B) (b : ℕ → ℝ)
    (hb : ∀ j ∈ range Q, b j ≤ B * (j + 1).divisors.card / (j + 1).totient) :
    ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 * b j ≤
      B * (1 + Real.log (Q : ℝ)) ^ (2 ^ (3 * k + 2)) := by
  calc
    _ ≤ ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 *
        (B * (j + 1).divisors.card / (j + 1).totient) := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hb j hj) (by positivity)
    _ = B * ∑ j ∈ range Q, (tau k (j + 1) : ℝ) ^ 3 *
        (j + 1).divisors.card / (j + 1).totient := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_divisor_sum k Q) hB

theorem log_floor_bound (x : ℝ) (hx : 2 ≤ x) (hlog : 1 ≤ Real.log x) :
    0 ≤ 1 + Real.log (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ∧
      1 + Real.log (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ≤ 2 * Real.log x := by
  have hx1 : 1 ≤ x := by linarith
  have hpow : 1 ≤ x ^ (9 / 20 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 1 ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := (Nat.one_le_floor_iff _).mpr hpow
  have hQR : (1 : ℝ) ≤ (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hQ
  have hQx : (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ≤ x :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hL : Real.log (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) hQx
  have hL0 := Real.log_nonneg hQR
  constructor <;> linarith

theorem interval_subset (x cA : ℝ) (lo hi : ℕ) (hlo : 1 ≤ lo)
    (hhi : (hi : ℝ) ≤ cA * x) : Icc lo hi ⊆ Icc 1 ⌊cA * x⌋₊ := by
  intro N hN
  rcases mem_Icc.mp hN with ⟨hNl, hNh⟩
  refine mem_Icc.mpr ⟨hlo.trans hNl, ?_⟩
  exact Nat.le_floor (le_trans (by exact_mod_cast hNh) hhi)

theorem main (h26 : TypeIPlan.ProgressionEstimate) : TypeIPlan.ConductorMoments := by
  intro k hk
  let d : ℕ := 2 ^ (3 * k + 2)
  refine ⟨(d : ℝ), Nat.cast_nonneg _, ?_⟩
  intro K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  obtain ⟨CP, xP, hCP, hxP2, hP⟩ := h26 K0 θ cA v1 ν hK0 hθ0 hθ1 hcA hν
  refine ⟨2 * CP * (2 : ℝ) ^ d, max xP (Real.exp 1), by positivity,
    hxP2.trans (le_max_left _ _), ?_⟩
  intro x hx X hK f ξ γ lo hi hBands hv hξ hγ hlo hhi
  have hxxP : xP ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := hxP2.trans hxxP
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxexp : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hlog : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hpow : 1 ≤ x ^ (9 / 20 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hs := interval_subset x cA lo hi hlo hhi
  have htotal : ∑ N ∈ Icc lo hi, ‖Fb X ξ γ N‖ ≤ CP * x := by
    have h := hP x hxxP X hK f ξ γ 1 hBands hv (Or.inl (by simp)) hξ hγ (by omega)
      (by simpa using hpow)
    simp only [Nat.cast_one, Int.modEq_one, filter_true, div_one] at h
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans h
  have hap (j : ℕ) (hj : j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊)
      (hcop : Nat.Coprime (j + 1) ν.natAbs) :
      ‖∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((j + 1 : ℕ) : ℤ)]),
        Fb X ξ γ N‖ ≤ CP * x / (j + 1) := by
    have hjle : (j + 1 : ℕ) ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := Nat.succ_le_of_lt (mem_range.mp hj)
    have hyle : ((j + 1 : ℕ) : ℝ) ≤ x ^ (9 / 20 : ℝ) :=
      (by exact_mod_cast hjle : ((j + 1 : ℕ) : ℝ) ≤ (⌊x ^ (9 / 20 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hp := hP x hxxP X hK f ξ γ (j + 1) hBands hv (Or.inl hcop) hξ hγ
      (by omega) hyle
    have hs' := filter_subset_filter (p := fun N : ℕ => (N : ℤ) ≡ ν [ZMOD ((j + 1 : ℕ) : ℤ)]) hs
    exact (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg hs'
      (fun _ _ _ => norm_nonneg _)).trans (by simpa only [Nat.cast_add, Nat.cast_one] using hp))
  have hfinish (R : ℝ) (hR : 1 ≤ R) (b : ℕ → ℝ)
      (hb : ∀ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊,
        b j ≤ (2 * (CP * x) * R) * (j + 1).divisors.card / (j + 1).totient) :
      ∑ j ∈ range ⌊x ^ (9 / 20 : ℝ)⌋₊, (tau k (j + 1) : ℝ) ^ 3 * b j ≤
        (2 * CP * (2 : ℝ) ^ d) * x * R * Real.log x ^ (d : ℝ) := by
    have hB : 0 ≤ 2 * (CP * x) * R := by positivity
    have hbnd := moment_from_pointwise k _ _ hB b hb
    have hlogb := log_floor_bound x hx2 hlog
    have hp := pow_le_pow_left₀ hlogb.1 hlogb.2 d
    have hp' := mul_le_mul_of_nonneg_left hp hB
    refine hbnd.trans (hp'.trans_eq ?_)
    rw [mul_pow, Real.rpow_natCast]
    ring
  constructor
  · intro R hR
    apply hfinish R hR (fun j => ‖chunk X R ν ξ γ lo hi j‖)
    intro j _
    exact chunk_pointwise X R (CP * x) ν ξ γ lo hi j (by linarith) (by positivity) htotal
  · intro T hT
    apply hfinish T hT (fun j => ‖tail X T ν ξ γ lo hi j‖)
    intro j hj
    have ht := tail_pointwise X T (CP * x) (CP * x / (j + 1)) ν ξ γ lo hi j
      (by linarith) (by positivity) (by positivity) htotal (hap j hj)
    refine ht.trans ?_
    have hr := reciprocal_le (j + 1) (by omega)
    have hy : (0 : ℝ) ≤ (j + 1).divisors.card / (j + 1).totient := by positivity
    have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ CP * x by positivity)
    have h2 := mul_le_mul_of_nonneg_left hT (mul_nonneg (show 0 ≤ CP * x by positivity) hy)
    simp only [Nat.cast_add, Nat.cast_one] at h1
    have hsmall : CP * x / (j + 1) ≤ CP * x * T * (j + 1).divisors.card / (j + 1).totient := by
      calc
        CP * x / (j + 1) = CP * x * (1 / (j + 1)) := by ring
        _ ≤ CP * x * ((j + 1).divisors.card / (j + 1).totient) := h1
        _ ≤ CP * x * ((j + 1).divisors.card / (j + 1).totient) * T := by simpa using h2
        _ = _ := by ring
    calc
      CP * x / (j + 1) + CP * x * T * (j + 1).divisors.card / (j + 1).totient
          ≤ 2 * (CP * x * T * (j + 1).divisors.card / (j + 1).totient) := by
        linarith [hsmall]
      _ = _ := by ring

end
end Conductor907

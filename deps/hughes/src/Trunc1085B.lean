import Cof2PlanB

/-!
# unit, part B: elementary analytic lemmas (p-series, prime products, Rankin, divisor count).
-/

namespace Trunc1085

open Finset

/-- `b m^{-(1+b)} ≤ (m-1)^{-b} - m^{-b}` for `m ≥ 2`, `b > 0`. -/
theorem step_ineq {b m : ℝ} (hb : 0 < b) (hm : 2 ≤ m) :
    b * m ^ (-(1 + b)) ≤ (m - 1) ^ (-b) - m ^ (-b) := by
  have hm0 : 0 < m := by linarith
  have ht : 0 < 1 - 1 / m := by
    rw [sub_pos, div_lt_one hm0]; linarith
  have h1 : (m - 1) ^ (-b) = m ^ (-b) * (1 - 1 / m) ^ (-b) := by
    rw [← Real.mul_rpow hm0.le ht.le]
    congr 1
    field_simp
  have hlog : Real.log (1 - 1 / m) ≤ -(1 / m) := by
    have := Real.log_le_sub_one_of_pos ht
    linarith
  have h2 : 1 + b / m ≤ (1 - 1 / m) ^ (-b) := by
    rw [Real.rpow_def_of_pos ht]
    calc 1 + b / m ≤ Real.exp (b / m) := by linarith [Real.add_one_le_exp (b / m)]
      _ ≤ Real.exp (Real.log (1 - 1 / m) * (-b)) := by
        apply Real.exp_le_exp.2
        have : b / m = (-(1 / m)) * (-b) := by ring
        rw [this]
        exact mul_le_mul_of_nonpos_right hlog (by linarith)
  have h3 : m ^ (-(1 + b)) = m ^ (-b) / m := by
    rw [show -(1 + b) = -b - 1 by ring, Real.rpow_sub_one hm0.ne']
  have hpos : 0 < m ^ (-b) := Real.rpow_pos_of_pos hm0 _
  rw [h1, h3, show b * (m ^ (-b) / m) = m ^ (-b) * (b / m) by ring,
    show m ^ (-b) * (1 - 1 / m) ^ (-b) - m ^ (-b) = m ^ (-b) * ((1 - 1 / m) ^ (-b) - 1) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hpos.le

/-- `∑_{m=1}^{M} m^{-(1+b)} ≤ 1 + 1/b - M^{-b}/b` for `M ≥ 1`. -/
theorem pseries_aux {b : ℝ} (hb : 0 < b) (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 + b)) ≤ 1 + 1 / b - (M : ℝ) ^ (-b) / b := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hs := step_ineq hb (m := ((M + 1 : ℕ) : ℝ)) (by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast; linarith)
    have hc : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by push_cast; ring
    rw [hc] at hs
    have : ((M + 1 : ℕ) : ℝ) ^ (-(1 + b)) ≤ ((M : ℝ) ^ (-b) - ((M + 1 : ℕ) : ℝ) ^ (-b)) / b := by
      rw [le_div_iff₀ hb]; linarith
    calc ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 + b)) + ((M + 1 : ℕ) : ℝ) ^ (-(1 + b))
        ≤ (1 + 1 / b - (M : ℝ) ^ (-b) / b) + ((M : ℝ) ^ (-b) - ((M + 1 : ℕ) : ℝ) ^ (-b)) / b :=
          add_le_add ih this
      _ = 1 + 1 / b - ((M + 1 : ℕ) : ℝ) ^ (-b) / b := by ring

theorem pseries {b : ℝ} (hb : 0 < b) (M : ℕ) :
    ∑ m ∈ Icc 1 M, (m : ℝ) ^ (-(1 + b)) ≤ 1 + 1 / b := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  · have := pseries_aux hb M hM
    have : 0 ≤ (M : ℝ) ^ (-b) / b := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hb.le
    linarith

/-- `∏_{p ∈ P} (1 + p^{-(1+b)}) ≤ 1 + 1/b` for a finite set of primes. -/
theorem prod_one_add_rpow_le {b : ℝ} (hb : 0 < b) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 + (p : ℝ) ^ (-(1 + b))) ≤ 1 + 1 / b := by
  classical
  rw [Finset.prod_one_add]
  have h1 : ∀ T ∈ P.powerset, ∏ p ∈ T, (p : ℝ) ^ (-(1 + b)) = ((∏ p ∈ T, p : ℕ) : ℝ) ^ (-(1 + b)) := by
    intro T _
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  rw [Finset.sum_congr rfl h1]
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
    intro S hS T hT h
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_powerset.1 hS hp)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hP p (Finset.mem_powerset.1 hT hp)
    rw [← Nat.primeFactors_prod hS', ← Nat.primeFactors_prod hT']
    exact congrArg Nat.primeFactors h
  rw [← Finset.sum_image (f := fun m : ℕ => (m : ℝ) ^ (-(1 + b))) hinj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (pseries hb (∏ p ∈ P, p))
  · intro m hm
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hm
    have hTP := Finset.mem_powerset.1 hT
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p hp => (hP p (hTP hp)).ne_zero)
    · exact Finset.prod_le_prod_of_subset_of_one_le' hTP (fun p hp _ => (hP p hp).one_lt.le)
  · intro m _ _
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The primes `≤ y`, as in `Rough.cZ`. -/
noncomputable def Pr (y : ℝ) : Finset ℕ := (Icc 1 ⌊y⌋₊).filter Nat.Prime

theorem mem_Pr {y : ℝ} {p : ℕ} : p ∈ Pr y ↔ p.Prime ∧ (p : ℝ) ≤ y := by
  unfold Pr
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    refine ⟨hp, ?_⟩
    have hy : 0 ≤ y := by
      by_contra hneg
      rw [Nat.floor_of_nonpos (by linarith)] at h
      exact absurd h (by have := hp.two_le; omega)
    exact (Nat.le_floor_iff hy).1 h
  · rintro ⟨hp, h⟩
    have hy : 0 ≤ y := le_trans (Nat.cast_nonneg _) h
    exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff hy).2 h⟩, hp⟩

/-- `∏_{p ≤ y} (1 + c/p) ≤ (1 + log y)^n` for `y ≥ 2`, `c ≥ 0`, `c e ≤ n`. -/
theorem prod_one_add_div_le {y c : ℝ} (hy : 2 ≤ y) (hc : 0 ≤ c) (n : ℕ)
    (hn : c * Real.exp 1 ≤ n) :
    ∏ p ∈ Pr y, (1 + c / p) ≤ (1 + Real.log y) ^ n := by
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set b := 1 / Real.log y with hbdef
  have hb : 0 < b := by positivity
  have hstep : ∀ p ∈ Pr y, 1 + c / p ≤ (1 + (p : ℝ) ^ (-(1 + b))) ^ n := by
    intro p hp
    obtain ⟨hpr, hpy⟩ := mem_Pr.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hpow : Real.exp (-1) / p ≤ (p : ℝ) ^ (-(1 + b)) := by
      rw [show -(1 + b) = -b - 1 by ring, Real.rpow_sub_one hp0.ne']
      apply div_le_div_of_nonneg_right _ hp0.le
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.2
      have hlp : Real.log p ≤ Real.log y := Real.log_le_log hp0 hpy
      have : Real.log p * b ≤ 1 := by
        rw [hbdef, mul_one_div, div_le_one hly]; exact hlp
      linarith
    have h1 : c / p ≤ n * (p : ℝ) ^ (-(1 + b)) := by
      calc c / p = (c * Real.exp 1) * (Real.exp (-1) / p) := by
            rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add]; simp [div_eq_mul_inv]
        _ ≤ n * (p : ℝ) ^ (-(1 + b)) :=
            mul_le_mul hn hpow (by positivity) (Nat.cast_nonneg _)
    have h2 := one_add_mul_le_pow (a := (p : ℝ) ^ (-(1 + b)))
      (by have := Real.rpow_nonneg hp0.le (-(1 + b)); linarith) n
    linarith
  calc ∏ p ∈ Pr y, (1 + c / p) ≤ ∏ p ∈ Pr y, (1 + (p : ℝ) ^ (-(1 + b))) ^ n :=
        Finset.prod_le_prod₀ (fun p hp => by
          have : (0 : ℝ) < p := by exact_mod_cast (mem_Pr.1 hp).1.pos
          positivity) hstep
    _ = (∏ p ∈ Pr y, (1 + (p : ℝ) ^ (-(1 + b)))) ^ n := Finset.prod_pow _ _ _
    _ ≤ (1 + 1 / b) ^ n := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg fun p hp => by positivity)
        exact prod_one_add_rpow_le hb _ (fun p hp => (mem_Pr.1 hp).1)
    _ = (1 + Real.log y) ^ n := by rw [hbdef, one_div_one_div]

/-- `c(w) ≤ (1 + log w)^6` for `w ≥ 2`. -/
theorem cZ_le {w : ℝ} (hw : 2 ≤ w) : Rough.cZ w ≤ (1 + Real.log w) ^ 6 := by
  have h := prod_one_add_div_le hw (c := 2) (by norm_num) 6 (by
    have := Real.exp_one_lt_d9; push_cast; nlinarith)
  refine le_trans ?_ h
  unfold Rough.cZ Pr
  apply Finset.prod_le_prod₀
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    apply div_nonneg <;> linarith
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    rw [div_le_iff₀ (by linarith)]
    have h2p : 2 / (p : ℝ) * p = 2 := by field_simp
    nlinarith

end Trunc1085

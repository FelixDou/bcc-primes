import MellinReindex721
import MellinTrivial721
import MellinDecay721

namespace MellinWork721
open Finset Complex Filter
set_option maxHeartbeats 1000000

theorem assembly : ArcsMSPlan.Assembly := by
  classical
  intro hshort hharm hfactor hrankin δ B C κ A hδ hB hC hκ hκ1 hA
  obtain ⟨K, xs, hs⟩ := hshort δ B C (A + 1) hδ hB hC (by linarith)
  obtain ⟨J, c, xr, hc, hr⟩ := hrankin κ δ hκ hκ1 hδ
  let P := max K 0
  let Q := max J 0
  have hP : 0 ≤ P := le_max_right _ _
  have hQ : 0 ≤ Q := le_max_right _ _
  obtain ⟨xe, he⟩ := eventually_atTop.mp (eventual_rankin_decay κ c A (2 * Q) hκ hc)
  refine ⟨2 * P + 1, max xs (max xr (max xe 3)), ?_⟩
  intro x hx D hDlo hDhi a b ha hb q χ hq hqB t ht
  have hx3 : 3 ≤ x := (le_max_right xe 3).trans
    ((le_max_right xr (max xe 3)).trans ((le_max_right xs _).trans hx))
  have hxpos : 0 < x := by linarith
  have hD : 0 < D := (Real.rpow_pos_of_pos hxpos δ).trans_le hDlo
  have hapos : 0 < a := hD.trans_le ha
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hsave : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlog.le _
  have hfinal : 0 ≤ (2 * P + 1) * D * Real.log x ^ (-A) := by positivity
  by_cases hb0 : 0 ≤ b
  swap
  · have hceil : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr hapos
    rw [Nat.floor_of_nonpos (le_of_not_ge hb0), Icc_eq_empty_of_lt hceil, sum_empty, norm_zero]
    exact hfinal
  let Z := Real.exp (Real.log x ^ (1 - κ))
  let U : Finset ℕ := (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z)
  let S : Finset ℕ := U.filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt D)
  let T : Finset ℕ := U.filter (fun u : ℕ => ¬ (u : ℝ) ≤ Real.sqrt D)
  let inner : ℕ → ℂ := fun u =>
    ∑ k ∈ Icc ⌈a / (u : ℝ)⌉₊ ⌊b / (u : ℝ)⌋₊,
      ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ ((t : ℂ) * I)
  have hupos : ∀ u ∈ U, 0 < u := fun u hu => (mem_Icc.mp (mem_filter.mp hu).1).1
  have hsmall : ∀ u ∈ S, ‖inner u‖ ≤ P * D * Real.log x ^ (-(A + 1)) * (1 / (u : ℝ)) := by
    intro u hu
    obtain ⟨huU, husqrt⟩ := mem_filter.mp hu
    have hu0 : 0 < u := hupos u huU
    have huR : (0 : ℝ) < u := Nat.cast_pos.mpr hu0
    have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu0
    have hlow : x ^ (δ / 2) ≤ D / (u : ℝ) := by
      have hsqrtlo : x ^ (δ / 2) ≤ Real.sqrt D := by
        calc
          _ = Real.sqrt (x ^ δ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]
            congr 1
            ring
          _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hDlo
      apply hsqrtlo.trans
      apply (le_div_iff₀ huR).mpr
      nlinarith [Real.sq_sqrt hD.le, mul_nonneg (Real.sqrt_nonneg D) (sub_nonneg.mpr husqrt)]
    have hhigh : D / (u : ℝ) ≤ 2 * x := by
      apply le_trans _ hDhi
      apply (div_le_iff₀ huR).mpr
      nlinarith
    have h' := hs x ((le_max_left xs _).trans hx) (D / (u : ℝ)) hlow hhigh q χ hq hqB t ht
      (a / (u : ℝ)) (b / (u : ℝ)) (div_le_div_of_nonneg_right ha huR.le) (by
        have := div_le_div_of_nonneg_right hb huR.le
        convert this using 1 <;> ring)
    calc
      _ ≤ K * (D / (u : ℝ)) * Real.log x ^ (-(A + 1)) := h'
      _ ≤ P * (D / (u : ℝ)) * Real.log x ^ (-(A + 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left K 0) (div_nonneg hD.le huR.le)) hsave
      _ = _ := by ring
  have hlarge : ∀ u ∈ T, ‖inner u‖ ≤ 2 * D * (1 / (u : ℝ)) := by
    intro u hu
    have hu0 := hupos u (mem_filter.mp hu).1
    have h' := trivial_inner D a b hD hapos hb u q hu0 χ t
    simpa only [inner, div_eq_mul_inv, one_mul] using h'
  have hSharm : ∑ u ∈ S, (1 / (u : ℝ)) ≤ 2 * Real.log x := by
    have hsub : S ⊆ (Icc 1 ⌊Real.sqrt D⌋₊).filter
        (fun u : ℕ => ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z) := by
      intro u hu
      obtain ⟨huU, husqrt⟩ := mem_filter.mp hu
      obtain ⟨hubase, husmooth⟩ := mem_filter.mp huU
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hubase).1, Nat.le_floor husqrt⟩, husmooth⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans (hharm Z x D hx3 hDhi)
  have hTrankin : ∑ u ∈ T, (1 / (u : ℝ)) ≤ Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := by
    have hsub : T ⊆ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => Real.sqrt D < (u : ℝ) ∧
        ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z) := by
      intro u hu
      obtain ⟨huU, hunot⟩ := mem_filter.mp hu
      obtain ⟨hubase, husmooth⟩ := mem_filter.mp huU
      exact mem_filter.mpr ⟨hubase, lt_of_not_ge hunot, husmooth⟩
    have h' := hr x ((le_max_left xr _).trans ((le_max_right xs _).trans hx)) D hDlo ⌊b⌋₊
    calc
      _ ≤ ∑ u ∈ (Icc 1 ⌊b⌋₊).filter (fun u : ℕ => Real.sqrt D < (u : ℝ) ∧
          ∀ p ∈ u.primeFactors, (p : ℝ) ≤ Z), (1 / (u : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ J * Real.log x * Real.exp (-(c * Real.log x ^ κ)) := h'
      _ ≤ Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left J 0) hlog.le)
          (Real.exp_pos _).le
  have hdec : 2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ)) ≤ Real.log x ^ (-A) :=
    he x ((le_max_left xe 3).trans
      ((le_max_right xr _).trans ((le_max_right xs _).trans hx)))
  have hlogcancel : Real.log x ^ (-(A + 1)) * Real.log x = Real.log x ^ (-A) := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hlog]
    congr 1
    ring
  rw [factor_interval hfactor Z a b t hapos hb0 q χ]
  calc
    _ ≤ ∑ u ∈ U, ‖(χ u * (u : ℂ) ^ ((t : ℂ) * I)) * inner u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ U, ‖inner u‖ := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (norm_outer_twist_le_one q u χ t (hupos u hu)) (norm_nonneg (inner u))
    _ = (∑ u ∈ S, ‖inner u‖) + ∑ u ∈ T, ‖inner u‖ :=
      (sum_filter_add_sum_filter_not U (fun u => (u : ℝ) ≤ Real.sqrt D) _).symm
    _ ≤ (∑ u ∈ S, P * D * Real.log x ^ (-(A + 1)) * (1 / (u : ℝ))) +
        ∑ u ∈ T, 2 * D * (1 / (u : ℝ)) :=
      add_le_add (sum_le_sum hsmall) (sum_le_sum hlarge)
    _ = P * D * Real.log x ^ (-(A + 1)) * (∑ u ∈ S, (1 / (u : ℝ))) +
        2 * D * (∑ u ∈ T, (1 / (u : ℝ))) := by rw [mul_sum, mul_sum]
    _ ≤ P * D * Real.log x ^ (-(A + 1)) * (2 * Real.log x) +
        2 * D * (Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hSharm (by positivity))
        (mul_le_mul_of_nonneg_left hTrankin (by positivity))
    _ = 2 * P * D * Real.log x ^ (-A) +
        D * (2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) := by
      calc
        _ = 2 * P * D * (Real.log x ^ (-(A + 1)) * Real.log x) +
            D * (2 * Q * Real.log x * Real.exp (-(c * Real.log x ^ κ))) := by ring
        _ = _ := by rw [hlogcancel]
    _ ≤ 2 * P * D * Real.log x ^ (-A) + D * Real.log x ^ (-A) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdec hD.le)
    _ = (2 * P + 1) * D * Real.log x ^ (-A) := by ring

end MellinWork721

import CountT1
import DirtyDefs

/-!
# module 3 of the proof of `Clean.EnlErr` (n22): the position sums of line 771.

With `|η| ≤ η_m`, `|ψ_1| ≤ ψ_m`, `ψ_1 = 0` outside `[-T_0, T_0]`, `Y > 0` and `‖cmp n‖ ≤ C_c` for all `n`:
for every `z ∈ Zz` and all `D, a, b`,
`∑_{z' ∈ Zz} ‖Ψ(z, z'; D, a, b)‖ ≤ η_m² ψ_m (16 + C_c · 16 (2 |T_0| Y + 1))`, and the same for the sum over the
first position (`psi_row`, `psi_col`). Only `Count.CountBound` (the second half of `Count.T1`) is used.
`window_count` is Dirty's `CompCount274.window_count`, unchanged in substance.
-/

namespace Clean.Enl

open Count Dirty

/-- Count a window of quotient values (Dirty `CompCount274.window_count`). -/
theorem window_count (hT : Count.CountBound) (rho : ℝ) (P : PositionSet rho)
    (z : Vec) (hz : z ∈ P.points) (D : ℤ) (T : ℝ) (hT0 : 0 ≤ T) :
    (((P.points.filter (fun w => D ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ T)).card : ℕ) : ℝ)
      ≤ 16 * (2 * T + 1) := by
  classical
  let Q : Finset ℤ := Finset.Icc (-⌊T⌋) ⌊T⌋
  let S : Finset Vec := P.points.filter (fun w => D ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ T)
  have hin : S ⊆ Q.biUnion (fun j => detFiber P z (D * j)) := by
    intro w hw
    obtain ⟨hp, hd, hb⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_biUnion.mpr
    refine ⟨det z w / D, ?_, ?_⟩
    · apply Finset.mem_Icc.mpr
      have hu : det z w / D ≤ ⌊T⌋ := Int.le_floor.mpr (le_trans (le_abs_self _) hb)
      have hl : -(det z w / D) ≤ ⌊T⌋ := by
        apply Int.le_floor.mpr
        push_cast
        exact le_trans (neg_le_abs _) hb
      exact ⟨by omega, hu⟩
    · apply Finset.mem_filter.mpr
      exact ⟨hp, (Int.mul_ediv_cancel' hd).symm⟩
  have hc : S.card ≤ Q.card * 16 := calc
    S.card ≤ (Q.biUnion (fun j => detFiber P z (D * j))).card := Finset.card_le_card hin
    _ ≤ ∑ j ∈ Q, (detFiber P z (D * j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Q, 16 := Finset.sum_le_sum (fun j _ => hT rho P z hz (D * j))
    _ = Q.card * 16 := by simp
  have hf : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT0
  have hqZ : (Q.card : ℤ) = 2 * ⌊T⌋ + 1 := by
    dsimp [Q]
    rw [Int.card_Icc_of_le (a := -⌊T⌋) (b := ⌊T⌋) (by omega)]
    ring
  have hqR : (Q.card : ℝ) = 2 * (⌊T⌋ : ℝ) + 1 := by exact_mod_cast hqZ
  have hq : (Q.card : ℝ) ≤ 2 * T + 1 := by
    rw [hqR]
    linarith [Int.floor_le T]
  change (S.card : ℝ) ≤ _
  have hcR : (S.card : ℝ) ≤ (Q.card : ℝ) * 16 := by exact_mod_cast hc
  nlinarith

section Kern

variable (k : Kern) (ηm ψm T0 : ℝ)

/-- `|env| ≤ η_m² ψ_m`. -/
theorem env_bound (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (z z' : Vec) (Dd a b : ℕ) :
    |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  unfold env
  split_ifs with h1 h2
  · obtain ⟨hlo, hhi⟩ := h2
    have hd0 : 0 < k.d0 := by linarith
    have hD : (0 : ℝ) < Dd := lt_of_lt_of_le hd0 hlo
    have hq0 : 0 ≤ k.d0 / Dd := div_nonneg hd0.le hD.le
    have hq1 : k.d0 / Dd ≤ 1 := (div_le_one hD).2 hlo
    rw [mul_one, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0]
    have e1 := hη ((a : ℝ) / k.Y)
    have e2 := hη ((b : ℝ) / k.Y)
    have e3 := hψ (((det z z' / Dd : ℤ) : ℝ) / k.Y)
    calc k.d0 / Dd * |k.η ((a : ℝ) / k.Y)| * |k.η ((b : ℝ) / k.Y)| *
          |k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by
          apply mul_le_mul _ e3 (abs_nonneg _) (by positivity)
          apply mul_le_mul _ e2 (abs_nonneg _) (by positivity)
          exact mul_le_mul hq1 e1 (abs_nonneg _) zero_le_one
      _ = ηm ^ 2 * ψm := by ring
  · rw [mul_zero, zero_mul, zero_mul, zero_mul, abs_zero]; exact h0
  · rw [abs_zero]; exact h0

/-- Where `env ≠ 0`: `D ∣ det(z,z')` and `|det(z,z')/D| ≤ |T_0| Y`. -/
theorem env_support (hY : 0 < k.Y) (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (z z' : Vec) (Dd a b : ℕ)
    (h : env k z z' Dd a b ≠ 0) :
    (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y := by
  unfold env at h
  by_cases h1 : (Dd : ℤ) ∣ det z z'
  · refine ⟨h1, ?_⟩
    rw [if_pos h1] at h
    have hψ : k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y) ≠ 0 := by
      intro h0; apply h; rw [h0, mul_zero]
    have hle : |((det z z' / Dd : ℤ) : ℝ) / k.Y| ≤ T0 := by
      by_contra hc
      exact hψ (hsupp _ (lt_of_not_ge hc))
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_right (le_abs_self T0) hY.le)
  · rw [if_neg h1] at h
    exact absurd rfl h

theorem psi_eq (z z' : Vec) (Dd a b : ℕ) :
    Psi k z z' Dd a b = PsiRaw k z z' Dd a b - PsiComp k z z' Dd a b := by
  unfold Psi PsiRaw PsiComp
  ring

/-- The raw term vanishes unless `det(z,z') = D (b - a)`. -/
theorem raw_ind (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (z z' : Vec) (Dd a b : ℕ) :
    ‖PsiRaw k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * (if det z z' = (Dd : ℤ) * ((b : ℤ) - a) then 1 else 0) := by
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hb := env_bound k ηm ψm hη hψ z z' Dd a b
  unfold PsiRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases he : env k z z' Dd a b = 0
  · rw [he, abs_zero, zero_mul]
    split_ifs <;> simp [h0]
  · have hdvd : (Dd : ℤ) ∣ det z z' := by
      unfold env at he
      by_contra hc
      rw [if_neg hc] at he
      exact he rfl
    by_cases hq : det z z' / Dd = (b : ℤ) - a
    · have hdet : det z z' = (Dd : ℤ) * ((b : ℤ) - a) := by
        rw [← hq]; exact (Int.mul_ediv_cancel' hdvd).symm
      rw [if_pos hq, if_pos hdet, norm_one, mul_one, mul_one]
      exact hb
    · rw [if_neg hq, norm_zero, mul_zero]
      split_ifs <;> simp [h0]

/-- The comparison term is at most `η_m² ψ_m C_c`, and vanishes outside the window. -/
theorem comp_ind (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hY : 0 < k.Y)
    (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (Cc : ℝ) (hcmp : ∀ n : ℤ, ‖k.cmp n‖ ≤ Cc)
    (z z' : Vec) (Dd a b : ℕ) :
    ‖PsiComp k z z' Dd a b‖ ≤ ηm ^ 2 * ψm * Cc *
      (if (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y then 1 else 0) := by
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hCc : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm * Cc := mul_nonneg (mul_nonneg (sq_nonneg _) hψm) hCc
  unfold PsiComp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases he : env k z z' Dd a b = 0
  · rw [he, abs_zero, zero_mul]
    split_ifs <;> simp [h0]
  · rw [if_pos (env_support k T0 hY hsupp z z' Dd a b he), mul_one]
    exact mul_le_mul (env_bound k ηm ψm hη hψ z z' Dd a b) (hcmp _) (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) hψm)

variable (X : Data)

/-- Row form: the sum over the second position. -/
theorem psi_row (hT1 : Count.T1) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 0 < k.Y) (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (Cc : ℝ)
    (hcmp : ∀ n : ℤ, ‖k.cmp n‖ ≤ Cc) (z : Vec) (hz : z ∈ X.Zz.points) (Dd a b : ℕ) :
    ∑ z' ∈ X.Zz.points, ‖Psi k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by
  classical
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hA : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hCc : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
  have hraw : ∑ z' ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm * 16 := by
    calc ∑ z' ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖
        ≤ ∑ z' ∈ X.Zz.points,
            ηm ^ 2 * ψm * (if det z z' = (Dd : ℤ) * ((b : ℤ) - a) then 1 else 0) :=
          Finset.sum_le_sum (fun z' _ => raw_ind k ηm ψm hη hψ z z' Dd a b)
      _ = ηm ^ 2 * ψm * ((detFiber X.Zz z ((Dd : ℤ) * ((b : ℤ) - a))).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
          rfl
      _ ≤ ηm ^ 2 * ψm * 16 := by
          apply mul_le_mul_of_nonneg_left _ hA
          exact_mod_cast hT1.2 X.ρ X.Zz z hz _
  have hcomp : ∑ z' ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
    calc ∑ z' ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖
        ≤ ∑ z' ∈ X.Zz.points, ηm ^ 2 * ψm * Cc *
            (if (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y then 1 else 0) :=
          Finset.sum_le_sum (fun z' _ => comp_ind k ηm ψm T0 hη hψ hY hsupp Cc hcmp z z' Dd a b)
      _ = ηm ^ 2 * ψm * Cc * ((X.Zz.points.filter (fun w => (Dd : ℤ) ∣ det z w ∧
            |((det z w / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ ≤ ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hCc)
          exact window_count hT1.2 X.ρ X.Zz z hz Dd (|T0| * k.Y)
            (mul_nonneg (abs_nonneg _) hY.le)
  calc ∑ z' ∈ X.Zz.points, ‖Psi k z z' Dd a b‖
      ≤ ∑ z' ∈ X.Zz.points, (‖PsiRaw k z z' Dd a b‖ + ‖PsiComp k z z' Dd a b‖) :=
        Finset.sum_le_sum (fun z' _ => by rw [psi_eq]; exact norm_sub_le _ _)
    _ = ∑ z' ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ +
          ∑ z' ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ := Finset.sum_add_distrib
    _ ≤ ηm ^ 2 * ψm * 16 + ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) :=
        add_le_add hraw hcomp
    _ = ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by ring

theorem det_swap (z w : Vec) : det w z = -det z w := by
  simp only [det]; ring

/-- Column form: the sum over the first position. -/
theorem psi_col (hT1 : Count.T1) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 0 < k.Y) (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (Cc : ℝ)
    (hcmp : ∀ n : ℤ, ‖k.cmp n‖ ≤ Cc) (z' : Vec) (hz' : z' ∈ X.Zz.points) (Dd a b : ℕ) :
    ∑ z ∈ X.Zz.points, ‖Psi k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by
  classical
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hA : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hCc : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
  have hraw : ∑ z ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm * 16 := by
    calc ∑ z ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖
        ≤ ∑ z ∈ X.Zz.points,
            ηm ^ 2 * ψm * (if det z z' = (Dd : ℤ) * ((b : ℤ) - a) then 1 else 0) :=
          Finset.sum_le_sum (fun z _ => raw_ind k ηm ψm hη hψ z z' Dd a b)
      _ = ηm ^ 2 * ψm * ((X.Zz.points.filter
            (fun z => det z z' = (Dd : ℤ) * ((b : ℤ) - a))).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = ηm ^ 2 * ψm * ((detFiber X.Zz z' (-((Dd : ℤ) * ((b : ℤ) - a)))).card : ℝ) := by
          congr 3
          unfold detFiber
          apply Finset.filter_congr
          intro z _
          rw [det_swap z' z]
          omega
      _ ≤ ηm ^ 2 * ψm * 16 := by
          apply mul_le_mul_of_nonneg_left _ hA
          exact_mod_cast hT1.2 X.ρ X.Zz z' hz' _
  have hcomp : ∑ z ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
    calc ∑ z ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖
        ≤ ∑ z ∈ X.Zz.points, ηm ^ 2 * ψm * Cc *
            (if (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y then 1 else 0) :=
          Finset.sum_le_sum (fun z _ => comp_ind k ηm ψm T0 hη hψ hY hsupp Cc hcmp z z' Dd a b)
      _ = ηm ^ 2 * ψm * Cc * ((X.Zz.points.filter (fun w => (Dd : ℤ) ∣ det w z' ∧
            |((det w z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = ηm ^ 2 * ψm * Cc * ((X.Zz.points.filter (fun w => (Dd : ℤ) ∣ det z' w ∧
            |((det z' w / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y)).card : ℝ) := by
          congr 3
          apply Finset.filter_congr
          intro w _
          rw [det_swap w z']
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨(Int.dvd_neg).2 h1, ?_⟩
            rw [Int.neg_ediv_of_dvd h1]
            push_cast
            rwa [abs_neg]
          · rintro ⟨h1, h2⟩
            have h1' := (Int.dvd_neg).1 h1
            refine ⟨h1', ?_⟩
            rw [Int.neg_ediv_of_dvd h1'] at h2
            push_cast at h2
            rwa [abs_neg] at h2
      _ ≤ ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hCc)
          exact window_count hT1.2 X.ρ X.Zz z' hz' Dd (|T0| * k.Y)
            (mul_nonneg (abs_nonneg _) hY.le)
  calc ∑ z ∈ X.Zz.points, ‖Psi k z z' Dd a b‖
      ≤ ∑ z ∈ X.Zz.points, (‖PsiRaw k z z' Dd a b‖ + ‖PsiComp k z z' Dd a b‖) :=
        Finset.sum_le_sum (fun z _ => by rw [psi_eq]; exact norm_sub_le _ _)
    _ = ∑ z ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ +
          ∑ z ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ := Finset.sum_add_distrib
    _ ≤ ηm ^ 2 * ψm * 16 + ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) :=
        add_le_add hraw hcomp
    _ = ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by ring

end Kern

/-- The constant: `16 + (4q/Y) · 16 (2|T_0| Y + 1) ≤ 64 (2|T_0| + 1)(1 + q)` for `q ≥ 0`, `Y ≥ 1`. -/
theorem const_le (q Y T0 : ℝ) (hq : 0 ≤ q) (hY : 1 ≤ Y) :
    16 + 4 * q / Y * (16 * (2 * (|T0| * Y) + 1)) ≤ 64 * (2 * |T0| + 1) * (1 + q) := by
  have hY0 : 0 < Y := by linarith
  have h1 : 4 * q / Y * (16 * (2 * (|T0| * Y) + 1)) = 128 * q * |T0| + 64 * (q / Y) := by
    field_simp
    ring
  have h2 : q / Y ≤ q := div_le_self hq hY
  rw [h1]
  nlinarith [abs_nonneg T0]

end Clean.Enl

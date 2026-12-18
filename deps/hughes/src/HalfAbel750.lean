import MsChain
namespace HalfAbel750
open Finset Complex

/-- A discrete square-root comparison, valid for all positive real endpoints. -/
theorem weighted_diff {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ 1 / Real.sqrt x - 1 / Real.sqrt y ∧
    x * (1 / Real.sqrt x - 1 / Real.sqrt y) ≤ Real.sqrt y - Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 (hx.trans_le hxy)
  have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hd : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.2 hsxy
  constructor
  · exact sub_nonneg.2 ((one_div_le_one_div hsy hsx).2 hsxy)
  · have hi : x * (1 / Real.sqrt x - 1 / Real.sqrt y) =
        (Real.sqrt x / Real.sqrt y) * (Real.sqrt y - Real.sqrt x) := by
      field_simp
      nlinarith [Real.sq_sqrt hx.le]
    rw [hi]
    exact mul_le_of_le_one_left hd ((div_le_one hsy).2 hsxy)

theorem inv_sqrt_mul {x : ℝ} (hx : 0 < x) : (1 / Real.sqrt x) * x = Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  apply (mul_left_cancel₀ hsx.ne')
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

/-- Abel's estimate with the growing prefix envelope `R i`, rather than a fixed envelope. -/
theorem norm_abel (c : ℕ → ℂ) (m n : ℕ) (R : ℝ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hR : 0 ≤ R)
    (hp : ∀ i : ℕ, m - 1 ≤ i → i ≤ n → ‖∑ j ∈ range (i + 1), c j‖ ≤ R * i) :
    ‖∑ i ∈ Ico m (n + 1), (1 / Real.sqrt i) • c i‖ ≤ 2 * R * Real.sqrt n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hw : ∀ i : ℕ, 0 ≤ 1 / Real.sqrt i := fun i => by positivity
  have he : m - 1 + 1 = m := by omega
  rw [sum_Ico_by_parts (fun i : ℕ => 1 / Real.sqrt i) c (by omega : m < n + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have htop : ‖(1 / Real.sqrt n) • ∑ i ∈ range (n + 1), c i‖ ≤ R * Real.sqrt n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
    calc (1 / Real.sqrt n) * ‖∑ i ∈ range (n + 1), c i‖
      ≤ (1 / Real.sqrt n) * (R * n) := mul_le_mul_of_nonneg_left (hp n (by omega) le_rfl) (hw n)
      _ = R * Real.sqrt n := by rw [mul_left_comm, inv_sqrt_mul hn]
  have hbot : ‖(1 / Real.sqrt m) • ∑ i ∈ range m, c i‖ ≤ R * Real.sqrt m := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw m)]
    calc (1 / Real.sqrt m) * ‖∑ i ∈ range m, c i‖
      ≤ (1 / Real.sqrt m) * (R * (m - 1 : ℕ)) :=
        mul_le_mul_of_nonneg_left (by simpa only [he] using hp (m - 1) le_rfl (by omega)) (hw m)
      _ ≤ (1 / Real.sqrt m) * (R * m) := by gcongr; exact_mod_cast Nat.sub_le m 1
      _ = R * Real.sqrt m := by rw [mul_left_comm, inv_sqrt_mul hm']
  have hdiff : ‖∑ i ∈ Ico m n, ((1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
      ∑ j ∈ range (i + 1), c j)‖ ≤ R * (Real.sqrt n - Real.sqrt m) := by
    calc _ ≤ ∑ i ∈ Ico m n, ‖(1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
          ∑ j ∈ range (i + 1), c j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Ico m n, R * (Real.sqrt (i + 1) - Real.sqrt i) := by
        apply sum_le_sum
        intro i hi
        have him : m ≤ i := (mem_Ico.1 hi).1
        have hin : i < n := (mem_Ico.1 hi).2
        have hip : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
        obtain ⟨hpos, hle⟩ := weighted_diff hip (show (i : ℝ) ≤ i + 1 by linarith)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by simpa using neg_nonpos.2 hpos)]
        calc _ = (1 / Real.sqrt i - 1 / Real.sqrt (i + 1)) * ‖∑ j ∈ range (i + 1), c j‖ := by ring
          _ ≤ (1 / Real.sqrt i - 1 / Real.sqrt (i + 1)) * (R * i) :=
            mul_le_mul_of_nonneg_left (hp i (by omega) (by omega)) hpos
          _ ≤ R * (Real.sqrt (i + 1) - Real.sqrt i) := by nlinarith [mul_le_mul_of_nonneg_left hle hR]
      _ = R * (Real.sqrt n - Real.sqrt m) := by
        rw [← mul_sum]
        congr 1
        simpa only [Nat.cast_add, Nat.cast_one] using sum_Ico_sub (fun i : ℕ => Real.sqrt (i : ℝ)) hmn
  calc _ ≤ ‖(1 / Real.sqrt n) • ∑ i ∈ range (n + 1), c i‖ +
          ‖(1 / Real.sqrt m) • ∑ i ∈ range m, c i‖ +
          ‖∑ i ∈ Ico m n, (1 / Real.sqrt (i + 1) - 1 / Real.sqrt i) •
            ∑ j ∈ range (i + 1), c j‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 2 * R * Real.sqrt n := by linarith
end HalfAbel750

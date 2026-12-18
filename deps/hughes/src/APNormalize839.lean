import APSum839

namespace ArcPointGate839.Normalize
open Complex

theorem prefactor_cancel {ι : Type*} [Fintype ι] (V : ι → ℝ) (Y M N : ℝ)
    (hV : ∀ i, 0 < V i) (hM : M ≠ 0) (hN : N ≠ 0) :
    ((∏ i, V i ^ 2 : ℝ) : ℂ)⁻¹ *
      (((∏ i, V i : ℝ) : ℂ)^2 * ((Y * M * N : ℝ) : ℂ)^2 * ((M * N : ℝ) : ℂ)⁻¹) =
        ((Y^2 * M * N : ℝ) : ℂ) := by
  have hP : (∏ i, V i : ℝ) ≠ 0 := (Finset.prod_pos (fun i _ => hV i)).ne'
  have hPc : ((∏ i, V i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [Finset.prod_pow]
  push_cast at hPc ⊢
  field_simp [hPc, hMc, hNc]
  <;> ring

theorem assembled_bound {ι : Type*} [DecidableEq ι]
    (q : ℕ) (D Eset : Finset ℕ) (S : ℕ → ℕ → Finset ι)
    (c Z : ℕ → ℕ → ι → ℂ) (L A0 E Y M N K CF : ℝ) (g : ℂ)
    (hL : 0 < L) (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K) (hCF : 0 ≤ CF)
    (hq : (q : ℝ) ≤ L^(A0+1))
    (hD : (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hEset : (∑ e ∈ Eset, (Real.sqrt (e : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hcard : ∀ d ∈ D, ∀ e ∈ Eset, (S d e).card ≤ q^6)
    (hc : ∀ d ∈ D, ∀ e ∈ Eset, ∀ i ∈ S d e, ‖c d e i‖ ≤ 1)
    (hZ : ∀ d ∈ D, ∀ e ∈ Eset, ∀ i ∈ S d e,
      ‖Z d e i‖ ≤ K * CF * L^(-(E + 13*A0 + 10)) / Real.sqrt ((d : ℝ) * e))
    (hg : g = ((Y^2 * M * N : ℝ) : ℂ) *
      ∑ d ∈ D, ∑ e ∈ Eset, ∑ i ∈ S d e, c d e i * Z d e i) :
    ‖g‖ ≤ (K * CF) * (Y^2 * M * N) * L^(-(E + 3*A0)) := by
  have hYMN : 0 ≤ Y^2 * M * N := mul_nonneg (mul_nonneg (sq_nonneg Y) hM) hN
  rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hYMN]
  have hsum := ArcPointGate839.Sum.weighted_sum q D Eset S c Z
    (K * CF * L^(-(E + 13*A0 + 10))) (by positivity) hD hEset hcard hc hZ
  calc
    _ ≤ (Y^2 * M * N) * ((K * CF * L^(-(E + 13*A0 + 10))) * (q : ℝ)^10) :=
      mul_le_mul_of_nonneg_left hsum hYMN
    _ = (K * CF) * (Y^2 * M * N) * ((q : ℝ)^10 * L^(-(E + 13*A0 + 10))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ArcPointGate839.Sum.q_budget L A0 E q hL hq) (by positivity)

end ArcPointGate839.Normalize

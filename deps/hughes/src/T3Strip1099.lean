import T3Finite1099
import T3Decay1099
set_option maxHeartbeats 600000
noncomputable section
open Finset Real Cof2T3 Cof2Plan
namespace CofT3Strip1099
open CofT3Finite1099 CofT3Decay1099

lemma window_mono (Y1 Y2 H1 H2 : ℝ) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (hlo : Y2 ≤ Y1) (hhi : Y1+H1 ≤ Y2+H2) :
    (∑ n ∈ Ioc ⌊Y1⌋₊ ⌊Y1+H1⌋₊, F n) ≤ ∑ n ∈ Ioc ⌊Y2⌋₊ ⌊Y2+H2⌋₊, F n := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hF n)
  intro n hn
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hn
  exact mem_Ioc.mpr ⟨(Nat.floor_mono hlo).trans_lt hl, hh.trans (Nat.floor_mono hhi)⟩

theorem strip (htau : Cof2T3.T3Tau) : Cof2T3.T3Strip := by
  intro A hA
  refine ⟨2*A+20, by linarith, ?_⟩
  intro c κ θ Bsep fa K0 hc hκ hθ hκθ hfa hK hBsep Cflat hCF ν hν
  obtain ⟨C,x0,hC,hbound⟩ := window_bound htau A hA fa ν hfa
  refine ⟨4*C, max x0 (max (exp 2) ((ν.natAbs:ℝ)+1)), ?_⟩
  intro x hx X hX ξ γ hBand hξ hγ
  have hx0' : x0 ≤ x := (le_max_left _ _).trans hx
  have hxe : exp 2 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hνx : (ν.natAbs:ℝ)+1 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := (exp_pos 2).trans_le hxe
  have hx2 : 2 ≤ x := by have hh := add_one_le_exp (2:ℝ); linarith
  have hL2 : 2 ≤ log x := by simpa using log_le_log (exp_pos 2) hxe
  have hL : 0 < log x := by linarith
  let D := log x ^ (2*A+20)
  let J := Jof x Bsep
  obtain ⟨hD2,hDx,hw⟩ := hbound x hx0'
  have hDpos : 0 < D := rpow_pos_of_pos hL _
  have hDJ : D ≤ (J:ℝ) := by
    exact (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log x) hBsep).trans (Nat.le_ceil _)
  have hJ2 : 2 ≤ J := by exact_mod_cast (hD2.trans hDJ)
  have hJpos : (0:ℝ) < J := lt_of_lt_of_le hDpos hDJ
  have hdiv1 : x/(J:ℝ) ≤ x/D := div_le_div_of_nonneg_left hx0.le hDpos hDJ
  have hdiv2 : 2*x/(J:ℝ) ≤ 2*x/D := div_le_div_of_nonneg_left (by positivity) hDpos hDJ
  have hH1 : 0 ≤ x/D := div_nonneg hx0.le hDpos.le
  have hH2 : 0 ≤ 2*x/D := div_nonneg (by positivity) hDpos.le
  have hHx1 : x/D ≤ x := (div_le_iff₀ hDpos).mpr (by nlinarith)
  have hHx2 : 2*x/D ≤ x := (div_le_iff₀ hDpos).mpr (by nlinarith)
  have hY2lo : x ≤ 2*x-2*x/D := by linarith
  have hY2hi : 2*x-2*x/D ≤ 2*x := by linarith
  let F : ℕ → ℝ := fun n => (n.divisors.card:ℝ)*((((fa:ℤ)*n+ν).toNat).divisors.card:ℝ)
  have hF : ∀ n, 0 ≤ F n := fun n => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : (∑ n ∈ Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊, F n) ≤ C*x*log x^(-A-2) := by
    have hm := window_mono x x (x/(J:ℝ)) (x/D) F hF le_rfl (by linarith)
    exact hm.trans (hw x (x/D) le_rfl (by linarith) hH1 (by change x/D ≤ 2*x/D; rw [mul_div_assoc]; linarith) hHx1)
  have h2 : (∑ n ∈ Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊, F n) ≤ C*x*log x^(-A-2) := by
    have hm := window_mono (2*x-2*x/(J:ℝ)) (2*x-2*x/D) (2*x/(J:ℝ)) (2*x/D)
      F hF (by linarith) (by ring_nf; exact le_rfl)
    have he1 : 2*x-2*x/(J:ℝ)+2*x/(J:ℝ) = 2*x := by ring
    have he2 : 2*x-2*x/D+2*x/D = 2*x := by ring
    rw [he1,he2] at hm
    have ht := hw (2*x-2*x/D) (2*x/D) hY2lo hY2hi hH2 le_rfl (hHx2.trans hY2lo)
    rw [he2] at ht
    exact hm.trans ht
  have hlog2 : 0 ≤ log (2*x) := log_nonneg (by linarith)
  have hlog2hi : log (2*x) ≤ 2*log x := by
    have hh := log_le_log (by positivity : 0 < 2*x) (by nlinarith : 2*x ≤ x*x)
    rw [log_mul hx0.ne' hx0.ne'] at hh
    linarith
  have hfinite := strip_finite c θ Cflat x κ J fa ν X ξ γ hc hCF hxe hνx hJ2 hfa hBand hξ hγ
  have hp : log x * log x^(-A-2) = log x^(-A-1) := by
    calc
      _ = log x^(1:ℝ)*log x^(-A-2) := by rw [rpow_one]
      _ = log x^(1+(-A-2)) := (rpow_add hL _ _).symm
      _ = _ := by congr 1; ring
  have hp2 : log x^(-A-1) ≤ log x^(-A) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    _ ≤ log (2*x)*((∑ n ∈ Ioc ⌊x⌋₊ ⌊x+x/(J:ℝ)⌋₊, F n) +
        ∑ n ∈ Ioc ⌊2*x-2*x/(J:ℝ)⌋₊ ⌊2*x⌋₊, F n) := hfinite
    _ ≤ log (2*x)*(2*(C*x*log x^(-A-2))) :=
      mul_le_mul_of_nonneg_left (by linarith [h1,h2]) hlog2
    _ ≤ (2*log x)*(2*(C*x*log x^(-A-2))) :=
      mul_le_mul_of_nonneg_right hlog2hi (by positivity)
    _ = (4*C)*x*(log x*log x^(-A-2)) := by ring
    _ = (4*C)*x*log x^(-A-1) := by rw [hp]
    _ ≤ (4*C)*x*log x^(-A) := mul_le_mul_of_nonneg_left hp2 (by positivity)

end CofT3Strip1099

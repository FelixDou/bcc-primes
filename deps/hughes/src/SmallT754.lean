import SmallTAbel754
import SmallTScalars754

namespace SmallT754
open ArcsMS ArcsMSCore ArcsMSChain Finset Complex Filter

/-- Line 857, using only the frozen primitive-reduction statement. -/
theorem smallT_strong (hprim : ArcsMSPlan.PrimRed) :
    SWIK → MuPNT → ∀ A α E : ℝ, 0 < A → 0 < α → 0 ≤ E →
      ∃ K X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        1 ≤ q → (q : ℝ) ≤ Real.log X^A → ∀ t : ℝ, |t| ≤ Real.log X^E →
          ∀ y : ℝ, X^α/2 ≤ y → ‖pre χ t y‖ ≤ K*y*Real.log X^(-A) := by
  intro hsw hmu A α E hA hα hE
  let B : ℝ := A+E+1
  let c : ℝ := α/2
  have hB : 0 < B := by dsimp [B]; linarith
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨C, hC⟩ := hprim hsw hmu B hB
  let H : ℝ := max C 0 * c^(-B)
  have hH : 0 ≤ H := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hc.le _)
  have hevent : ∀ᶠ X : ℝ in atTop,
      2 ≤ X ∧ 1 ≤ Real.log X ∧ c^(-B) ≤ Real.log X ∧ 2 ≤ X^c := by
    filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (c^(-B)),
      (tendsto_rpow_atTop hc).eventually_ge_atTop 2] with X hX hL hlarge hU
    exact ⟨hX,hL,hlarge,hU⟩
  obtain ⟨X1,hX1⟩ := eventually_atTop.mp hevent
  refine ⟨4*(A/c)^A + 2*H, X1, ?_⟩
  intro X hX q χ hq hqL t ht y hy
  obtain ⟨hX2,hL1,hlarge,hU2⟩ := hX1 X hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hU : 0 < X^c := Real.rpow_pos_of_pos hX0 c
  have hpow : X^α = X^c * X^c := by
    rw [← Real.rpow_add hX0]
    congr 1
    dsimp [c]
    ring
  have hUy : X^c ≤ y := by rw [hpow] at hy; nlinarith
  have hy0 : 0 ≤ y := (hU.trans_le hUy).le
  have hlogU : Real.log (X^c) = c * Real.log X := by
    rw [Real.log_rpow hX0]
  have hmod := modulus_transfer A E c (Real.log X) hc hL1 hE hlarge
  let a : ℕ → ℂ := fun n => ((ArithmeticFunction.moebius n : ℤ):ℂ) * χ n
  have ha0 : a 0 = 0 := by simp [a]
  haveI : NeZero q := ⟨by omega⟩
  have ha : ∀ n, 1 ≤ n → ‖a n‖ ≤ 1 := by
    intro n hn
    dsimp [a]
    rw [norm_mul, Complex.norm_intCast]
    have hm : |((ArithmeticFunction.moebius n : ℤ):ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact (mul_le_mul hm (χ.norm_le_one _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hp : ∀ u : ℝ, X^c ≤ u → u ≤ y →
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, a n‖ ≤ (H * Real.log X^(-B)) * u := by
    intro u hu huy
    have hu2 : 2 ≤ u := hU2.trans hu
    have hu0 : 0 < u := by linarith
    have hlogu : c*Real.log X ≤ Real.log u := by
      rw [← hlogU]
      exact Real.log_le_log hU hu
    have hqu : (q:ℝ) ≤ Real.log u^B := hqL.trans (hmod.trans
      (Real.rpow_le_rpow (mul_nonneg hc.le hL.le) hlogu hB.le))
    have hb := hC u hu2 q χ hq hqu
    have hneg := Real.rpow_le_rpow_of_nonpos (mul_pos hc hL) hlogu (neg_nonpos.mpr hB.le)
    calc
      ‖∑ n ∈ Icc 1 ⌊u⌋₊, a n‖ ≤ C*u*Real.log u^(-B) := hb
      _ ≤ max C 0*u*Real.log u^(-B) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) hu0.le)
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      _ ≤ max C 0*u*(c*Real.log X)^(-B) := by gcongr
      _ = (H*Real.log X^(-B))*u := by
        rw [Real.mul_rpow hc.le hL.le]
        dsimp [H]
        ring
  have hab := abel_bound a ha0 ha t (X^c) y (H*Real.log X^(-B)) hU hUy
    (mul_nonneg hH (Real.rpow_nonneg hL.le _)) hp
  change ‖pre χ t y‖ ≤ _ at hab
  have hlo := low_scalar A c X y hA hc (by linarith) (by
    convert hy using 2
    dsimp [c]
    congr 2
    ring)
  have hhi := high_scalar A E H (Real.log X) y t hE hH hL1 hy0 ht
  calc
    ‖pre χ t y‖ ≤ 2*X^c + (1+|t|)*(H*Real.log X^(-B))*y := hab
    _ ≤ (4*(A/c)^A)*y*Real.log X^(-A) + (2*H)*y*Real.log X^(-A) :=
      add_le_add hlo hhi
    _ = _ := by ring

theorem smallT (hprim : ArcsMSPlan.PrimRed) : ArcsMSChain.SmallT := by
  intro hsw hmu A α E hA hα _hα1 hE
  obtain ⟨K,X1,h⟩ := smallT_strong hprim hsw hmu A α E hA hα hE
  exact ⟨K,X1,fun X hX q χ hq hqL t ht y hy _hyupper => h X hX q χ hq hqL t ht y hy⟩

end SmallT754

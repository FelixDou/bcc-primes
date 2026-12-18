import BCCLogBound
import Params741

/-!
# The reciprocal bound needed by the Mellin argument

On a disk of radius 1/10 about 1+δ+it the bound on a normalized logarithm
is O(√log X). Borel--Carathéodory on this disk controls its variation
by O(δ√log X) across the thinner contour strip. At the right point the
Euler product suffices. The same argument works down to height zero for
nonprincipal characters.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace BCC.Growth
open Complex Metric ArcsMSCore Filter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {t X : ℝ}

lemma thin (q : ℕ) (hx : 100 ≤ X) (hl : 1 ≤ Real.log X)
    (hll : 1 ≤ Real.log (Real.log (3*X))) :
    (dlt q X / 4) * Real.sqrt (Real.log X) ≤ 1 := by
  let L := Real.log (3*X)
  have hL : Real.log X ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hL1 := hl.trans hL
  have hs : Real.sqrt (Real.log X) ≤ L^(2/3:ℝ) := by
    apply (Real.sqrt_le_sqrt hL).trans
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hq : 0 ≤ Real.log ((q:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hu : 1 ≤ Real.log L ^ (1/3:ℝ) := Real.one_le_rpow hll (by norm_num)
  have hL0 : 0 < L := by linarith
  have hh := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ L^(2/3:ℝ)) hu
  let D := 10.5*Real.log ((q:ℝ)+2) + 61.5*L^(2/3:ℝ)*Real.log L^(1/3:ℝ)
  have hpos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr (by linarith)
  have hd : Real.sqrt (Real.log X) ≤ D := by dsimp [D]; linarith
  have hd0 := hpos.trans_le hd
  change 1/D/4 * Real.sqrt (Real.log X) ≤ 1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ)<4), one_div, inv_mul_eq_div,
    div_le_iff₀ hd0]
  linarith

lemma pt_dist (σ σ' t : ℝ) :
    ‖((σ:ℂ) + t*I) - ((σ':ℂ) + t*I)‖ = |σ-σ'| := by
  rw [add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs]

lemma pt_center (σ t : ℝ) : ‖((σ:ℂ) + t*I) - center t‖ = |σ-2| := by
  simpa only [ofReal_ofNat, center] using pt_dist σ 2 t

/-- The analytic part of the reciprocal estimate on a general thin strip. -/
lemma strip (hGRH : DirichletLNonvanishingRightOfHalf)
    (hx : 100 ≤ X) (hl : 1 ≤ Real.log X) (hq : (q:ℝ) ≤ X)
    (ht : χ ≠ 1 ∨ 3 ≤ |t|) (htx : |t| ≤ 2*X)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/40) (hdx : δ * Real.sqrt (Real.log X) ≤ 1)
    {σ : ℝ} (hs : 1 - δ ≤ σ) :
    χ.LFunction ((σ:ℂ) + t*I) ≠ 0 ∧
      ‖(χ.LFunction ((σ:ℂ) + t*I))⁻¹‖ ≤ Real.exp 320000 * (1 + 1/δ) := by
  let z : ℂ := (σ:ℂ) + t*I
  by_cases hr : 1 + δ ≤ σ
  · have hz : 1 < z.re := by simp [z]; linarith
    have h := FarRight740.main q χ z hz
    refine ⟨h.1, h.2.trans ?_⟩
    apply le_trans _ (le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 320000)))
    have he : δ ≤ z.re - 1 := by simp [z]; linarith
    exact add_le_add le_rfl (one_div_le_one_div_of_le hδ he)
  let a := ((1+δ:ℝ):ℂ) + t*I
  let c := center t
  have hac : ‖a - c‖ ≤ 1 := by
    dsimp only [a,c]
    rw [pt_center, abs_le]; constructor <;> linarith
  have hza : ‖z-a‖ ≤ 2*δ := by
    dsimp only [z,a]
    rw [pt_dist, abs_le]; constructor <;> linarith
  have hz : z ∈ ball a (1/10) := by rw [mem_ball, dist_eq_norm]; linarith
  have hwide (s : ℂ) (h : s ∈ ball a (1/10)) : ‖s-c‖ ≤ 11/10 := by
    rw [mem_ball, dist_eq_norm] at h
    linarith [norm_sub_le_norm_sub_add_norm_sub s a c]
  have hsub : ball a (1/10) ⊆ ball c (7/5) := by
    intro s h
    rw [mem_ball, dist_eq_norm]
    linarith [hwide s h]
  have ha : a ∈ ball a (1/10) := mem_ball_self (by norm_num)
  have hne := hGRH q χ z (geometry ht (hsub hz)).1 (away ht (hsub hz))
  obtain ⟨g,hg,he,hbound⟩ := log_bound hGRH hx hl hq ht htx
  let f := fun s : ℂ => g s - g a
  let Y := Real.sqrt (Real.log X)
  have hY : 0 < Y := Real.sqrt_pos.mpr (by linarith)
  have hre (s : ℂ) (h : s ∈ ball a (1/10)) : (f s).re ≤ 4000*Y := by
    refine (Complex.re_le_norm _).trans ?_
    change ‖g s - g a‖ ≤ 4000*Real.sqrt (Real.log X)
    linarith only [norm_sub_le_norm_sub_add_norm_sub (g s) (g c) (g a),
      norm_sub_rev (g c) (g a), hbound s (hwide s h), hbound a (hwide a ha)]
  have hbc := ArcsMSInvLBC737.bcCentre f a (1/10) (4000*Y)
    (by norm_num) (by positivity) ((hg.mono hsub).sub_const _)
    hre (sub_self _) z hz
  have hsmall : ‖f z‖ ≤ 320000 := by
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1/10-‖z-a‖)]
    change δ*Y ≤ 1 at hdx
    linarith only [mul_le_mul_of_nonneg_left hza hY.le, hdx, hd, hza]
  have hre' : (g a - g z).re ≤ 320000 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_sub_rev]
    exact hsmall
  have hright : ‖(χ.LFunction a)⁻¹‖ ≤ 1 + 1/δ := by
    have heq : a.re = 1+δ := by simp [a]
    have hr' := (FarRight740.main q χ a (by rw [heq]; linarith)).2
    rwa [heq,add_sub_cancel_left] at hr'
  have hfac : (χ.LFunction z)⁻¹ = Complex.exp (g a - g z) * (χ.LFunction a)⁻¹ := by
    rw [← he z (hsub hz), ← he a (hsub ha), Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
  refine ⟨hne, ?_⟩
  change ‖(χ.LFunction z)⁻¹‖ ≤ _
  rw [hfac, norm_mul, Complex.norm_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr hre') hright (norm_nonneg _) (Real.exp_pos _).le




/-- The height lower bound is needed only in the principal case. -/
def StrongInv (A C X0 : ℝ) : Prop :=
  ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log X ^ A →
    ∀ σ τ : ℝ, sig1 q X ≤ σ → (χ ≠ 1 ∨ 3 ≤ |τ|) → |τ| ≤ 2 * X →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 ∧
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C * Real.log X ^ (5:ℝ)

theorem strong (hGRH : DirichletLNonvanishingRightOfHalf) (A : ℝ) (hA : 0 < A) :
    ∃ C X0 : ℝ, 0 ≤ C ∧ StrongInv A C X0 := by
  let K := 8 * 400 ^ 2 * 247 ^ 3 * (A + 3) ^ 5
  have hK : 0 < K := by dsimp [K]; positivity
  have hg : ∀ᶠ X : ℝ in atTop, Real.log X ^ A ≤ X := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < 1)).bound
      (by norm_num : (0:ℝ) < 1), eventually_ge_atTop (1:ℝ)] with X hh hX
    have h := Real.log_nonneg hX
    simpa only [Real.norm_eq_abs, Real.rpow_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg h A), abs_of_nonneg (show 0 ≤ X by linarith)] using hh
  have ht : Tendsto (fun X : ℝ => Real.log (Real.log (3 * X))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (show Tendsto (fun X : ℝ => 3 * X) atTop atTop from by
        simpa only [mul_comm (3:ℝ), Function.comp_def, id_eq] using
          (tendsto_id.atTop_mul_const' (by norm_num : (0:ℝ) < 3))))
  obtain ⟨X0,hX⟩ := eventually_atTop.mp (hg.and ((eventually_ge_atTop (100:ℝ)).and
    ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))).and
      (ht.eventually (eventually_ge_atTop (1:ℝ))))))
  refine ⟨Real.exp 320000 * K,X0,by positivity,?_⟩
  intro X hx q hq0 χ hq σ τ hs ht htx
  obtain ⟨hg,hx100,hl,hll⟩ := hX X hx
  obtain ⟨hd,hd1,_,hk⟩ := Params741.explicit_params A hA.le X (by linarith) q (NeZero.pos q) hq
  have h := strip hGRH hx100 hl (hq.trans hg) ht htx (by linarith : 0 < dlt q X / 4)
    (by linarith) (thin q hx100 hl hll) hs
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_assoc (Real.exp 320000), show 1 / (dlt q X / 4) = 4 / dlt q X by ring]
  exact mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le

theorem invAt (hGRH : DirichletLNonvanishingRightOfHalf) (A : ℝ) (hA : 0 < A) :
    ∃ C X0 : ℝ, 0 ≤ C ∧ InvLAt A 5 C X0 := by
  obtain ⟨C,X0,hC,h⟩ := strong hGRH A hA
  refine ⟨C,X0,hC,?_⟩
  intro X hx q hq0 χ hq σ τ hs ht ht'
  exact h X hx q χ hq σ τ hs (Or.inr (by linarith)) ht'

end BCC.Growth


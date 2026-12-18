import FoldKerMixedSmooth806

open MeasureTheory Complex Real Set FoldKer792806 FoldKer800806
namespace FoldKerMixed806

theorem normalized_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q u v : ℝ) :
    normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u v =
      kernel φ ψ X lam (z+δ*u) (q+δ*v) *
        Complex.exp (-(2*Real.pi*I*((lam*U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * mixedPhase (z,q,X⁻¹,lam*δ,δ) u v =
      lam * U (z+δ*u) (q+δ*v) X⁻¹ - lam * U z q X⁻¹ := by
    have hq := U_q_add (z+δ*u) q X⁻¹ (δ*v) (inv_ne_zero hX)
    have hz := U_z_add z q X⁻¹ (δ*u)
    have he := E_mul (δ*u)
    dsimp [mixedPhase]
    rw [show X⁻¹*δ*v = X⁻¹*(δ*v) by ring]
    rw [← mul_sub]
    calc
      _ = lam * ((δ*u*E (δ*u))*U z q X⁻¹ +
          Real.exp (z+δ*u+X⁻¹*q)*(δ*v)*E (X⁻¹*(δ*v))) := by ring
      _ = _ := by rw [he, ← hq, hz]; ring
  simp only [normalized, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring

theorem scaled_iterated_value (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (δ a : ℝ) (c : ℂ) :
    iteratedDeriv n (fun t => f (a+δ*t)*c) 0 =
      (δ^n : ℝ) • (iteratedDeriv n f a) * c := by
  rw [iteratedDeriv_mul_const_field]
  have hs : ContDiff ℝ n (fun t => f (a+t)) :=
    (hf.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have hd := congrFun (iteratedDeriv_comp_const_smul hs δ) 0
  rw [hd, iteratedDeriv_comp_const_add]
  simp

theorem mixed_smooth (K : ℝ → ℝ → ℂ)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry K)) (n : ℕ) (q : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => iteratedDeriv n (K z) q) := by
  exact (param_iterated_smooth n K hK).comp (contDiff_id.prodMk contDiff_const)

theorem normalized_mixed_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (j1 j2 : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv j1 (fun u =>
        iteratedDeriv j2 (normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u) 0) 0‖ =
      |δ|^(j1+j2) * ‖iteratedDeriv j1 (fun z' =>
        iteratedDeriv j2 (kernel φ ψ X lam z') q) z‖ := by
  let c : ℂ := Complex.exp (-(2*Real.pi*I*((lam*U z q X⁻¹ : ℝ) : ℂ)))
  have he : (fun u => iteratedDeriv j2 (normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u) 0) =
      fun u => (δ^j2 : ℝ) •
        iteratedDeriv j2 (kernel φ ψ X lam (z+δ*u)) q * c := by
    funext u
    have hn : normalized φ ψ (z,q,X⁻¹,lam*δ,δ) u =
        fun v => kernel φ ψ X lam (z+δ*u) (q+δ*v)*c := by
      funext v
      exact normalized_eq φ ψ hX lam δ z q u v
    rw [hn]
    exact scaled_iterated_value _
      ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_const.prodMk contDiff_id)) j2 δ q c
  rw [he]
  simp only [Complex.real_smul]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field]
  have hs := mixed_smooth _ (kernel_smooth φ ψ hφ hψ X lam) j2 q
  have hd := scaled_iterated_value _ hs j1 δ z (1 : ℂ)
  simp only [mul_one] at hd
  rw [hd, norm_mul, norm_mul, norm_phase, mul_one, norm_smul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_add]
  rw [abs_pow]
  ring

end FoldKerMixed806

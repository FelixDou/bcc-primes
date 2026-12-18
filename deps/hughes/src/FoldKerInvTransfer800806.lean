import FoldKerInvCompact800806

open MeasureTheory Complex Real Set FoldKer792806
namespace FoldKer800806

theorem U_z_add (z q e h : ℝ) : U (z+h) q e = Real.exp h * U z q e := by
  simp only [U, Real.exp_add]
  ring

theorem e_mul_U (z q e : ℝ) : e * U z q e = Real.exp z * (Real.exp (e*q)-1) := by
  unfold U
  calc
    e * (q * Real.exp z * E (e*q)) = Real.exp z * ((e*q)*E (e*q)) := by ring
    _ = _ := by rw [E_mul]

theorem U_q_add (z q e h : ℝ) (he : e ≠ 0) :
    U z (q+h) e - U z q e = Real.exp (z+e*q) * h * E (e*h) := by
  apply mul_left_cancel₀ he
  rw [mul_sub, e_mul_U, e_mul_U]
  have hh := E_mul (e*h)
  calc
    Real.exp z * (Real.exp (e*(q+h))-1) - Real.exp z * (Real.exp (e*q)-1) =
      Real.exp z * Real.exp (e*q) * (Real.exp (e*h)-1) := by
        rw [mul_add, Real.exp_add]
        ring
    _ = e * (Real.exp (z+e*q) * h * E (e*h)) := by
      rw [Real.exp_add, ← hh]
      ring

theorem amplitude_at_inv (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0) (z q : ℝ) :
    (amplitude φ ψ z q X⁻¹ : ℂ) =
      (φ (Real.exp z) * φ (Real.exp (z+q/X)) : ℝ) *
        (ψ (X * Real.exp z * (Real.exp (q/X)-1)) : ℝ) := by
  simp only [amplitude, U_at_inv hX, div_eq_inv_mul, Complex.ofReal_mul]

theorem normalizedZ_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q t : ℝ) :
    normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ) t =
      kernel φ ψ X lam (z+δ*t) q *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * U z q X⁻¹ * t * E (δ*t) =
      lam * U (z+δ*t) q X⁻¹ - lam * U z q X⁻¹ := by
    rw [U_z_add]
    calc
      (lam*δ) * U z q X⁻¹ * t * E (δ*t) =
        lam * U z q X⁻¹ * ((δ*t)*E (δ*t)) := by ring
      _ = _ := by rw [E_mul]; ring
  simp only [normalizedZ, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring

theorem normalizedQ_eq (φ ψ : ℝ → ℝ) {X : ℝ} (hX : X ≠ 0)
    (lam δ z q t : ℝ) :
    normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ) t =
      kernel φ ψ X lam z (q+δ*t) *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
  have hp : (lam*δ) * Real.exp (z+X⁻¹*q) * t * E (X⁻¹*δ*t) =
      lam * U z (q+δ*t) X⁻¹ - lam * U z q X⁻¹ := by
    rw [← mul_sub, U_q_add z q X⁻¹ (δ*t) (inv_ne_zero hX)]
    simp only [mul_assoc]
    ring
  simp only [normalizedQ, amplitude_at_inv φ ψ hX, kernel, hp]
  conv_rhs => rw [mul_assoc]
  rw [← Complex.exp_add]
  congr 1
  congr 1
  rw [U_at_inv hX, U_at_inv hX]
  push_cast
  ring

theorem norm_phase (u : ℝ) : ‖Complex.exp (-(2*Real.pi*I*(u : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem scaled_iterated_norm (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (δ a : ℝ) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖iteratedDeriv n (fun t => f (a+δ*t)*c) 0‖ = |δ|^n * ‖iteratedDeriv n f a‖ := by
  rw [iteratedDeriv_mul_const_field, norm_mul, hc, mul_one]
  have hs : ContDiff ℝ n (fun t => f (a+t)) :=
    (hf.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have hd := congrFun (iteratedDeriv_comp_const_smul hs δ) 0
  rw [hd, norm_smul, norm_pow, Real.norm_eq_abs, iteratedDeriv_comp_const_add]
  simp

theorem normalizedZ_derivative_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (n : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv n (normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ)) 0‖ =
      |δ|^n * ‖iteratedDeriv n (fun z => kernel φ ψ X lam z q) z‖ := by
  have he : normalizedZ φ ψ (z,q,X⁻¹,lam*δ,δ) =
      fun t => kernel φ ψ X lam (z+δ*t) q *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
    ext t
    exact normalizedZ_eq φ ψ hX lam δ z q t
  rw [he]
  exact scaled_iterated_norm _
    ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_id.prodMk contDiff_const))
    n δ z _ (norm_phase _)

theorem normalizedQ_derivative_norm (φ ψ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {X : ℝ} (hX : X ≠ 0) (n : ℕ) (lam δ z q : ℝ) :
    ‖iteratedDeriv n (normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ)) 0‖ =
      |δ|^n * ‖iteratedDeriv n (fun q => kernel φ ψ X lam z q) q‖ := by
  have he : normalizedQ φ ψ (z,q,X⁻¹,lam*δ,δ) =
      fun t => kernel φ ψ X lam z (q+δ*t) *
        Complex.exp (-(2*Real.pi*I*((lam * U z q X⁻¹ : ℝ) : ℂ))) := by
    ext t
    exact normalizedQ_eq φ ψ hX lam δ z q t
  rw [he]
  exact scaled_iterated_norm _
    ((kernel_smooth φ ψ hφ hψ X lam).comp (contDiff_const.prodMk contDiff_id))
    n δ q _ (norm_phase _)

end FoldKer800806

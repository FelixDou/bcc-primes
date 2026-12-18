import DirtyDefs

/-! Prototype. Separation step of the paper 803-806 in
pairwise form: two integers `X₁ = D₁Z₁`, `X₂ = D₂Z₂` whose positions satisfy the ratio window and
whose `h` agree mod `p*` coincide, when (eq:sep) holds at this `T_f`. Stated against the frozen
`Dirty.Test2`. Uses `p* > e^{w_{i*}}` and nothing else from the bands. -/

namespace Dirty
namespace RawProto

open Reg Count

/-- `‖y‖ ≤ |y - m|` for every integer `m`. -/
theorem dZ_le (y : ℝ) (m : ℤ) : dZ y ≤ |y - m| := round_le y m

/-- Real core: two ratio windows `hₖ + (P - Xₖ p T) r ∈ [1/16, 16]` with `p ∣ h₁ - h₂` give
`‖(X₁-X₂) T r‖ ≤ 255/(16 p) < 100 e^{-w}` when `p > e^w`; so separation forces `X₁ = X₂`. -/
theorem sep_core (r w : ℝ) (p : ℕ) (P T X1 X2 h1 h2 : ℤ) (hp : Real.exp w < p)
    (hb1 : (1 : ℝ) / 16 ≤ h1 + ((P - X1 * p * T : ℤ) : ℝ) * r ∧
      (h1 : ℝ) + ((P - X1 * p * T : ℤ) : ℝ) * r ≤ 16)
    (hb2 : (1 : ℝ) / 16 ≤ h2 + ((P - X2 * p * T : ℤ) : ℝ) * r ∧
      (h2 : ℝ) + ((P - X2 * p * T : ℤ) : ℝ) * r ≤ 16)
    (hdiv : (p : ℤ) ∣ h1 - h2)
    (hsep : X1 ≠ X2 → 100 * Real.exp (-w) ≤ dZ (((X1 - X2 : ℤ) : ℝ) * T * r)) : X1 = X2 := by
  by_contra hne
  have hs := hsep hne
  obtain ⟨m, hm⟩ := hdiv
  have hpos : (0 : ℝ) < p := lt_trans (Real.exp_pos w) hp
  have hm' : (h1 : ℝ) - h2 = p * m := by exact_mod_cast hm
  have e : (p : ℝ) * (((X1 - X2 : ℤ) : ℝ) * T * r - m) =
      -((h1 + ((P - X1 * p * T : ℤ) : ℝ) * r) - (h2 + ((P - X2 * p * T : ℤ) : ℝ) * r)) := by
    push_cast
    linear_combination hm'
  have hdiff : |(p : ℝ) * (((X1 - X2 : ℤ) : ℝ) * T * r - m)| ≤ 255 / 16 := by
    rw [e, abs_neg, abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  have h3 : dZ (((X1 - X2 : ℤ) : ℝ) * T * r) ≤ 255 / 16 / p := by
    calc dZ _ ≤ |((X1 - X2 : ℤ) : ℝ) * T * r - m| := dZ_le _ m
      _ = |(p : ℝ) * (((X1 - X2 : ℤ) : ℝ) * T * r - m)| / p := by
          rw [abs_mul, abs_of_pos hpos]; field_simp
      _ ≤ 255 / 16 / p := by gcongr
  have h4 : 255 / 16 / (p : ℝ) < 100 * Real.exp (-w) := by
    rw [div_lt_iff₀ hpos, Real.exp_neg]
    have hinv : 0 < (Real.exp w)⁻¹ := inv_pos.2 (Real.exp_pos w)
    have h5 : (Real.exp w)⁻¹ * Real.exp w = 1 := inv_mul_cancel₀ (Real.exp_pos w).ne'
    have h6 : (Real.exp w)⁻¹ * Real.exp w < (Real.exp w)⁻¹ * p := mul_lt_mul_of_pos_left hp hinv
    nlinarith
  linarith

/-- "A good state allows at most one integer `DZ` in each residue window" (line 805), against the
frozen `Test2`: for a state satisfying `Test2` and nonempty `I` there is an exceptional set of the
frozen weight such that, for every `T_f`-tuple `x` outside it, every prime `p > e^{w_{i*}}`, every `P`
and all omission products `D₁, D₂` and `Z`-tuples `y₁, y₂`, two ratio windows with `h₁ ≡ h₂ (mod p)`
force `D₁ ∏ y₁ = D₂ ∏ y₂`. -/
theorem sep_window (X : Data) (t : State (setup X)) (h2 : Test2 X t)
    (I : Finset (Fin X.K)) (hI : I.Nonempty) :
    ∃ E ⊆ TfTuples X I,
      (∑ x ∈ E, ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), ((x i : ℝ) * Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x ∈ TfTuples X I, x ∉ E → ∀ p : ℕ, Real.exp (X.w (I.max' hI)) < p →
        ∀ (P h1 h2 : ℤ) (Dd1 Dd2 : ℕ) (y1 y2 : Fin X.K → ℕ),
          IsOmission X (grp t) Dd1 → IsOmission X (grp t) Dd2 →
          y1 ∈ ZTuples X I (I.max' hI) → y2 ∈ ZTuples X I (I.max' hI) →
          ((1 : ℝ) / 16 ≤ h1 + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ∧
            (h1 : ℝ) + ((P - ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ≤ 16) →
          ((1 : ℝ) / 16 ≤ h2 + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ∧
            (h2 : ℝ) + ((P - ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) * p * ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ)
              * rz X t ≤ 16) →
          (p : ℤ) ∣ h1 - h2 → Dd1 * ∏ i, y1 i = Dd2 * ∏ i, y2 i := by
  obtain ⟨E, hEsub, hEw, hE⟩ := h2 I hI
  refine ⟨E, hEsub, hEw, ?_⟩
  intro x hx hxE p hp P h1 h2 Dd1 Dd2 y1 y2 hD1 hD2 hy1 hy2 hb1 hb2 hdiv
  have key := sep_core (rz X t) (X.w (I.max' hI)) p P ((∏ i, x i : ℕ) : ℤ)
    ((Dd1 * ∏ i, y1 i : ℕ) : ℤ) ((Dd2 * ∏ i, y2 i : ℕ) : ℤ) h1 h2 hp hb1 hb2 hdiv
    (by
      intro hne
      have hne' : Dd1 * ∏ i, y1 i ≠ Dd2 * ∏ i, y2 i := fun h => hne (by rw [h])
      have := hE x hx hxE Dd1 Dd2 hD1 hD2 y1 hy1 y2 hy2 hne'
      simpa [Int.cast_sub, Int.cast_natCast] using this)
  exact_mod_cast key

end RawProto
end Dirty

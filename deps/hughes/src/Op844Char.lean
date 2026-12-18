import MajFoldPlan

/-!
Proof of the frozen `ArcsFold.ArcsMJ.CharExpand` (the paper line 1041).

S is the set of all six-tuples of Dirichlet characters modulo q, and
c χ = φ(q)^(-6) Σ_v f v ∏_i χ_i((v_i)⁻¹).
Six-fold orthogonality comes from the one-variable relation
`DirichletCharacter.sum_char_inv_mul_char_eq` and `Fintype.prod_sum`.
-/

namespace Op844Char

open scoped BigOperators

noncomputable section

/-- The tensor value ∏_i χ_i(u_i) on six units. -/
def tens {q : ℕ} (χ : Fin 6 → DirichletCharacter ℂ q) (u : Fin 6 → (ZMod q)ˣ) : ℂ :=
  ∏ i : Fin 6, χ i (u i : ZMod q)

lemma tens_norm {q : ℕ} (χ : Fin 6 → DirichletCharacter ℂ q) (u : Fin 6 → (ZMod q)ˣ) :
    ‖tens χ u‖ = 1 := by
  simp only [tens, norm_prod, DirichletCharacter.unit_norm_eq_one, Finset.prod_const_one]

/-- One variable: Σ_χ χ(v⁻¹) χ(u) = [v = u] φ(q). -/
lemma orth1 (q : ℕ) [NeZero q] (v u : (ZMod q)ˣ) :
    (∑ ψ : DirichletCharacter ℂ q, ψ ((v⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ (u : ZMod q)) =
      if v = u then ((q.totient : ℕ) : ℂ) else 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit (u : ZMod q)
  rw [ZMod.inv_coe_unit] at h
  rw [h]
  by_cases hvu : v = u
  · rw [ite_eq_left hvu, ite_eq_left (by rw [hvu])]
  · rw [ite_eq_right hvu, ite_eq_right (fun h' => hvu (Units.ext h'))]

/-- Six variables: Σ_χ tens χ v⁻¹ * tens χ u = [v = u] φ(q)^6. -/
lemma orth6 (q : ℕ) [NeZero q] (v u : Fin 6 → (ZMod q)ˣ) :
    (∑ χ : Fin 6 → DirichletCharacter ℂ q, tens χ (fun i => (v i)⁻¹) * tens χ u) =
      if v = u then ((q.totient : ℕ) : ℂ) ^ (6 : ℕ) else 0 := by
  have hsplit : ∀ χ : Fin 6 → DirichletCharacter ℂ q,
      tens χ (fun i => (v i)⁻¹) * tens χ u =
        ∏ i : Fin 6, (χ i (((v i)⁻¹ : (ZMod q)ˣ) : ZMod q) * χ i (u i : ZMod q)) := by
    intro χ
    simp only [tens, Finset.prod_mul_distrib]
  simp only [hsplit]
  rw [← Fintype.prod_sum (fun (i : Fin 6) (ψ : DirichletCharacter ℂ q) =>
    ψ (((v i)⁻¹ : (ZMod q)ˣ) : ZMod q) * ψ (u i : ZMod q))]
  simp only [orth1]
  by_cases hvu : v = u
  · subst hvu
    simp
  · rw [ite_eq_right hvu]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ u i := Function.ne_iff.mp hvu
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The coefficient. -/
def coef (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (χ : Fin 6 → DirichletCharacter ℂ q) :
    ℂ :=
  (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ * ∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)

lemma totient_pos' (q : ℕ) [NeZero q] : 0 < q.totient :=
  Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))

lemma card_units6 (q : ℕ) [NeZero q] :
    Fintype.card (Fin 6 → (ZMod q)ˣ) = q.totient ^ (6 : ℕ) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card_units_eq_totient]

lemma expand (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (u : Fin 6 → (ZMod q)ˣ) :
    f u = ∑ χ : Fin 6 → DirichletCharacter ℂ q, coef q f χ * tens χ u := by
  have hT : ((q.totient : ℕ) : ℂ) ^ (6 : ℕ) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (totient_pos' q).ne')
  have step : (∑ χ : Fin 6 → DirichletCharacter ℂ q, coef q f χ * tens χ u) =
      (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ * ∑ v : Fin 6 → (ZMod q)ˣ,
        f v * ∑ χ : Fin 6 → DirichletCharacter ℂ q, tens χ (fun i => (v i)⁻¹) * tens χ u := by
    simp only [coef, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [step]
  simp only [orth6, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have key : ∀ z : ℂ, z = (((q.totient : ℕ) : ℂ) ^ (6 : ℕ))⁻¹ *
      (z * ((q.totient : ℕ) : ℂ) ^ (6 : ℕ)) := by
    intro z
    rw [mul_comm z, ← mul_assoc, inv_mul_cancel₀ hT, one_mul]
  exact key (f u)

lemma coef_norm (q : ℕ) [NeZero q] (f : (Fin 6 → (ZMod q)ˣ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1)
    (χ : Fin 6 → DirichletCharacter ℂ q) : ‖coef q f χ‖ ≤ 1 := by
  have hTpos : (0 : ℝ) < ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) :=
    pow_pos (Nat.cast_pos.mpr (totient_pos' q)) _
  have hsum : ‖∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)‖ ≤
      ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) := by
    calc ‖∑ v : Fin 6 → (ZMod q)ˣ, f v * tens χ (fun i => (v i)⁻¹)‖
        ≤ ∑ v : Fin 6 → (ZMod q)ˣ, ‖f v * tens χ (fun i => (v i)⁻¹)‖ := norm_sum_le _ _
      _ ≤ ∑ _v : Fin 6 → (ZMod q)ˣ, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro v _
          rw [norm_mul, tens_norm, mul_one]
          exact hf v
      _ = ((q.totient : ℕ) : ℝ) ^ (6 : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, card_units6, nsmul_eq_mul, mul_one,
            Nat.cast_pow]
  rw [coef, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hTpos, mul_one]
  exact hsum

lemma card_le (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (Fin 6 → DirichletCharacter ℂ q)).card ≤ q ^ (6 : ℕ) := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hc]
  exact Nat.pow_le_pow_left (Nat.totient_le q) 6

theorem charExpand : ArcsFold.ArcsMJ.CharExpand := by
  intro q hq f hf
  have : NeZero q := ⟨by omega⟩
  refine ⟨Finset.univ, coef q f, card_le q, fun χ _ => coef_norm q f hf χ, fun u => ?_⟩
  exact expand q f u

end

end Op844Char

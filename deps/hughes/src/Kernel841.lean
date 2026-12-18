import MajFoldPlan

open scoped BigOperators
open MeasureTheory Complex
namespace FrozenKernel841

/-- Positive scaling, with the exact outer Mellin phase of step (4). -/
theorem scale_power (u v D s t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 < D) :
    ((u / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
        ((v / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I) =
      (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I) *
        (D : ℂ) ^ (-((s : ℂ) * I)) := by
  rw [ofReal_div, ofReal_div, div_cpow_ofReal_nonneg hu hD.le,
    div_cpow_ofReal_nonneg hv hD.le, div_mul_div_comm,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hD.ne'), cpow_neg]
  have he : (t : ℂ) * I + ((s - t : ℝ) : ℂ) * I = (s : ℂ) * I := by
    push_cast
    ring
  rw [he, div_eq_mul_inv]

/-- The support interval for the inversion input, including all endpoints. -/
theorem support_interval (b m k Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M)
    (hN : 0 < N) (hb : 1 ≤ b / Y ∧ b / Y ≤ 4)
    (hm : M < m ∧ m ≤ 2 * M) (hk : N < k ∧ k ≤ 2 * N) :
    1 ≤ b * m * k / (Y * (M * N)) ∧ b * m * k / (Y * (M * N)) ≤ 16 := by
  have hb1 : Y ≤ b := by simpa using (le_div_iff₀ hY).mp hb.1
  have hb4 : b ≤ 4 * Y := (div_le_iff₀ hY).mp hb.2
  have hD : 0 < Y * (M * N) := mul_pos hY (mul_pos hM hN)
  have hb0 : 0 ≤ b := le_trans hY.le hb1
  have hm0 : 0 ≤ m := le_trans hM.le hm.1.le
  have hk0 : 0 ≤ k := le_trans hN.le hk.1.le
  have hlow : Y * M * N ≤ b * m * k := by gcongr <;> linarith
  have hhigh : b * m * k ≤ (4 * Y) * (2 * M) * (2 * N) := by
    gcongr <;> linarith
  constructor
  · apply (le_div_iff₀ hD).mpr
    nlinarith [hlow]
  · apply (div_le_iff₀ hD).mpr
    nlinarith [hhigh]

/-- Fubini consequences are conclusions, with no pointwise slice assumption. -/
theorem fubini_conclusions (J : ℝ → ℝ → ℂ)
    (hJ : Integrable (fun p : ℝ × ℝ => J p.1 p.2)) :
    (∀ᵐ s : ℝ, Integrable (J s)) ∧
      Integrable (fun s : ℝ => ∫ t : ℝ, J s t) :=
  ⟨hJ.prod_right_ae, hJ.integral_prod_left⟩

/-- Exact finite linear exchange, even when individual slices at exceptional s
are not integrable. Product-space integrability suffices. -/
theorem finite_exchange {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (J : ι → ℝ → ℝ → ℂ)
    (hJ : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => J i p.1 p.2)) :
    Integrable (fun p : ℝ × ℝ => ∑ i ∈ S, c i * J i p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (fun t : ℝ => ∑ i ∈ S, c i * J i s t)) ∧
      Integrable (fun s : ℝ => ∫ t : ℝ, ∑ i ∈ S, c i * J i s t) ∧
      (∫ s : ℝ, ∫ t : ℝ, ∑ i ∈ S, c i * J i s t) =
        ∑ i ∈ S, c i * ∫ s : ℝ, ∫ t : ℝ, J i s t := by
  have hc : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => c i * J i p.1 p.2) :=
    fun i hi => (hJ i hi).const_mul (c i)
  have hsum := integrable_finsetSum S hc
  refine ⟨hsum, hsum.prod_right_ae, hsum.integral_prod_left, ?_⟩
  rw [← integral_prod _ hsum]
  change (∫ p : ℝ × ℝ, ∑ i ∈ S, c i * J i p.1 p.2) = _
  rw [integral_finsetSum S hc]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_const_mul]
  congr 1
  exact integral_prod _ (hJ i hi)

/-- Natural dpoly range equals the signed range of QMaj. No support premise
is hidden in the conversion; M >= 0 is sufficient. -/
theorem sum_nat_int (M : ℝ) (hM : 0 ≤ M) (f : ℤ → ℂ) :
    (∑ n ∈ Finset.Icc (1 : ℕ) ⌊2 * M⌋₊, f n) =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, f m := by
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    constructor
    · exact_mod_cast hn.1
    · rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 2 * M)]
      exact_mod_cast hn.2
  · intro a ha b hb hab
    exact_mod_cast hab
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hmn : 0 ≤ m := by omega
    refine ⟨m.toNat, ?_, Int.toNat_of_nonneg hmn⟩
    rw [Finset.mem_Icc]
    constructor
    · omega
    · have hf := hm.2
      rw [← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 2 * M)] at hf
      omega
  · intros
    rfl


open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ

/-- The character is applied to the whole squarefree product, not to a radical
with multiplicities silently discarded. q=0 and q=1 are both allowed here. -/
theorem sig_mul_char (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ)
    (n : ℕ) (hn : Squarefree n) :
    sig (fun p => ξ p * χ (p : ZMod q)) n = sig ξ n * χ (n : ZMod q) := by
  simp only [sig, Finset.prod_mul_distrib]
  congr 1
  rw [← map_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]

theorem sig_conj_mul_char (q : ℕ) (χ : DirichletCharacter ℂ q) (ξ : ℕ → ℂ)
    (n : ℕ) (hn : Squarefree n) :
    sig (fun p => (starRingEnd ℂ) (ξ p) * χ (p : ZMod q)) n =
      (starRingEnd ℂ) (sig ξ n) * χ (n : ZMod q) := by
  rw [sig_mul_char q χ _ n hn]
  simp only [sig, map_prod]

noncomputable def bCoeff (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (b : Tup X) : ℂ :=
  sig ρ (aval b) * (η ((aval b : ℝ) / Y) : ℂ) *
    Complex.exp (2 * Real.pi * I * ((μ * (aval b : ℝ) / Y : ℝ) : ℂ))

noncomputable def mCoeff (q d : ℕ) (χ : DirichletCharacter ℂ q)
    (α : ℤ → ℂ) (m : ℤ) : ℂ :=
  if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q then
    α m * χ ((m.toNat / d : ℕ) : ZMod q) else 0

/-- The literal signed-integer expansion of Qp. This identity needs no size or
support assumptions on the coefficients and no positivity of Vb or Y. -/
theorem Qp_expand (X : Data) (Y M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (q d : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    Qp X Y η μ ρ M N q d χm χk α β t =
      ((((∏ i : Fin X.K, Vb X i) * Y * M * N : ℝ) : ℂ))⁻¹ *
        ∑ b : Tup X, ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
          ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            bCoeff X Y η μ ρ b * mCoeff q d χm α m * (β k * χk (k : ZMod q)) *
              (aval b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) *
                (k : ℂ) ^ ((t : ℂ) * I) := by
  classical
  have hm : ArcsFold.ArcsMV.dpoly ⌊2 * M⌋₊
      (fun m : ℕ => if d ∣ m ∧ Nat.Coprime (m / d) q then α m * χm (m / d : ℕ) else 0) t =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, mCoeff q d χm α m * (m : ℂ) ^ ((t : ℂ) * I) := by
    rw [ArcsFold.ArcsMV.dpoly, ← sum_nat_int M hM]
    simp only [mCoeff, Int.toNat_natCast, Int.cast_natCast]
  have hk : ArcsFold.ArcsMV.dpoly ⌊2 * N⌋₊ (fun k : ℕ => β k * χk k) t =
      ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, (β k * χk (k : ZMod q)) * (k : ℂ) ^ ((t : ℂ) * I) := by
    rw [ArcsFold.ArcsMV.dpoly, ← sum_nat_int N hN]
    simp only [Int.cast_natCast]
  have hprod :
      (∑ b : Tup X, bCoeff X Y η μ ρ b * (aval b : ℂ) ^ ((t : ℂ) * I)) *
      (∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, mCoeff q d χm α m * (m : ℂ) ^ ((t : ℂ) * I)) *
      (∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋, (β k * χk (k : ZMod q)) * (k : ℂ) ^ ((t : ℂ) * I)) =
      ∑ b : Tup X, ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
        ∑ k ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          bCoeff X Y η μ ρ b * mCoeff q d χm α m * (β k * χk (k : ZMod q)) *
            (aval b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) *
              (k : ℂ) ^ ((t : ℂ) * I) := by
    rw [mul_assoc]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [← hprod, Qp, Bl, Mal, Nbe, hm, hk]
  change _ = _ * (((∑ b : Tup X, bCoeff X Y η μ ρ b * (aval b : ℂ) ^ ((t : ℂ) * I)) * _) * _)
  simp only [bCoeff, ofReal_mul, mul_inv_rev]
  ring

/-- Inversion may be required only where the coefficient is nonzero. This
avoids demanding w in [1,16] for inactive indices of the original six sums. -/
theorem supported_inversion {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (w v : ι → ℝ) (F : ℝ → ℝ → ℂ) (X : ℝ) (K : ℝ → ℝ → ℂ)
    (hsupp : ∀ i ∈ S, c i ≠ 0 → 1 ≤ w i ∧ w i ≤ 16 ∧ 1 ≤ v i ∧ v i ≤ 16)
    (hfit : ∀ u v : ℝ, 1 ≤ u → u ≤ 16 → 1 ≤ v → v ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / X) p.1 *
        (u : ℂ) ^ ((p.2 : ℂ) * I) * (v : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      K u v = (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
        F (t / X) s * (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H : ℝ → ℝ → ℂ := fun s t => ∑ i ∈ S, c i *
      (F (t / X) s * (w i : ℂ) ^ ((t : ℂ) * I) * (v i : ℂ) ^ (((s - t : ℝ) : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
      (∑ i ∈ S, c i * K (w i) (v i)) = (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H s t := by
  classical
  let J : ι → ℝ → ℝ → ℂ := fun i s t => F (t / X) s *
    (w i : ℂ) ^ ((t : ℂ) * I) * (v i : ℂ) ^ (((s - t : ℝ) : ℂ) * I)
  have hJ : ∀ i ∈ S, Integrable (fun p : ℝ × ℝ => c i * J i p.1 p.2) := by
    intro i hi
    by_cases hc : c i = 0
    · simp only [hc, zero_mul]
      exact integrable_zero _ _ _
    · obtain ⟨hw1,hw16,hv1,hv16⟩ := hsupp i hi hc
      exact (hfit (w i) (v i) hw1 hw16 hv1 hv16).1.const_mul (c i)
  have hex := finite_exchange S (fun _ => (1 : ℂ)) (fun i s t => c i * J i s t) hJ
  simp only [one_mul] at hex
  refine ⟨hex.1, hex.2.1, hex.2.2.1, ?_⟩
  change (∑ i ∈ S, c i * K (w i) (v i)) =
    (X : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, ∑ i ∈ S, c i * J i s t
  rw [hex.2.2.2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hc : c i = 0
  · simp [hc]
  · obtain ⟨hw1,hw16,hv1,hv16⟩ := hsupp i hi hc
    rw [(hfit (w i) (v i) hw1 hw16 hv1 hv16).2]
    simp only [integral_const_mul, J]
    ring

abbrev Triple (X : Data) := Tup X × ℤ × ℤ

noncomputable def triples (X : Data) (M N : ℝ) : Finset (Triple X) :=
  Finset.univ ×ˢ (Finset.Icc (1 : ℤ) ⌊2 * M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2 * N⌋)

noncomputable def tripleCoeff (X : Data) (Y : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (q d : ℕ) (χm χk : DirichletCharacter ℂ q)
    (α β : ℤ → ℂ) (z : Triple X) : ℂ :=
  bCoeff X Y η μ ρ z.1 * mCoeff q d χm α z.2.1 * (β z.2.2 * χk (z.2.2 : ZMod q))

noncomputable def tripleValue (X : Data) (z : Triple X) : ℝ :=
  (aval z.1 : ℝ) * (z.2.1 : ℝ) * (z.2.2 : ℝ)

noncomputable def normalizer (X : Data) (Y M N : ℝ) : ℂ :=
  (((∏ i : Fin X.K, Vb X i) * Y * M * N : ℝ) : ℂ)

theorem triple_power (b : ℕ) (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) (t : ℝ) :
    (((b : ℝ) * (m : ℝ) * (k : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) =
      (b : ℂ) ^ ((t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) * (k : ℂ) ^ ((t : ℂ) * I) := by
  have hmR : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (mul_nonneg (Nat.cast_nonneg b) hmR) hkR,
    ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg b) hmR]
  simp only [ofReal_natCast, ofReal_intCast]

theorem Qp_packed (X : Data) (Y M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (η : ℝ → ℝ) (μ : ℝ) (ρ : ℕ → ℂ) (q d : ℕ)
    (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ) (t : ℝ) :
    Qp X Y η μ ρ M N q d χm χk α β t =
      (normalizer X Y M N)⁻¹ * ∑ z ∈ triples X M N,
        tripleCoeff X Y η μ ρ q d χm χk α β z *
          (tripleValue X z : ℂ) ^ ((t : ℂ) * I) := by
  classical
  rw [Qp_expand X Y M N hM hN]
  congr 1
  simp only [triples, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro k hk
  have hm0 : 0 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
  have hk0 : 0 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [tripleCoeff, tripleValue, triple_power _ _ _ hm0 hk0]
  ring

theorem triple_nonneg (X : Data) (M N : ℝ) (z : Triple X) (hz : z ∈ triples X M N) :
    0 ≤ tripleValue X z := by
  have h := Finset.mem_product.mp hz
  have hmk := Finset.mem_product.mp h.2
  have hm : 0 ≤ z.2.1 := by have := (Finset.mem_Icc.mp hmk.1).1; omega
  have hk : 0 ≤ z.2.2 := by have := (Finset.mem_Icc.mp hmk.2).1; omega
  have hmR : 0 ≤ (z.2.1 : ℝ) := by exact_mod_cast hm
  have hkR : 0 ≤ (z.2.2 : ℝ) := by exact_mod_cast hk
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmR) hkR

theorem triple_support (X : Data) (Y M N : ℝ) (η : ℝ → ℝ) (μ : ℝ)
    (ρ : ℕ → ℂ) (q d : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ)
    (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η y = 0)
    (hα : ∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ : ∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (z : Triple X) (hc : tripleCoeff X Y η μ ρ q d χm χk α β z ≠ 0) :
    1 ≤ tripleValue X z / (Y * (M * N)) ∧ tripleValue X z / (Y * (M * N)) ≤ 16 := by
  have hc' := mul_ne_zero_iff.mp hc
  have hbc := (mul_ne_zero_iff.mp hc'.1).1
  have hmc := (mul_ne_zero_iff.mp hc'.1).2
  have hβc := (mul_ne_zero_iff.mp hc'.2).1
  have hαc : α z.2.1 ≠ 0 := by
    intro ha
    simp [mCoeff, ha] at hmc
  have hηc : η ((aval z.1 : ℝ) / Y) ≠ 0 := by
    intro he
    simp [bCoeff, he] at hbc
  have he : 1 ≤ (aval z.1 : ℝ) / Y ∧ (aval z.1 : ℝ) / Y ≤ 4 := by
    constructor
    · by_contra h
      exact hηc (hη _ (Or.inl (lt_of_not_ge h)))
    · by_contra h
      exact hηc (hη _ (Or.inr (lt_of_not_ge h)))
  exact support_interval _ _ _ _ _ _ hY hM hN he (hα _ hαc) (hβ _ hβc)

/-- Pure finite tensor identity before any integration. -/
theorem tensor_powers {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (c : ι → ℂ) (d : κ → ℂ) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ j ∈ T, 0 ≤ v j)
    (D s t : ℝ) (hD : 0 < D) (F : ℂ) :
    (∑ z ∈ S ×ˢ T, (c z.1 * d z.2) *
      (F * ((u z.1 / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
        ((v z.2 / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I))) =
      F * (∑ i ∈ S, c i * (u i : ℂ) ^ ((t : ℂ) * I)) *
        (∑ j ∈ T, d j * (v j : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) *
          (D : ℂ) ^ (-((s : ℂ) * I)) := by
  classical
  calc
    _ = (F * (D : ℂ) ^ (-((s : ℂ) * I))) *
        ∑ i ∈ S, ∑ j ∈ T,
          (c i * (u i : ℂ) ^ ((t : ℂ) * I)) *
            (d j * (v j : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by
      rw [Finset.sum_product]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hp := scale_power (u i) (v j) D s t (hu i hi) (hv j hj) hD
      calc
        _ = (c i * d j) * F *
            (((u i / D : ℝ) : ℂ) ^ ((t : ℂ) * I) *
              ((v j / D : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by ring
        _ = _ := by rw [hp]; ring
    _ = _ := by rw [← Finset.sum_mul_sum]; ring

/-- The actual product H equals the normalized supported tensor. No fit or
integration premise occurs here. Coefficients on primes are still arbitrary. -/
theorem Qp_tensor (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (η : ℝ → ℝ) (μ₁ μ₂ : ℝ) (ρ₁ ρ₂ : ℕ → ℂ) (q d₁ d₂ : ℕ)
    (χm χk χr χs : DirichletCharacter ℂ q) (α₁ β₁ α₂ β₂ : ℤ → ℂ)
    (F : ℝ → ℝ → ℂ) (s t : ℝ) :
    F (t / (M * N)) s *
      Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
      Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
        ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)) =
    (normalizer X Y M N)⁻¹ ^ (2 : ℕ) *
      ∑ z ∈ triples X M N ×ˢ triples X M N,
        (tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
          tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2) *
        (F (t / (M * N)) s *
          ((tripleValue X z.1 / (Y * (M * N)) : ℝ) : ℂ) ^ ((t : ℂ) * I) *
          ((tripleValue X z.2 / (Y * (M * N)) : ℝ) : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) := by
  rw [Qp_packed X Y M N hM.le hN.le, Qp_packed X Y M N hM.le hN.le]
  rw [tensor_powers _ _ _ _ _ _ (triple_nonneg X M N) (triple_nonneg X M N)
    _ _ _ (mul_pos hY (mul_pos hM hN))]
  ring

/-- KernelSum with the six indices packed into two triples and with arbitrary
prime coefficients and phases. This proves all H-integrability conclusions.
The final literal draft requires only unpacking and the two sig-character rules. -/
theorem Qp_kernel (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (hZ : normalizer X Y M N ≠ 0) (η : ℝ → ℝ) (μ₁ μ₂ : ℝ) (ρ₁ ρ₂ : ℕ → ℂ)
    (q d₁ d₂ : ℕ) (χm χk χr χs : DirichletCharacter ℂ q)
    (α₁ β₁ α₂ β₂ : ℤ → ℂ) (F : ℝ → ℝ → ℂ) (K : ℝ → ℝ → ℂ)
    (hη : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η y = 0)
    (hα₁ : ∀ m : ℤ, α₁ m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ₁ : ∀ k : ℤ, β₁ k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (hα₂ : ∀ m : ℤ, α₂ m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hβ₂ : ∀ k : ℤ, β₂ k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N)
    (hfit : ∀ u v : ℝ, 1 ≤ u → u ≤ 16 → 1 ≤ v → v ≤ 16 →
      Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
        (u : ℂ) ^ ((p.2 : ℂ) * I) * (v : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
      K u v = ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
        F (t / (M * N)) s * (u : ℂ) ^ ((t : ℂ) * I) * (v : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) :
    let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
      Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
      Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
        ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
    Integrable (fun p : ℝ × ℝ => H p.1 p.2) ∧
      (∀ᵐ s : ℝ, Integrable (H s)) ∧ Integrable (fun s : ℝ => ∫ t : ℝ, H s t) ∧
      (∑ z ∈ triples X M N ×ˢ triples X M N,
        (tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
          tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2) *
        K (tripleValue X z.1 / (Y * (M * N))) (tripleValue X z.2 / (Y * (M * N)))) =
      (normalizer X Y M N) ^ (2 : ℕ) * ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, H s t := by
  classical
  let S := triples X M N ×ˢ triples X M N
  let c : Triple X × Triple X → ℂ := fun z =>
    tripleCoeff X Y η μ₁ ρ₁ q d₁ χm χk α₁ β₁ z.1 *
      tripleCoeff X Y η μ₂ ρ₂ q d₂ χr χs α₂ β₂ z.2
  let w : Triple X × Triple X → ℝ := fun z => tripleValue X z.1 / (Y * (M * N))
  let v : Triple X × Triple X → ℝ := fun z => tripleValue X z.2 / (Y * (M * N))
  have hsupp : ∀ z ∈ S, c z ≠ 0 → 1 ≤ w z ∧ w z ≤ 16 ∧ 1 ≤ v z ∧ v z ≤ 16 := by
    intro z hz hc
    obtain ⟨hc1,hc2⟩ := mul_ne_zero_iff.mp hc
    have h1 := triple_support X Y M N η μ₁ ρ₁ q d₁ χm χk α₁ β₁
      hY hM hN hη hα₁ hβ₁ z.1 hc1
    have h2 := triple_support X Y M N η μ₂ ρ₂ q d₂ χr χs α₂ β₂
      hY hM hN hη hα₂ hβ₂ z.2 hc2
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  let J : ℝ → ℝ → ℂ := fun s t => ∑ z ∈ S, c z *
    (F (t / (M * N)) s * (w z : ℂ) ^ ((t : ℂ) * I) *
      (v z : ℂ) ^ (((s - t : ℝ) : ℂ) * I))
  have hex := supported_inversion S c w v F (M * N) K hsupp hfit
  let H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
    Qp X Y η μ₁ ρ₁ M N q d₁ χm χk α₁ β₁ t *
    Qp X Y η μ₂ ρ₂ M N q d₂ χr χs α₂ β₂ (s - t) *
      ((Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))
  have hH : ∀ s t, H s t = (normalizer X Y M N)⁻¹ ^ (2 : ℕ) * J s t := by
    intro s t
    exact Qp_tensor X Y M N hY hM hN η μ₁ μ₂ ρ₁ ρ₂ q d₁ d₂ χm χk χr χs
      α₁ β₁ α₂ β₂ F s t
  have hi : Integrable (fun p : ℝ × ℝ => H p.1 p.2) := by
    have hJi : Integrable (fun p : ℝ × ℝ => J p.1 p.2) := hex.1
    have h := hJi.const_mul ((normalizer X Y M N)⁻¹ ^ (2 : ℕ))
    exact h.congr (Filter.Eventually.of_forall (fun p => (hH p.1 p.2).symm))
  refine ⟨hi, hi.prod_right_ae, hi.integral_prod_left, ?_⟩
  have hJ : ∀ s t, J s t = (normalizer X Y M N) ^ (2 : ℕ) * H s t := by
    intro s t
    rw [hH, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hZ, one_pow, one_mul]
  calc
    _ = ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ, J s t := hex.2.2.2
    _ = ((M * N : ℝ) : ℂ)⁻¹ *
        ∫ s : ℝ, ∫ t : ℝ, (normalizer X Y M N) ^ (2 : ℕ) * H s t := by
      simp_rw [hJ]
    _ = _ := by simp only [integral_const_mul]; ring

theorem move_fourth {A B C D : Type*} (SA : Finset A) (SB : Finset B)
    (SC : Finset C) (SD : Finset D) (f : A → B → C → D → ℂ) :
    (∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, ∑ d ∈ SD, f a b c d) =
      ∑ d ∈ SD, ∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, f a b c d := by
  conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

set_option maxHeartbeats 400000 in
/-- Unpack the two triples into the exact six-fold sum in the frozen statement. -/
theorem packed_literal (X : Data) (Y M N : ℝ) (hY : 0 < Y) (hM : 0 < M) (hN : 0 < N)
    (η ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ) (q d d' : ℕ)
    (χa χb χm χk χr χs : DirichletCharacter ℂ q) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (hsq : ∀ a : Tup X, Squarefree (aval a)) :
    (∑ z ∈ triples X M N ×ˢ triples X M N,
      (tripleCoeff X Y η ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
        q d χm χk α β z.1 *
       tripleCoeff X Y η (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
        q d' χr χs (fun m => (starRingEnd ℂ) (α m)) (fun n => (starRingEnd ℂ) (β n)) z.2) *
      ((ψ (-((M * N) * (tripleValue X z.1 / (Y * (M * N)) -
        tripleValue X z.2 / (Y * (M * N)))) / (ν : ℝ)) : ℂ) *
        Complex.exp (2 * Real.pi * I * ((lam * ((M * N) *
          (tripleValue X z.1 / (Y * (M * N)) - tripleValue X z.2 / (Y * (M * N)))) : ℝ) : ℂ)))) =
    (∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((η ((aval a : ℝ) / Y) * η ((aval b : ℝ) / Y) : ℝ) : ℂ) *
        χa (aval a : ZMod q) * χb (aval b : ZMod q) *
        Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * aval b / Y : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * aval a / Y : ℝ) : ℂ)) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ ss ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
              d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q then
              let t0 : ℤ := (aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
                χm ((m.toNat / d : ℕ) : ZMod q) * χk (kk : ZMod q) *
                χr ((r.toNat / d' : ℕ) : ZMod q) * χs (ss : ZMod q) *
                (ψ (-(((t0 : ℝ) / Y) / (ν : ℝ))) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * t0 / Y : ℝ) : ℂ))
            else 0) := by
  classical
  simp only [triples, Finset.sum_product]
  rw [move_fourth]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro kk hkk
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro ss hss
  simp only [tripleCoeff, bCoeff, mCoeff, tripleValue,
    sig_conj_mul_char q χb ξ _ (hsq b), sig_mul_char q χa ξ _ (hsq a)]
  have hkern : (M * N) *
      ((aval b : ℝ) * m * kk / (Y * (M * N)) - (aval a : ℝ) * r * ss / (Y * (M * N))) =
      (((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y := by
    push_cast
    field_simp
  have hphase : lam *
      ((M * N) * ((aval b : ℝ) * m * kk / (Y * (M * N)) -
        (aval a : ℝ) * r * ss / (Y * (M * N)))) =
      lam * (((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y := by
    rw [hkern]
    ring
  rw [hphase, hkern]
  have hψ : -((((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y) / (ν : ℝ) =
      -(((((aval b : ℤ) * m * kk - (aval a : ℤ) * r * ss : ℤ) : ℝ) / Y) / (ν : ℝ)) := by ring
  rw [hψ]
  by_cases hd : d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q
  · rw [ite_eq_left hd]
    by_cases hd' : d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q
    · have hab : d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
          d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q := ⟨hd.1, hd.2, hd'.1, hd'.2⟩
      rw [ite_eq_left hd', ite_eq_left hab]
      simp only [ofReal_mul]
      ring
    · have hab : ¬(d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
          d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q) := fun h => hd' h.2.2
      rw [ite_eq_right hd', ite_eq_right hab]
      ring
  · have hab : ¬(d ∣ m.toNat ∧ Nat.Coprime (m.toNat / d) q ∧
        d' ∣ r.toNat ∧ Nat.Coprime (r.toNat / d') q) := fun h => hd ⟨h.1, h.2.1⟩
    rw [ite_eq_right hd, ite_eq_right hab]
    ring

/-- the paper lines 1043-1066: the frozen KernelSum, with no additional hypotheses. -/
theorem kernelSum : ArcsFold.ArcsMJ.KernelSum := by
  classical
  intro X Y M N η ψ ν lam q d d' χa χb χm χk χr χs ξ α β F
    hY hM hN _hν _hq _hd _hdq _hd' _hdq' hV hsq hη hα hβ hF hfit
  have hprod : 0 < ∏ i : Fin X.K, Vb X i := Finset.prod_pos (fun i _ => hV i)
  have hZ : normalizer X Y M N ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos (mul_pos (mul_pos hprod hY) hM) hN).ne'
  have hαc : ∀ m : ℤ, (starRingEnd ℂ) (α m) ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := by
    intro m hm
    apply hα m
    intro h
    exact hm (by simp [h])
  have hβc : ∀ k : ℤ, (starRingEnd ℂ) (β k) ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N := by
    intro k hk
    apply hβ k
    intro h
    exact hk (by simp [h])
  let K : ℝ → ℝ → ℂ := fun u v =>
    (ψ (-((M * N) * (u - v)) / (ν : ℝ)) : ℂ) *
      Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (u - v)) : ℝ) : ℂ))
  have hp := Qp_kernel X Y M N hY hM hN hZ η ((ν : ℝ) * lam) (-(ν : ℝ) * lam)
    (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
    (fun p => ξ p * χa (p : ZMod q)) q d d' χm χk χr χs
    α β (fun m => (starRingEnd ℂ) (α m)) (fun k => (starRingEnd ℂ) (β k))
    F K hη hα hβ hαc hβc hfit
  refine ⟨hF, ?_, hp.1, hp.2.1, hp.2.2.1, ?_⟩
  · intro w w' hw1 hw16 hw'1 hw'16
    have hj := (hfit w w' hw1 hw16 hw'1 hw'16).1
    exact ⟨hj, hj.prod_right_ae, hj.integral_prod_left⟩
  · rw [← packed_literal X Y M N hY hM hN η ψ ν lam q d d' χa χb χm χk χr χs ξ α β hsq]
    change (∑ z ∈ triples X M N ×ˢ triples X M N, _ * K _ _) = _
    rw [hp.2.2.2]
    simp only [normalizer, ofReal_mul]
    ring


end FrozenKernel841

import PairH

/-!
# Proof of `EnginePairPlan.H` (node n26; the paper lines 1013-1015)

(a) From `Engine.H` (c) on the finite set of states over `T`, with `f_T = restr T f`:
`Re ⟨f_T, 𝔅^R f_T⟩_* = C_*^2 Re (f_T^* 𝔅^R f_T)` (the pairing is the conjugate of the quadratic form, and
`C_*^2` is real), `Re (f_T^* 𝔅^R f_T) ≤ tr_T · ∑_{x over T} |f x|^2` (Engine.H (c)),
`∑_{x over T} |f x|^2 ≤ #_T S^2`, and `tr_T ≥ 0` (Engine.H nonnegativity at the unit vectors).
(b) Fibres of `posA`: the states over one position `P` inject (by their list) into the lists `G` with `IsG`
and every prime dividing `P_1`; these inject (by `G ↦ (G_i)_i`) into `∏_i powersetCard (J+1) S_i` with
`S_i` the sites of band `i` whose prime divides `P_1`; `#S_i ≤ ω(P_1) ≤ log_2 P_1 ≤ log_2 ⌊16 A⌋`
(`2^ω(n) ≤ ∏_{p ∣ n} p ≤ n`), and `C(s, J+1) ≤ s^(J+1)`.
Fresh namespace `PairHPf`; nothing of the frozen files is restated.
-/

namespace PairHPf

open Reg Count Dirty EngineRoot EnginePair EnginePairPlan Matrix

/-! ## (a) -/

/-- The real part of the pairing is `C_*^2` times the real part of the quadratic form. -/
theorem pair_re (X : Data) {A B : ℝ} (N : Matrix (AState X A B) (AState X A B) ℂ)
    (g : AState X A B → ℂ) :
    (pairStar X N g).re = C (setup X) ^ 2 * (star g ⬝ᵥ (N *ᵥ g)).re := by
  have hs : (∑ x : AState X A B, g x * (starRingEnd ℂ) (∑ y : AState X A B, N x y * g y)).re =
      (star g ⬝ᵥ (N *ᵥ g)).re := by
    simp only [dotProduct, mulVec, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
    ring
  unfold pairStar
  rw [Complex.re_ofReal_mul, hs]

/-- The diagonal of the quadratic form at a unit vector. -/
theorem quad_single {ι : Type} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ) (i : ι) :
    star (Pi.single i (1 : ℂ)) ⬝ᵥ (N *ᵥ Pi.single i 1) = N i i := by
  rw [Matrix.mulVec_single_one]
  simp [dotProduct, Pi.single_apply]

open Classical in
theorem partA (hE : Engine.H) (X : Data) (A B : ℝ)
    (M : Matrix (AState X A B) (AState X A B) ℂ) (R : ℕ) (T : Set Vec) (S : ℝ)
    (f : AState X A B → ℂ) (hR : 1 ≤ R) (hf : ∀ x, ‖f x‖ ≤ S) :
    (pairStar X ((M * Mᴴ) ^ R) (restr T f)).re ≤
      C (setup X) ^ 2 * trOver X A B T ((M * Mᴴ) ^ R) * (nOver X A B T : ℝ) * S ^ 2 := by
  classical
  obtain ⟨hmain, -⟩ := hE
  -- the trace over `T` is nonnegative
  have hdiag : ∀ i : AState X A B, 0 ≤ (((M * Mᴴ) ^ R) i i).re := by
    intro i
    have h := hmain (AState X A B) M (Pi.single i 1) (Pi.single i 1) R hR
    dsimp only at h
    obtain ⟨-, -, -, -, hnn, -⟩ := h
    rw [quad_single] at hnn
    exact hnn
  have htr : 0 ≤ trOver X A B T ((M * Mᴴ) ^ R) := by
    unfold trOver
    exact Finset.sum_nonneg (fun i _ => hdiag i)
  -- the spectral step on the states over `T`
  have h := hmain (AState X A B) M (restr T f) (restr T f) R hR
  dsimp only at h
  obtain ⟨-, -, hc, -⟩ := h
  have hc' := hc (Finset.univ.filter (fun x : AState X A B => posA x ∈ T)) (by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [restr, hi])
  have hsq : ∑ i ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), ‖restr T f i‖ ^ 2 ≤
      (nOver X A B T : ℝ) * S ^ 2 := by
    unfold nOver
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [restr, hi, ite_true]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
  have hC2 : 0 ≤ C (setup X) ^ 2 := sq_nonneg _
  rw [pair_re]
  have htr' : trOver X A B T ((M * Mᴴ) ^ R) =
      ∑ i ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), (((M * Mᴴ) ^ R) i i).re := rfl
  calc C (setup X) ^ 2 * (star (restr T f) ⬝ᵥ (((M * Mᴴ) ^ R) *ᵥ restr T f)).re
      ≤ C (setup X) ^ 2 * (trOver X A B T ((M * Mᴴ) ^ R) *
          ∑ i ∈ Finset.univ.filter (fun x : AState X A B => posA x ∈ T), ‖restr T f i‖ ^ 2) := by
        rw [htr']
        exact mul_le_mul_of_nonneg_left hc' hC2
    _ ≤ C (setup X) ^ 2 * (trOver X A B T ((M * Mᴴ) ^ R) * ((nOver X A B T : ℝ) * S ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hC2
        exact mul_le_mul_of_nonneg_left hsq htr
    _ = C (setup X) ^ 2 * trOver X A B T ((M * Mᴴ) ^ R) * (nOver X A B T : ℝ) * S ^ 2 := by
        ring

/-! ## (b) -/

open Classical in
/-- The lists over a position `P`: `IsG`, and every prime of the list divides `P_1`. -/
noncomputable def validG (X : Data) (P : Vec) : Finset (Finset (Site X)) :=
  (Finset.univ : Finset (Finset (Site X))).filter
    (fun G => IsG (setup X) G ∧ ∀ q ∈ G, ((val q : ℕ) : ℤ) ∣ P.1)

open Classical in
/-- The sites of band `i` whose prime divides `P_1`. -/
noncomputable def bandDiv (X : Data) (P : Vec) (i : Fin X.K) : Finset (Site X) :=
  (Finset.univ : Finset (Site X)).filter (fun q => q.1 = i ∧ ((val q : ℕ) : ℤ) ∣ P.1)

theorem bandDiv_card_le (X : Data) (P : Vec) (hP : 1 ≤ P.1) (i : Fin X.K) :
    (bandDiv X P i).card ≤ (P.1.toNat).primeFactors.card := by
  classical
  have hm : ((P.1.toNat : ℕ) : ℤ) = P.1 := Int.toNat_of_nonneg (by omega)
  apply Finset.card_le_card_of_injOn (fun q : Site X => val q)
  · intro q hq
    have hq' := Finset.mem_coe.1 hq
    simp only [bandDiv, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    obtain ⟨-, hdvd⟩ := hq'
    simp only [Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨?_, ?_, ?_⟩
    · have h2 := q.2.2
      simp only [Dirty.P, Finset.mem_filter] at h2
      exact h2.2
    · rw [← hm] at hdvd
      exact Int.natCast_dvd_natCast.mp hdvd
    · omega
  · intro q hq q' hq' hval
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.1
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.1
    obtain ⟨i1, p1, hp1⟩ := q
    obtain ⟨i2, p2, hp2⟩ := q'
    try dsimp only at h1 h2 hval
    subst h1
    subst h2
    simp only [val] at hval
    subst hval
    rfl

theorem card_primeFactors_le_log (m : ℕ) (hm : m ≠ 0) : m.primeFactors.card ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem validG_card_le (X : Data) (P : Vec) (hP : 1 ≤ P.1) (N : ℕ) (hPN : P.1.toNat ≤ N) :
    (validG X P).card ≤ (Nat.log 2 N) ^ (X.K * (X.J + 1)) := by
  classical
  have hband : ∀ i, (bandDiv X P i).card ≤ Nat.log 2 N := fun i =>
    (bandDiv_card_le X P hP i).trans
      ((card_primeFactors_le_log _ (by omega)).trans (Nat.log_mono_right hPN))
  have hinj : (validG X P).card ≤
      (Fintype.piFinset (fun i : Fin X.K => (bandDiv X P i).powersetCard (X.J + 1))).card := by
    apply Finset.card_le_card_of_injOn
      (fun G : Finset (Site X) => fun i : Fin X.K => G.filter (fun q => q.1 = i))
    · intro G hG
      have hG' := Finset.mem_coe.1 hG
      simp only [validG, Finset.mem_filter, Finset.mem_univ, true_and] at hG'
      obtain ⟨hIsG, hdvd⟩ := hG'
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_powersetCard]
      intro i
      refine ⟨?_, ?_⟩
      · intro q hq
        rw [Finset.mem_filter] at hq
        simp only [bandDiv, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq.2, hdvd q hq.1⟩
      · exact hIsG i
    · intro G _ G' _ hGG'
      ext q
      have h := congrFun hGG' q.1
      have h2 := Finset.ext_iff.1 h q
      simpa using h2
  rw [Fintype.card_piFinset] at hinj
  calc (validG X P).card ≤ ∏ i : Fin X.K, ((bandDiv X P i).powersetCard (X.J + 1)).card := hinj
    _ = ∏ i : Fin X.K, (bandDiv X P i).card.choose (X.J + 1) := by
        simp only [Finset.card_powersetCard]
    _ ≤ ∏ i : Fin X.K, (bandDiv X P i).card ^ (X.J + 1) :=
        Finset.prod_le_prod (fun i _ => Nat.choose_le_pow _ _)
    _ ≤ ∏ _i : Fin X.K, (Nat.log 2 N) ^ (X.J + 1) :=
        Finset.prod_le_prod (fun i _ => Nat.pow_le_pow_left (hband i) _)
    _ = (Nat.log 2 N) ^ (X.K * (X.J + 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

open Classical in
theorem partB (X : Data) (A B : ℝ) (T : Set Vec) (hA : 1 ≤ A) :
    (nOver X A B T : ℝ) ≤
      (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) *
        Real.logb 2 (16 * A) ^ (X.K * (X.J + 1)) := by
  set N : ℕ := ⌊16 * A⌋₊ with hN
  set m0 : ℕ := Nat.log 2 N with hm0
  have hbox : ∀ P ∈ boxPts A B, 1 ≤ P.1 ∧ P.1.toNat ≤ N := by
    intro P hP
    unfold boxPts at hP
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hP
    obtain ⟨⟨⟨hlo, hhi⟩, -⟩, -⟩ := hP
    have h1 : (1 : ℝ) ≤ (P.1 : ℝ) :=
      le_trans hA (le_trans (Int.le_ceil A) (by exact_mod_cast hlo))
    have h1' : (1 : ℤ) ≤ P.1 := by exact_mod_cast h1
    refine ⟨h1', ?_⟩
    have h2 : (P.1 : ℝ) ≤ 16 * A := Int.le_floor.mp hhi
    apply Nat.le_floor
    have hm : ((P.1.toNat : ℕ) : ℤ) = P.1 := Int.toNat_of_nonneg (by omega)
    have h3 : ((P.1.toNat : ℕ) : ℝ) = (P.1 : ℝ) := by exact_mod_cast hm
    rw [h3]
    exact h2
  have hmain : nOver X A B T ≤
      m0 ^ (X.K * (X.J + 1)) * ((boxPts A B).filter (fun P => P ∈ T)).card := by
    unfold nOver
    apply Finset.card_le_mul_card_image_of_maps_to (f := (posA : AState X A B → Vec))
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨x.1.1.2, hx.2⟩
    · intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨hPbox, -⟩ := hP
      obtain ⟨hP1, hPN⟩ := hbox P hPbox
      refine le_trans ?_ (validG_card_le X P hP1 N hPN)
      apply Finset.card_le_card_of_injOn (grpA : AState X A B → Finset (Site X))
      · intro x hx
        have hx' := Finset.mem_coe.1 hx
        rw [Finset.mem_filter] at hx'
        obtain ⟨-, hxP⟩ := hx'
        rw [Finset.mem_coe]
        simp only [validG, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨x.2.1, ?_⟩
        intro q hq
        have h4 := x.2.2 q hq
        rw [← hxP]
        exact h4
      · intro x hx y hy hxy
        have hx' := Finset.mem_coe.1 hx
        have hy' := Finset.mem_coe.1 hy
        rw [Finset.mem_filter] at hx' hy'
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact hx'.2.trans hy'.2.symm
        · exact hxy
  have hfl : N ≠ 0 := by
    rw [hN]
    exact (Nat.floor_pos.mpr (by linarith)).ne'
  have h2 : 2 ^ m0 ≤ N := Nat.pow_log_le_self 2 hfl
  have h3 : (2 : ℝ) ^ m0 ≤ 16 * A := by
    have h4 : ((2 ^ m0 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    have h5 : (N : ℝ) ≤ 16 * A := Nat.floor_le (by linarith)
    push_cast at h4
    linarith
  have hm0le : (m0 : ℝ) ≤ Real.logb 2 (16 * A) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith : (0 : ℝ) < 16 * A)]
    rw [Real.rpow_natCast]
    exact h3
  have hcast : (nOver X A B T : ℝ) ≤ ((m0 : ℝ) ^ (X.K * (X.J + 1))) *
      (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) := by
    exact_mod_cast hmain
  calc (nOver X A B T : ℝ) ≤ ((m0 : ℝ) ^ (X.K * (X.J + 1))) *
        (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) := hcast
    _ ≤ (Real.logb 2 (16 * A)) ^ (X.K * (X.J + 1)) *
        (((boxPts A B).filter (fun P => P ∈ T)).card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm0le _
    _ = _ := by ring

/-- `EnginePairPlan.H` (node n26). -/
theorem main : EnginePairPlan.H :=
  ⟨fun hE X A B M R T S f hR hf => partA hE X A B M R T S f hR hf,
   fun X A B T hA => partB X A B T hA⟩

end PairHPf

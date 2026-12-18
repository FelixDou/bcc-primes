import JN530Base

/-!
# unit, part 2: the two arithmetic states of the joint non-vacuity witness

For one band (`K = 1`), lists are given by finite sets of band primes (`mkG`). With band primes
`b < a ≤ 2b` and a set `C` of `J` further band primes, product `D`, and an integer `t ≥ 1`:
* `sa = (P, G)` with `P = (uP, uP + 1)`, `uP = D b (a t - 1)`, `G = C ∪ {b}`;
* `sb = (Q, G')` with `Q = (uQ, uQ + 1)`, `uQ = D a (b t - 1)`, `G' = C ∪ {a}`;
* the box is `A = uQ`, `B = uQ + 1`; `det(P, Q) = D (a - b)`;
* at `Y = b`, `d0 = D` the raw entry is `edgeC ≠ 0`, and every completion of `P` has
 `c ≡ -1 (mod uP)`, so the first test fails at the omission product `D` and `ℓ = 1`.
-/

namespace JointNonvac530

open Reg Count Dirty Engine EngineRoot

section Sites

variable (J : ℕ) (w : ℝ)

theorem fin_eq (i i' : Fin (dataW J w).K) : i = i' := by
  apply Fin.ext
  have h1 : (i : ℕ) < 1 := i.isLt
  have h2 : (i' : ℕ) < 1 := i'.isLt
  omega

/-- The only band index. -/
def i0 : Fin (dataW J w).K := ⟨0, show 0 < 1 by norm_num⟩

theorem mem_P_of_band {p : ℕ} (hp : p ∈ bandW w) (i : Fin (dataW J w).K) :
    p ∈ P (dataW J w) i := by
  unfold P
  apply Finset.mem_filter.mpr
  exact ⟨hp, prime_of_mem_bandW hp⟩

/-- The site of a band prime. -/
noncomputable def siteOf (p : ℕ) (hp : p ∈ P (dataW J w) (i0 J w)) : Site (dataW J w) := ⟨i0 J w, ⟨p, hp⟩⟩

theorem val_inj : Function.Injective (fun q : Site (dataW J w) => val q) := by
  rintro ⟨i, p, hp⟩ ⟨i', p', hp'⟩ h
  obtain rfl : i = i' := fin_eq J w i i'
  simp only [val] at h
  subst h
  rfl

/-- The list of the sites whose primes lie in `T`. -/
noncomputable def mkG (T : Finset ℕ) : Finset (Site (dataW J w)) :=
  Finset.univ.filter (fun q => val q ∈ T)

theorem mem_mkG (T : Finset ℕ) (q : Site (dataW J w)) : q ∈ mkG J w T ↔ val q ∈ T := by
  simp [mkG]

theorem image_mkG (T : Finset ℕ) (hT : T ⊆ bandW w) :
    (mkG J w T).image (fun q => val q) = T := by
  ext p
  simp only [Finset.mem_image, mem_mkG]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    exact ⟨siteOf J w p (mem_P_of_band J w (hT hp) (i0 J w)), hp, rfl⟩

theorem card_mkG (T : Finset ℕ) (hT : T ⊆ bandW w) : (mkG J w T).card = T.card := by
  have h := Finset.card_image_of_injective (mkG J w T) (val_inj J w)
  rw [image_mkG J w T hT] at h
  exact h.symm

theorem prod_mkG (T : Finset ℕ) (hT : T ⊆ bandW w) :
    ∏ q ∈ mkG J w T, val q = ∏ p ∈ T, p := by
  have h := Finset.prod_image (f := fun p : ℕ => p) (s := mkG J w T) (g := fun q => val q)
    (fun _ _ _ _ hqq' => val_inj J w hqq')
  rw [image_mkG J w T hT] at h
  exact h.symm

theorem mkG_inter (T T' : Finset ℕ) : mkG J w T ∩ mkG J w T' = mkG J w (T ∩ T') := by
  ext q
  simp [mkG]

theorem mkG_sdiff (T T' : Finset ℕ) : mkG J w T \ mkG J w T' = mkG J w (T \ T') := by
  ext q
  simp [mkG]

theorem filter_band (G : Finset (Site (dataW J w))) (i : Fin (dataW J w).K) :
    G.filter (fun q => q.1 = i) = G :=
  Finset.filter_true_of_mem (fun q _ => fin_eq J w _ _)

theorem isG_mkG (T : Finset ℕ) (hT : T ⊆ bandW w) (hc : T.card = J + 1) :
    IsG (setup (dataW J w)) (mkG J w T) := by
  intro i
  have h : (mkG J w T).filter (fun q => (setup (dataW J w)).band q = i) = mkG J w T :=
    Finset.filter_true_of_mem (fun _ _ => fin_eq J w _ _)
  rw [h]
  exact (card_mkG J w T hT).trans hc

theorem joined_mkG (T T' : Finset ℕ) (hT : T ∩ T' ⊆ bandW w) (hc : (T ∩ T').card = J) :
    JoinedG (dataW J w) (mkG J w T) (mkG J w T') := by
  intro i
  change ((mkG J w T ∩ mkG J w T').filter (fun q => q.1 = i)).card = J
  rw [filter_band, mkG_inter, card_mkG J w _ hT, hc]

theorem omission_mkG (T : Finset ℕ) (hT : T ⊆ bandW w) (p : ℕ) (hp : p ∈ T) :
    IsOmission (dataW J w) (mkG J w T) (∏ q ∈ T.erase p, q) := by
  let o : Fin (dataW J w).K → Site (dataW J w) :=
    fun _ => siteOf J w p (mem_P_of_band J w (hT hp) (i0 J w))
  refine ⟨o, fun i => ⟨?_, fin_eq J w _ _⟩, ?_⟩
  · exact (mem_mkG J w T _).mpr hp
  · have hset : mkG J w T \ Finset.univ.image o = mkG J w (T.erase p) := by
      ext q
      rw [Finset.mem_sdiff, mem_mkG, mem_mkG, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hqT, hqo⟩
        refine ⟨fun hqp => hqo ⟨i0 J w, Finset.mem_univ _, val_inj J w ?_⟩, hqT⟩
        exact hqp.symm
      · rintro ⟨hqp, hqT⟩
        refine ⟨hqT, ?_⟩
        rintro ⟨i, -, hi⟩
        apply hqp
        rw [← hi]
        rfl
    rw [hset, prod_mkG J w _ (fun x hx => hT (Finset.mem_of_mem_erase hx))]

end Sites

/-! ## The two states -/

/-- `D = ∏ C`. -/
def Dp (C : Finset ℕ) : ℕ := ∏ p ∈ C, p

/-- First coordinate of `Q` (and the scale `A`): `uQ = D a (b t - 1)`. -/
def uQ (D a b t : ℕ) : ℤ := (D : ℤ) * a * ((b : ℤ) * t - 1)

/-- First coordinate of `P`: `uP = D b (a t - 1)`. -/
def uP (D a b t : ℕ) : ℤ := (D : ℤ) * b * ((a : ℤ) * t - 1)

/-- The kernel data at `Y = b`, `d0 = D`, with the frozen cutoffs of n21. -/
noncomputable def kernW (b D : ℕ) (cmp : ℤ → ℂ) : Kern :=
  ⟨(b : ℝ), (D : ℝ), nonvacEta461, nonvacPsi461, cmp⟩

theorem det_PQ (D a b t : ℕ) :
    det (uP D a b t, uP D a b t + 1) (uQ D a b t, uQ D a b t + 1) = (D : ℤ) * ((a : ℤ) - b) := by
  unfold det uP uQ
  ring

theorem prim_succ (U : ℤ) : Primitive (U, U + 1) := by
  show Int.gcd U (U + 1) = 1
  exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-1, 1, by ring⟩

open Classical in
theorem mem_boxPts_int (U V : ℤ) (z : Vec) (h1 : U ≤ z.1) (h2 : z.1 ≤ 16 * U) (h3 : V ≤ z.2)
    (h4 : z.2 ≤ 2 * V) (hp : Primitive z) : z ∈ boxPts (U : ℝ) (V : ℝ) := by
  unfold boxPts
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have e1 : (16 : ℝ) * (U : ℝ) = ((16 * U : ℤ) : ℝ) := by push_cast; ring
  have e2 : (2 : ℝ) * (V : ℝ) = ((2 * V : ℤ) : ℝ) := by push_cast; ring
  rw [e1, e2, Int.ceil_intCast, Int.ceil_intCast, Int.floor_intCast, Int.floor_intCast]
  exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hp⟩

section Ineq

variable (D a b t : ℕ) (hD : 1 ≤ D) (hb : 2 ≤ b) (hab : b < a) (ht : 1 ≤ t)
include hD hb hab ht

theorem uQ_ge_t : (t : ℤ) ≤ uQ D a b t := by
  unfold uQ
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have h1 : (t : ℤ) ≤ (b : ℤ) * t - 1 := by nlinarith
  have h2 : (1 : ℤ) ≤ (D : ℤ) * a := by nlinarith
  have h3 : (0 : ℤ) ≤ (b : ℤ) * t - 1 := by linarith
  nlinarith

theorem box_P : (uP D a b t, uP D a b t + 1) ∈
    boxPts (uQ D a b t : ℝ) ((uQ D a b t + 1 : ℤ) : ℝ) := by
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hab' : (b : ℤ) + 1 ≤ a := by exact_mod_cast hab
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hdiff : uP D a b t - uQ D a b t = (D : ℤ) * ((a : ℤ) - b) := by unfold uP uQ; ring
  have hbt : (1 : ℤ) ≤ (b : ℤ) * t - 1 := by nlinarith
  have hQa : (D : ℤ) * a ≤ uQ D a b t := by
    unfold uQ
    have : (0 : ℤ) ≤ (D : ℤ) * a := by nlinarith
    nlinarith
  have hDab : (D : ℤ) * ((a : ℤ) - b) ≤ (D : ℤ) * a := by nlinarith
  have hpos : (0 : ℤ) ≤ (D : ℤ) * ((a : ℤ) - b) := by nlinarith
  have hQ1 : (1 : ℤ) ≤ uQ D a b t := by nlinarith
  apply mem_boxPts_int _ _ _ _ _ _ _ (prim_succ _)
  · show uQ D a b t ≤ uP D a b t
    linarith
  · show uP D a b t ≤ 16 * uQ D a b t
    linarith
  · show uQ D a b t + 1 ≤ uP D a b t + 1
    linarith
  · show uP D a b t + 1 ≤ 2 * (uQ D a b t + 1)
    linarith

theorem box_Q : (uQ D a b t, uQ D a b t + 1) ∈
    boxPts (uQ D a b t : ℝ) ((uQ D a b t + 1 : ℤ) : ℝ) := by
  have h := uQ_ge_t D a b t hD hb hab ht
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  apply mem_boxPts_int _ _ _ _ _ _ _ (prim_succ _)
  · exact le_rfl
  · show uQ D a b t ≤ 16 * uQ D a b t
    linarith
  · exact le_rfl
  · show uQ D a b t + 1 ≤ 2 * (uQ D a b t + 1)
    linarith

end Ineq

theorem eta_one_of (z : ℝ) (h1 : 1 ≤ z) (h2 : z ≤ 4) : nonvacEta461 z = 1 := by
  unfold nonvacEta461
  rw [if_pos ⟨h1, h2⟩]

theorem psi_one_of (z : ℝ) (h : |z| ≤ 1) : nonvacPsi461 z = 1 := by
  unfold nonvacPsi461
  rw [if_pos h]

/-- The raw kernel value at the two states: `1`. -/
theorem psiRaw_eq_one (D a b t : ℕ) (cmp : ℤ → ℂ) (hD : 1 ≤ D) (hb : 1 ≤ b) (hab : b < a)
    (ha2 : a ≤ 2 * b) :
    PsiRawNu (kernW b D cmp) 1 (uP D a b t, uP D a b t + 1) (uQ D a b t, uQ D a b t + 1)
      D a b = 1 := by
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hdiv : (D : ℤ) ∣ (D : ℤ) * ((a : ℤ) - b) := dvd_mul_right _ _
  have hq : (D : ℤ) * ((a : ℤ) - b) / D = (a : ℤ) - b := Int.mul_ediv_cancel_left _ hD0
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have habr : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have ha2r : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast ha2
  have e1 : (kernW b D cmp).d0 / (D : ℝ) = 1 := div_self hDr.ne'
  have e2 : (if (kernW b D cmp).d0 ≤ (D : ℝ) ∧ (D : ℝ) < 2 * (kernW b D cmp).d0
      then (1 : ℝ) else 0) = 1 :=
    if_pos ⟨le_rfl, show (D : ℝ) < 2 * (D : ℝ) by linarith⟩
  have e3 : (kernW b D cmp).η ((a : ℝ) / (kernW b D cmp).Y) = 1 := by
    show nonvacEta461 ((a : ℝ) / (b : ℝ)) = 1
    apply eta_one_of
    · rw [le_div_iff₀ hbr]; linarith
    · rw [div_le_iff₀ hbr]; linarith
  have e4 : (kernW b D cmp).η ((b : ℝ) / (kernW b D cmp).Y) = 1 := by
    show nonvacEta461 ((b : ℝ) / (b : ℝ)) = 1
    rw [div_self hbr.ne']
    exact eta_one_of 1 le_rfl (by norm_num)
  have e5 : (kernW b D cmp).ψ1
      (-(((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (kernW b D cmp).Y) / ((1 : ℤ) : ℝ))) = 1 := by
    show nonvacPsi461 (-(((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (b : ℝ)) / ((1 : ℤ) : ℝ))) = 1
    apply psi_one_of
    have hfrac : 0 ≤ (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (b : ℝ) ∧
        (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / (b : ℝ) ≤ 1 := by
      push_cast
      constructor
      · apply div_nonneg _ hbr.le; linarith
      · rw [div_le_iff₀ hbr]; linarith
    rw [Int.cast_one, div_one, abs_neg, abs_of_nonneg hfrac.1]
    exact hfrac.2
  unfold PsiRawNu envNu
  rw [det_PQ, if_pos hdiv, hq, if_pos (one_mul ((a : ℤ) - b)).symm]
  rw [e1, e2, e3, e4, e5]
  norm_num

theorem Vb_pos (J : ℕ) (w : ℝ) (i : Fin (dataW J w).K) (b : ℕ) (hb : b ∈ bandW w) :
    0 < Vb (dataW J w) i := by
  unfold Vb
  apply Finset.sum_pos
  · intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    positivity
  · exact ⟨b, mem_P_of_band J w hb i⟩

theorem edgeC_ne_zero (J : ℕ) (w : ℝ) (b : ℕ) (hb : b ∈ bandW w) : edgeC (dataW J w) ≠ 0 := by
  unfold edgeC
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hV := Vb_pos J w i b hb
  have hJ : (0 : ℝ) < ((dataW J w).J : ℝ) + 1 := by positivity
  exact inv_ne_zero (mul_ne_zero hV.ne' hJ.ne')

/-- The distance bound that defeats the first test at every completion of `P = (U, U+1)`. -/
theorem dZ_completion (D U cP dP : ℤ) (hU : 0 < U) (hcd : U * dP - (U + 1) * cP = 1) :
    dZ (((1 : ℕ) : ℝ) * (D : ℝ) * (-((1 : ℤ) : ℝ) * (cP : ℝ) / (U : ℝ))) ≤ |(D : ℝ) / (U : ℝ)| := by
  have hUr : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hcdr : (U : ℝ) * dP - ((U : ℝ) + 1) * cP = 1 := by exact_mod_cast hcd
  have key : ((1 : ℕ) : ℝ) * (D : ℝ) * (-((1 : ℤ) : ℝ) * (cP : ℝ) / (U : ℝ)) -
      ((-(D * (dP - cP)) : ℤ) : ℝ) = (D : ℝ) / (U : ℝ) := by
    push_cast
    field_simp
    linear_combination (D : ℝ) * hcdr
  have h := dZ_le_sub_int (((1 : ℕ) : ℝ) * (D : ℝ) * (-((1 : ℤ) : ℝ) * (cP : ℝ) / (U : ℝ)))
    (-(D * (dP - cP)))
  rw [key] at h
  exact h

/-- Everything about the two states, for one band. -/
theorem states_exist (J : ℕ) (w : ℝ) (b a t : ℕ) (C : Finset ℕ)
    (hb : b ∈ bandW w) (ha : a ∈ bandW w) (hC : C ⊆ bandW w) (hCcard : C.card = J)
    (hab : b < a) (ha2 : a ≤ 2 * b) (hbC : b ∉ C) (haC : a ∉ C) (ht : 1 ≤ t)
    (cmp : ℤ → ℂ) :
    ∃ G : Finset (Site (dataW J w)), IsG (setup (dataW J w)) G ∧
      IsOmission (dataW J w) G (Dp C) ∧
      ∃ sa sb : AState (dataW J w) (uQ (Dp C) a b t : ℝ) ((uQ (Dp C) a b t + 1 : ℤ) : ℝ),
        kNuRaw (dataW J w) (kernW b (Dp C) cmp) 1 _ _ sa sb ≠ 0 ∧
        ¬ GoodA (dataW J w) (kernW b (Dp C) cmp) 1 (posA sa) (grpA sa) := by
  have hbp : b.Prime := prime_of_mem_bandW hb
  have hb2 : 2 ≤ b := hbp.two_le
  have hD : 1 ≤ Dp C := by
    unfold Dp
    apply Nat.one_le_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (prime_of_mem_bandW (hC hp)).ne_zero
  have hab' : a ≠ b := Nat.ne_of_gt hab
  have hT : insert b C ⊆ bandW w := Finset.insert_subset hb hC
  have hT' : insert a C ⊆ bandW w := Finset.insert_subset ha hC
  have hTT : insert b C ∩ insert a C = C := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h1.symm.trans h2) (Ne.symm hab')
      · exact h2
      · exact h1
      · exact h1
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  have hTd : insert b C \ insert a C = {b} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact h1
      · exact absurd h1 h3
    · rintro rfl
      exact ⟨Or.inl rfl, Ne.symm hab', hbC⟩
  have hT'd : insert a C \ insert b C = {a} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact h1
      · exact absurd h1 h3
    · rintro rfl
      exact ⟨Or.inl rfl, hab', haC⟩
  have hcT : (insert b C).card = J + 1 := by rw [Finset.card_insert_of_notMem hbC, hCcard]
  have hcT' : (insert a C).card = J + 1 := by rw [Finset.card_insert_of_notMem haC, hCcard]
  have hOm : IsOmission (dataW J w) (mkG J w (insert b C)) (Dp C) := by
    have h := omission_mkG J w (insert b C) hT b (Finset.mem_insert_self b C)
    rw [Finset.erase_insert hbC] at h
    exact h
  refine ⟨mkG J w (insert b C), isG_mkG J w _ hT hcT, hOm, ?_⟩
  have hdivP : ∀ q ∈ mkG J w (insert b C), ((val q : ℕ) : ℤ) ∣ uP (Dp C) a b t := by
    intro q hq
    rcases Finset.mem_insert.mp ((mem_mkG J w _ q).mp hq) with h | h
    · rw [h]
      exact ⟨(Dp C : ℤ) * ((a : ℤ) * t - 1), by unfold uP; ring⟩
    · have hd : (val q : ℤ) ∣ (Dp C : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ h)
      exact hd.trans ⟨(b : ℤ) * ((a : ℤ) * t - 1), by unfold uP; ring⟩
  have hdivQ : ∀ q ∈ mkG J w (insert a C), ((val q : ℕ) : ℤ) ∣ uQ (Dp C) a b t := by
    intro q hq
    rcases Finset.mem_insert.mp ((mem_mkG J w _ q).mp hq) with h | h
    · rw [h]
      exact ⟨(Dp C : ℤ) * ((b : ℤ) * t - 1), by unfold uQ; ring⟩
    · have hd : (val q : ℤ) ∣ (Dp C : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ h)
      exact hd.trans ⟨(a : ℤ) * ((b : ℤ) * t - 1), by unfold uQ; ring⟩
  let sa : AState (dataW J w) (uQ (Dp C) a b t : ℝ) ((uQ (Dp C) a b t + 1 : ℤ) : ℝ) :=
    ⟨(⟨(uP (Dp C) a b t, uP (Dp C) a b t + 1), box_P (Dp C) a b t hD hb2 hab ht⟩,
      mkG J w (insert b C)), isG_mkG J w _ hT hcT, hdivP⟩
  let sb : AState (dataW J w) (uQ (Dp C) a b t : ℝ) ((uQ (Dp C) a b t + 1 : ℤ) : ℝ) :=
    ⟨(⟨(uQ (Dp C) a b t, uQ (Dp C) a b t + 1), box_Q (Dp C) a b t hD hb2 hab ht⟩,
      mkG J w (insert a C)), isG_mkG J w _ hT' hcT', hdivQ⟩
  refine ⟨sa, sb, ?_, ?_⟩
  · -- the raw entry is `edgeC ≠ 0`
    have hJ : JoinedG (dataW J w) (grpA sa) (grpA sb) := by
      have hsub : insert b C ∩ insert a C ⊆ bandW w := by rw [hTT]; exact hC
      have hcard : (insert b C ∩ insert a C).card = J := by rw [hTT]; exact hCcard
      exact joined_mkG J w _ _ hsub hcard
    have hDp : DprodG (dataW J w) (grpA sa) (grpA sb) = Dp C := by
      show ∏ q ∈ mkG J w (insert b C) ∩ mkG J w (insert a C), val q = Dp C
      rw [mkG_inter, hTT, prod_mkG J w C hC]
      rfl
    have hap : aprodG (dataW J w) (grpA sa) (grpA sb) = a := by
      show ∏ q ∈ mkG J w (insert a C) \ mkG J w (insert b C), val q = a
      rw [mkG_sdiff, hT'd, prod_mkG J w {a} (Finset.singleton_subset_iff.mpr ha)]
      simp
    have hbp' : bprodG (dataW J w) (grpA sa) (grpA sb) = b := by
      show ∏ q ∈ mkG J w (insert b C) \ mkG J w (insert a C), val q = b
      rw [mkG_sdiff, hTd, prod_mkG J w {b} (Finset.singleton_subset_iff.mpr hb)]
      simp
    unfold kNuRaw
    rw [if_pos hJ, hDp, hap, hbp']
    show (edgeC (dataW J w) : ℂ) * PsiRawNu (kernW b (Dp C) cmp) 1
      (uP (Dp C) a b t, uP (Dp C) a b t + 1) (uQ (Dp C) a b t, uQ (Dp C) a b t + 1)
      (Dp C) a b ≠ 0
    rw [psiRaw_eq_one (Dp C) a b t cmp hD (by omega) hab ha2, mul_one]
    exact_mod_cast edgeC_ne_zero J w b hb
  · -- every completion of `P` fails the first test at `D`, `ℓ = 1`
    rintro ⟨cP, dP, hcd, h1, -⟩
    have hY1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hDr : (1 : ℝ) ≤ (Dp C : ℝ) := by exact_mod_cast hD
    have hl : ((1 : ℕ) : ℝ) ≤ (b : ℝ) ^ (0.2 : ℝ) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hY1 (by norm_num)
    have h1' := h1 (Dp C) hOm le_rfl (show ((Dp C : ℕ) : ℝ) < 2 * (Dp C : ℝ) by linarith)
      1 le_rfl hl
    -- `h1'` : b^(-0.7) < dZ (1 * D * r)
    have hU : 0 < uP (Dp C) a b t := by
      have h := uQ_ge_t (Dp C) a b t hD hb2 hab ht
      have hdiff : uP (Dp C) a b t - uQ (Dp C) a b t = (Dp C : ℤ) * ((a : ℤ) - b) := by
        unfold uP uQ; ring
      have hpos : (0 : ℤ) ≤ (Dp C : ℤ) * ((a : ℤ) - b) := by
        have : (0 : ℤ) ≤ (a : ℤ) - b := by
          have : (b : ℤ) < a := by exact_mod_cast hab
          linarith
        positivity
      have : (1 : ℤ) ≤ t := by exact_mod_cast ht
      linarith
    have hdz := dZ_completion (Dp C) (uP (Dp C) a b t) cP dP hU hcd
    have hUr : (0 : ℝ) < (uP (Dp C) a b t : ℝ) := by exact_mod_cast hU
    have hratio : |((Dp C : ℤ) : ℝ) / (uP (Dp C) a b t : ℝ)| ≤ 1 / (b : ℝ) := by
      rw [abs_of_nonneg (div_nonneg (by positivity) hUr.le)]
      rw [div_le_div_iff₀ hUr (by linarith)]
      have huP : (uP (Dp C) a b t : ℝ) = (Dp C : ℝ) * (b : ℝ) * ((a : ℝ) * (t : ℝ) - 1) := by
        unfold uP; push_cast; ring
      rw [huP]
      have hat : (1 : ℝ) ≤ (a : ℝ) * (t : ℝ) - 1 := by
        have ha1 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        nlinarith
      push_cast
      have hDb : (0 : ℝ) ≤ (Dp C : ℝ) * (b : ℝ) := by positivity
      nlinarith
    have hpow : 1 / (b : ℝ) ≤ (b : ℝ) ^ (-0.7 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hlt : (b : ℝ) ^ (-0.7 : ℝ) < (b : ℝ) ^ (-0.7 : ℝ) := by
      calc (b : ℝ) ^ (-0.7 : ℝ) < _ := h1'
        _ ≤ _ := hdz
        _ ≤ 1 / (b : ℝ) := hratio
        _ ≤ (b : ℝ) ^ (-0.7 : ℝ) := hpow
    exact lt_irrefl _ hlt

end JointNonvac530

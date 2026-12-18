import RootDecompDefs479

/-! Proof of the frozen closed pins `RootDecomp479.DefsPins` (node n49, RootDecompDefs479.lean,
sha256 1e5ce95a...). Proof only: every definition is imported from the frozen chain and none is
restated. Each conjunct is proved by its own lemma below, in the order of the frozen statement. -/

namespace RootDecompDefsProof500
open Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma boxT_one_card : (boxT 1).card = 9 := by
  simp [boxT]

lemma boxT_half : boxT (1/2) = {(0,0)} := by
  have h : ⌊(1/2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [boxT, h]; decide

lemma boxT_neg : boxT (-1) = ∅ := by
  have h : ⌊(-1 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  simp [boxT, h]

lemma wc_e1 : wc e1 = (0, 1) := by
  norm_num [wc, e1, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma wc_m35 : wc (-3, 5) = (1, -2) := by
  change wc (Int.negSucc 2, 5) = (1, -2)
  norm_num [wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma det_wc23 : det (2, 3) (wc (2, 3)) = 1 := by
  norm_num [Count.det, wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma rho_e1 (ν : ℤ) (r : ℝ) : rhoR ν r e1 = -((ν : ℝ) * r) := by
  rw [rhoR, wc_e1]; simp [tau, e1]

lemma rho_11 : rhoR 1 1 (1, 1) = 0 := by
  have hw : wc (1, 1) = (0, 1) := by
    norm_num [wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  rw [rhoR, hw]; simp [tau]

lemma cof32 : cOf (3, 2) = 1 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
lemma cof53 : cOf (5, 3) = 3 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
lemma cof17 : cOf (1, 7) = 0 := by
  simp [cOf]
lemma cof00 : cOf (0, 0) = -1 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma cof_spec : ∀ Q : Vec, 1 ≤ Q.1 → Primitive Q →
    0 ≤ cOf Q ∧ cOf Q < Q.1 ∧ ∃ d : ℤ, Q.1 * d - cOf Q * Q.2 = 1 := by
  rintro ⟨u, v⟩ hu hp
  simp only at hu ⊢
  have hu0 : u ≠ 0 := by omega
  have hb : (1 : ℤ) = u * Int.gcdA u v + v * Int.gcdB u v := by
    have h := Int.gcd_eq_gcd_ab u v
    rw [show Int.gcd u v = 1 from hp] at h
    exact_mod_cast h
  refine ⟨Int.emod_nonneg _ hu0, Int.emod_lt_of_pos _ (by omega), ?_⟩
  refine ⟨Int.gcdA u v - v * ((-(Int.gcdB u v)) / u), ?_⟩
  have he := Int.emod_def (-(Int.gcdB u v)) u
  simp only [cOf]
  rw [he]
  linear_combination -hb


/-! Filter lemmas with the decidability instance as an ordinary implicit argument, so that
rewriting unifies it with the (classical) instance inside the frozen definitions. -/
theorem mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem filter_true_of_mem' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α}
    (h : ∀ x ∈ s, p x) : @Finset.filter α p inst s = s := Finset.filter_true_of_mem h

theorem filter_eq_empty_iff' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} :
    @Finset.filter α p inst s = ∅ ↔ ∀ ⦃x⦄, x ∈ s → ¬ p x := Finset.filter_eq_empty_iff

lemma nodeSet_zero (X : Data) (ν : ℤ) : nodeSet X ν 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨⟨a, b⟩, G⟩ h
  obtain ⟨h1, -⟩ := Finset.mem_product.mp h
  obtain ⟨hb, hc⟩ := Finset.mem_filter.mp h1
  simp only [boxT, Int.floor_zero, neg_zero, Finset.mem_product, Finset.mem_Icc] at hb
  have ha : a = 0 := by omega
  have hb' : b = 0 := by omega
  subst ha hb'
  simp [Cnu, Primitive] at hc

lemma pathV_zero (X : Data) : PathV X 0 = (Fin 1 → Vec × Finset (Site X)) := rfl

lemma closedPaths_zero (X : Data) (ν : ℤ) (R : ℕ) : closedPaths X ν 0 R = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hp1 := (Finset.mem_filter.mp hp).1
  have h0 := Fintype.mem_piFinset.mp hp1 0
  rw [nodeSet_zero] at h0
  exact Finset.notMem_empty _ h0

lemma closed_const (X : Data) (ν : ℤ) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    (fun _ => (e1, G) : PathV X 0) ∈ closedPaths X ν 1 0 := by
  classical
  unfold closedPaths
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, rfl, rfl, ?_⟩
  · intro j
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      constructor
      · simp [boxT, e1]
      · simp [Cnu, Primitive, e1]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩
  · intro j; exact j.elim0

lemma stepW_zero (X : Data) (k : Kern) : stepW X {k with d0 := 0} e1 e1 ∅ ∅ = 0 := by
  simp [stepW, Psi, env]

lemma pathW_zero (X : Data) (k : Kern) (p : PathV X 0) : pathW X k 0 p = 1 := by
  rw [pathW]; exact Fin.prod_univ_zero _

lemma pathW_one (X : Data) (k : Kern) (p : PathV X 1) :
    pathW X k 1 p = stepW X k (p 0).1 (p 1).1 (p 0).2 (p 1).2 *
      star (stepW X k (p 2).1 (p 1).1 (p 2).2 (p 1).2) := by
  rw [pathW]
  show (∏ j : Fin 2, _) = _
  rw [Fin.prod_univ_two]
  rfl

lemma sitesOf_empty (X : Data) : sitesOf X 0 (fun _ => (e1, ∅)) = ∅ := by
  ext q; simp [sitesOf]

lemma coherent_empty (X : Data) : Coherent X 0 (fun _ => (e1, ∅)) := by
  intro j j' q hq
  exact absurd hq (Finset.notMem_empty _)

lemma inw1 : InW 1 1 (1, 1) := by norm_num [InW]
lemma inw2 : InW 1 1 (16, 2) := by norm_num [InW]
lemma inw3 : ¬ InW 1 1 (17, 2) := by norm_num [InW]
lemma inw4 : InW 0 0 (0, 0) := by norm_num [InW]

lemma test1_d0 (X : Data) (k : Kern) (G : Finset (Site X)) (r : ℝ) :
    Test1r X {k with d0 := 0} G r := by
  intro Dd _ _ hlt
  have h0 : (0 : ℝ) ≤ Dd := Nat.cast_nonneg Dd
  have hk : ({k with d0 := 0} : Kern).d0 = 0 := rfl
  rw [hk] at hlt
  linarith

lemma test2_empty (X : Data) (r : ℝ) : Test2r X ∅ r := by
  intro I hI
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · simp only [Finset.sum_empty]; exact (Real.exp_pos _).le
  · intro x _ _ Dd Dd' hD _
    obtain ⟨o, ho, _⟩ := hD
    obtain ⟨i, _⟩ := hI
    exact absurd (ho i).1 (Finset.notMem_empty _)

lemma gEr_e1 (A B s t0 r : ℝ) : gEr 1 A B s t0 r e1 = (A * s, B * t0) := by
  simp [gEr, tau, e1]

lemma vcond_box (X : Data) (k : Kern) (q : ℝ × ℝ × ℝ)
    (h1 : 1 ≤ q.1) (h2 : q.1 ≤ 16) (h3 : 1 ≤ q.2.1) (h4 : q.2.1 ≤ 2) :
    Vcond X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) q := by
  intro j
  refine ⟨?_, test1_d0 X k _ _, test2_empty X _⟩
  show InW 1 1 (gEr 1 1 1 q.1 q.2.1 q.2.2 e1)
  rw [gEr_e1]
  simp only [InW, one_mul, mul_one]
  exact ⟨h1, h2, h3, h4⟩

lemma vcond_single (X : Data) (k : Kern) :
    Vcond X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) (1, 1, 0) :=
  vcond_box X k _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma vset_single (X : Data) (k : Kern) :
    Vset X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = rootBox := by
  ext ⟨s, t0, r⟩
  simp only [Vset, Set.mem_ofPred_eq]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at h
  exact vcond_box X k _ h.1.1 h.1.2 h.2.1.1 h.2.1.2

lemma linecond_empty (X : Data) (ν : ℤ) (Q : Vec) : LineCond X ν 0 (fun _ => (e1, ∅)) Q := by
  intro j q hq
  exact absurd hq (Finset.notMem_empty _)

lemma boxPts11_card : (boxPts 1 1).card = 24 := by
  have e : boxPts 1 1 = (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter
      (fun z => Int.gcd z.1 z.2 = 1) := by
    ext z
    rw [boxPts, mem_filter', Finset.mem_filter]
    unfold Primitive
    norm_num
  rw [e]
  decide

lemma ncount_single (X : Data) (k : Kern) :
    Ncount X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 24 := by
  unfold Ncount
  rw [filter_true_of_mem', boxPts11_card]
  intro Q hQ
  obtain ⟨hprod, -⟩ := mem_filter'.mp hQ
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
  have ha1' : (1:ℝ) ≤ (Q.1:ℝ) := Int.ceil_le.mp ha1
  have ha2' : (Q.1:ℝ) ≤ 16 * 1 := Int.le_floor.mp ha2
  have hb1' : (1:ℝ) ≤ (Q.2:ℝ) := Int.ceil_le.mp hb1
  have hb2' : (Q.2:ℝ) ≤ 2 * 1 := Int.le_floor.mp hb2
  refine ⟨vcond_box X k _ ?_ ?_ ?_ ?_, linecond_empty X 1 Q⟩ <;> simp only [div_one] <;> linarith

lemma vol_rootBox : MeasureTheory.volume rootBox = 15 := by
  change (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

lemma mainN_single (X : Data) (k : Kern) :
    mainN X {k with d0 := 0} 1 1 1 0 (fun _ => (e1, ∅)) = 90 / Real.pi ^ 2 := by
  rw [mainN, vset_single, vol_rootBox, sitesOf_empty]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp
  field_simp
  norm_num

lemma pathBound_zero (ν : ℤ) (k : Kern) (A B T : ℝ) : PathBoundAt ν k A B T 0 := by
  intro s t0 r n z Dd a b _ _ _ _ hn1 hn2
  exfalso; omega

lemma nb1 : nbBound 0 0 0 0 = 6 := by decide
lemma nb2 : nbBound 1 1 1 1 = 9256 := by decide

lemma slab1 : slabErr 0 1 1 1 0 1 0 0 = 0 := by norm_num [slabErr]
lemma slab2 : slabErr 0 1 1 1 0 1 1 1 = 15 := by norm_num [slabErr]
lemma slab3 : slabErr 0 1 1 1 1 0 0 1 = 960 := by norm_num [slabErr]

lemma mass1 : massExpl 0 0 0 1 1 0 1 1 = 1 := by norm_num [massExpl]
lemma mass2 : massExpl 1 0 1 1 1 1 1 1 = 2916 := by norm_num [massExpl]

lemma primesOf_empty (X : Data) : primesOf X 0 (fun _ => (e1, ∅)) = ∅ := by
  rw [primesOf, sitesOf_empty]; rfl

lemma lambda_empty (X : Data) (q : ℕ) : lambdaOf X 0 (fun _ => (e1, ∅)) q = none := by
  unfold lambdaOf
  rw [dite_eq_right]
  rintro ⟨j, t, ht, _⟩
  exact absurd ht (Finset.notMem_empty _)

lemma mod1 : modulus ∅ = 1 := rfl
lemma mod2 : modulus {2, 3} = 6 := by decide
lemma mod3 : modulus {2, 3, 5} = 30 := by decide

lemma classes_empty (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p)) : classes ∅ ν lam = Set.univ := by
  ext g; simp [classes]

lemma classes2 : Nat.card (classes {2} 1 (fun _ => none)) = 2 := by
  have e : classes {2} 1 (fun _ => none) = {g0 | ellP 2 1 (g0 0 0).val (g0 0 1).val = none} := by
    ext g0
    simp [classes]
  rw [e]
  change Nat.card {g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) //
    ellP 2 1 (g0 0 0).val (g0 0 1).val = none} = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

lemma lineCount1 :
    lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = 1 := by
  classical
  have hmem : ((2 : ℤ), (3 : ℤ)) ∈ boxPts 2 2 := by
    have h1 : ⌈(2:ℝ)⌉ = 2 := by norm_num
    have h2 : ⌊16 * (2:ℝ)⌋ = 32 := by norm_num
    have h3 : ⌊2 * (2:ℝ)⌋ = 4 := by norm_num
    unfold boxPts
    rw [h1, h2, h3, mem_filter']
    refine ⟨by decide, ?_⟩
    unfold Primitive; decide
  have hc : cOf (2, 3) = 1 := by norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  unfold lineCount
  rw [Finset.card_eq_one]
  refine ⟨(2, 3), ?_⟩
  ext ⟨u, v⟩
  rw [mem_filter', Finset.mem_singleton]
  constructor
  · rintro ⟨_, h1, h2, _, _⟩
    simp only [Set.mem_Icc] at h1 h2
    have hu : (u : ℝ) = 2 := by linarith [h1.1, h1.2]
    have hv : (v : ℝ) = 3 := by linarith [h2.1, h2.2]
    have hu' : u = 2 := by exact_mod_cast hu
    have hv' : v = 3 := by exact_mod_cast hv
    rw [hu', hv']
  · intro h
    rw [h]
    refine ⟨hmem, ?_, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · rw [hc]; norm_num
    · intro p hp; exact absurd hp (Finset.notMem_empty _)

lemma lineCount0 :
    lineCount 2 2 1 ∅ (fun _ => none) (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) ∅ = 0 := by
  classical
  unfold lineCount
  rw [Finset.card_eq_zero, filter_eq_empty_iff']
  rintro Q - ⟨-, -, h, -⟩
  exact h

lemma tot1 : (7 : ℤ) / 0 = 0 := by norm_num
lemma tot2 : (-7 : ℤ) / 2 = -4 := by norm_num
lemma tot3 : (3 : ℝ) / 0 = 0 := by norm_num
lemma tot4 : (0 : ℝ) ^ (-(1/100 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
lemma tot5 : (0 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 0
lemma tot6 : (⌊(-1 : ℝ)⌋ : ℤ) = -1 := by rw [Int.floor_eq_iff]; norm_num
lemma tot7 : (⌊(-1 : ℝ)⌋₊ : ℕ) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
lemma tot8 : (⌈(-1 : ℝ)⌉₊ : ℕ) = 0 := Nat.ceil_eq_zero.mpr (by norm_num)
lemma tot9 : (⌈(3/2 : ℝ)⌉₊ : ℕ) = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]; norm_num


theorem pins : RootDecomp479.DefsPins := by
  unfold RootDecomp479.DefsPins
  exact ⟨boxT_one_card, boxT_half, boxT_neg, wc_e1, wc_m35, det_wc23, rho_e1, rho_11,
    nodeSet_zero, pathV_zero, closedPaths_zero, closed_const, stepW_zero, pathW_zero, pathW_one,
    sitesOf_empty, coherent_empty, inw1, inw2, inw3, inw4, vcond_single, vset_single,
    cof32, cof53, cof17, cof00, cof_spec, linecond_empty, ncount_single, mainN_single,
    pathBound_zero, nb1, nb2, slab1, slab2, slab3, mass1, mass2, primesOf_empty, lambda_empty,
    mod1, mod2, mod3, classes_empty, classes2, lineCount1, lineCount0,
    tot1, tot2, tot3, tot4, tot5, tot6, tot7, tot8, tot9⟩


end RootDecompDefsProof500

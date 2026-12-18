import PinsB514

/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93), part C: the literal
empty-band `At` instance, `f`, `active`, the finite models and their integrals, `oneMass`, the
`K = 0` state count, `H`, `rootBound`, `boundary` and `BadCuts`. Proof only. -/

namespace PinsC514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory PinsA514 PinsB514

/-! ### The empty-band `At` instance, `f` and `active` -/

lemma exp_sixth_le : Real.exp 1 ^ (1/6 : ℝ) ≤ 2 := by
  rw [Real.exp_one_rpow, ← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

lemma at_Xe (X : Data) : At F0 (Real.exp 1) (Xe X) rfl kz 2 2 := by
  have hL : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  refine ⟨?_, exp_sixth_le, exp_sixth_le⟩
  unfold RootHyp BHyp
  rw [hL]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show (∅ : Finset ℕ) = _
    symm
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    rw [mem_filter'] at hp
    obtain ⟨hr, hpr, -⟩ := hp
    simp at hr
    have := hpr.two_le
    omega
  · intro i j h
    have hi : (i : ℕ) < 1 := i.isLt
    have hj : (j : ℕ) < 1 := j.isLt
    omega
  · intro i; simp
  · simp
  · simp
  · simp [BFirst]
  · intro i; simp
  · simp
  · rfl
  · intro x; simp
  · intro x _; rfl
  · rfl

lemma f_Xe (X : Data) : RootEdge487.f F0 (Xe X) rfl = 1 := by
  simp [RootEdge487.f, BFirst]

lemma not_active_Xe (X : Data) : ¬ active (Xe X) ku := by
  unfold active
  intro h; apply h
  intro G hG; exact absurd hG (not_isG_Xe X G)

lemma active_X0 (X : Data) : active (X0 X) ku := by
  unfold active
  intro h
  exact h ∅ (isG_X0 X ∅) 1 (om_X0 X ∅) ⟨by norm_num, by norm_num⟩

/-! ### Models, integrals and `oneMass` on `Xe`; the `kz` zeros on `X0` -/

lemma model_Xe (X : Data) (comp rev : Bool) (q : ℝ × ℝ × ℝ) :
    model (Xe X) ku 1 1 1 1 comp rev q = 0 := by
  rw [model, keys_Xe]; simp

lemma modelInt_Xe (X : Data) (comp rev : Bool) : modelIntegral (Xe X) ku 1 1 1 1 comp rev = 0 := by
  rw [modelIntegral]; simp only [model_Xe]; simp

lemma astate_Xe_empty (X : Data) : IsEmpty (AState (Xe X) 1 1) :=
  ⟨fun x => not_isG_Xe X x.1.2 x.2.1⟩

lemma oneMass_Xe (X : Data) (comp rev : Bool) : oneMass (Xe X) ku 0 1 1 1 1 comp rev = 0 := by
  have := astate_Xe_empty X
  simp [oneMass]

lemma arithK_kz (X : Data) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (comp rev : Bool) (s t : AState X A B) :
    arithK X kz L A0 ν A B comp rev s t = 0 := by
  cases comp <;> cases rev <;> simp [arithK, kNuRaw, kNuComp, PsiRawNu, PsiCompNu, envNu]

lemma oneMass_kz (X : Data) (comp rev : Bool) : oneMass (X0 X) kz 0 1 1 1 1 comp rev = 0 := by
  simp [oneMass, arithK_kz]

lemma inner_comp_rev (X : Data) : ∀ comp rev : Bool,
    model (Xe X) ku 1 1 1 1 comp rev (1,1,0) = 0 ∧
    modelIntegral (Xe X) ku 1 1 1 1 comp rev = 0 ∧
    oneMass (Xe X) ku 0 1 1 1 1 comp rev = 0 ∧
    oneMass (X0 X) kz 0 1 1 1 1 comp rev = 0 ∧
    (∀ s t : AState (X0 X) 1 1, arithK (X0 X) kz 0 1 1 1 1 comp rev s t = 0) :=
  fun comp rev => ⟨model_Xe X comp rev _, modelInt_Xe X comp rev, oneMass_Xe X comp rev,
    oneMass_kz X comp rev, fun s t => arithK_kz (X0 X) 0 1 1 1 1 comp rev s t⟩

/-! ### The `K = 0` states -/

/-- `AState X0 1 1` is `boxPts 1 1`: the only list of the empty site type is `∅`. -/
def astateEquiv (X : Data) : AState (X0 X) 1 1 ≃ {P : Vec // P ∈ boxPts 1 1} where
  toFun x := x.1.1
  invFun P := ⟨(P, ∅), isG_X0 X ∅, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  left_inv x := by
    have := site_X0_empty X
    obtain ⟨⟨P, G⟩, h⟩ := x
    have hG : G = ∅ := Finset.eq_empty_of_isEmpty G
    subst hG
    rfl
  right_inv P := rfl

lemma card_X0 (X : Data) : Nat.card (AState (X0 X) 1 1) = 24 := by
  rw [Nat.card_congr (astateEquiv X), Nat.card_eq_finsetCard, boxPts11_card]

lemma C_X0 (X : Data) : C (setup (X0 X)) = 1 := by
  have : IsEmpty (Fin (setup (X0 X)).K) := Fin.isEmpty'
  exact Fintype.prod_empty _

/-! ### The model of `X0`: it is the indicator of `rootBox` -/

lemma model_X0 (X : Data) (q : ℝ × ℝ × ℝ) (hq : q ∈ rootBox) :
    model (X0 X) ku 1 1 1 1 false false q = 1 := by
  have := site_X0_empty X
  rw [model, C_X0, one_pow, one_mul]
  rw [Finset.sum_eq_single_of_mem ((e1, ∅, ∅) : Key (X0 X)) (e1_mem_keys X)]
  · rw [weight_X0, region_X0]
    simp [density, densG, hq]
  · rintro ⟨⟨a, b⟩, G1, G2⟩ hp hne
    have hG1 : G1 = ∅ := Finset.eq_empty_of_isEmpty G1
    have hG2 : G2 = ∅ := Finset.eq_empty_of_isEmpty G2
    subst hG1 hG2
    have hab : (a, b) ∈ boxT 1 := by
      unfold keys at hp
      rw [mem_filter', Finset.mem_product, mem_filter'] at hp
      exact hp.1.1.1
    rw [boxT_one, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 1 := fun h => hne (by subst h; rfl)
      have hnot : q ∉ region (X0 X) ku 1 1 1 ((a, 0), ∅, ∅) := by
        rintro ⟨hq', hW, -⟩
        obtain ⟨⟨hs1, -⟩, -, -⟩ := hq'
        have h1 := hW.1
        simp [gEr, tau] at h1
        have ha0 : (a:ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
        nlinarith
      simp [hnot]
    · have hw : weight (X0 X) ku false false ((a, b), ∅, ∅) = 0 := by
        simp only [weight, edgeC_X0, DprodG, aprodG, bprodG]
        simp [modelK, PsiRaw, Count.det, e1, hb]
      simp [hw]

lemma measurableSet_rootBox : MeasurableSet rootBox :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)

lemma vol_rootBox : volume rootBox = 15 := by
  change (volume.prod (volume.prod volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [Measure.prod_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

lemma model_X0_pt (X : Data) : model (X0 X) ku 1 1 1 1 false false (1,1,0) = 1 :=
  model_X0 X _ ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩

lemma modelInt_X0 (X : Data) : modelIntegral (X0 X) ku 1 1 1 1 false false = 15 := by
  rw [modelIntegral, setIntegral_congr_fun measurableSet_rootBox (fun q hq => model_X0 X q hq)]
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, vol_rootBox]
  norm_num

/-! ### `oneMass` on `X0` with `ku` -/

lemma goodA_X0 (X : Data) (ν : ℤ) (P : Vec) (G : Finset (Site (X0 X))) :
    ¬ GoodA (X0 X) ku ν P G := by
  rintro ⟨cP, dP, -, h1, -⟩
  exact not_test1_X0 X G _ h1

lemma det_box_aux :
    ∀ P ∈ (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter (fun z => Int.gcd z.1 z.2 = 1),
    ∀ P' ∈ (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter (fun z => Int.gcd z.1 z.2 = 1),
      P.1 * P'.2 - P.2 * P'.1 = 0 → P = P' := by
  decide

lemma det_box_eq (P P' : Vec) (hP : P ∈ boxPts 1 1) (hP' : P' ∈ boxPts 1 1) :
    Count.det P P' = 0 → P = P' := by
  rw [boxPts11] at hP hP'
  exact det_box_aux P hP P' hP'

lemma arithK_ku_X0 (X : Data) (s t : AState (X0 X) 1 1) :
    ‖arithK (X0 X) ku 0 1 1 1 1 false false s t‖ = if s = t then 1 else 0 := by
  have := site_X0_empty X
  show ‖kNuRaw (X0 X) ku 1 1 1 s t‖ = _
  rw [kNuRaw, ite_eq_left (show JoinedG (X0 X) (grpA s) (grpA t) from fun i => i.elim0), edgeC_X0]
  have hG : ∀ G : Finset (Site (X0 X)), G = ∅ := fun G => Finset.eq_empty_of_isEmpty G
  rw [hG (grpA s), hG (grpA t)]
  simp only [DprodG, aprodG, bprodG, Finset.inter_self, Finset.sdiff_self, Finset.prod_empty]
  have hst : s = t ↔ posA s = posA t := by
    constructor
    · intro h; rw [h]
    · intro h
      obtain ⟨⟨⟨P, hP⟩, G⟩, hs⟩ := s
      obtain ⟨⟨⟨P', hP'⟩, G'⟩, ht⟩ := t
      have h1 : G = ∅ := hG G
      have h2 : G' = ∅ := hG G'
      subst h1 h2
      simp only [posA] at h
      subst h
      rfl
  have hdet : Count.det (posA s) (posA t) = 0 ↔ posA s = posA t := by
    constructor
    · exact det_box_eq _ _ s.1.1.2 t.1.1.2
    · intro h; rw [h]; simp [Count.det]; ring
  by_cases h : s = t
  · rw [ite_eq_left h]
    have h' := hdet.mpr (hst.mp h)
    simp [PsiRawNu, envNu, h']
  · rw [ite_eq_right h]
    have h' : ¬ Count.det (posA s) (posA t) = 0 := fun hd => h (hst.mpr (hdet.mp hd))
    simp [PsiRawNu, envNu, h']

lemma oneMass_X0 (X : Data) : oneMass (X0 X) ku 0 1 1 1 1 false false = 24 := by
  rw [oneMass, C_X0]
  simp only [arithK_ku_X0, goodA_X0, ite_false, mul_one, one_pow, one_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [← @Nat.card_eq_fintype_card _ (EngineRoot.instFintypeAState (X0 X) 1 1), card_X0]
  norm_num

/-! ### `H`, `rootBound`, `boundary` and `BadCuts` -/

lemma H_Xe (X : Data) : RootEdge487.H (Xe X) 2 = 0 := by simp [RootEdge487.H]

lemma rootBound_Xe (X : Data) : rootBound (Xe X) ku 1 2 = 14 := by
  simp only [rootBound, H_Xe]
  norm_num

lemma boundary_Xe (X : Data) : boundary (Xe X) ku 1 2 0 = 10660 := by
  rw [boundary, rootBound_Xe]; norm_num

lemma badCuts_Xe (X : Data) : BadCuts (Xe X) ku 1 ∅ ∅ :=
  fun r r' _ _ _ => iff_of_false (not_badRoot_Xe X ku 1 ∅ r) (not_badRoot_Xe X ku 1 ∅ r')

lemma badCuts_X0 (X : Data) : BadCuts (X0 X) ku 1 ∅ ∅ :=
  fun r r' _ _ _ => iff_of_true (badRoot_X0 X 1 ∅ r) (badRoot_X0 X 1 ∅ r')

end PinsC514

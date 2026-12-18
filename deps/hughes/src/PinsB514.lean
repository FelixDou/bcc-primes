import PinsA514

/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93), part B: the pins under
`∀ X : Data`, for the empty-band instance `Xe` (`K = 1`, empty band) and the `K = 0` diagnostic
`X0`. Proof only; `Xe` and `X0` below are local names for the literal structure updates of
`DefsPins`. -/

namespace PinsB514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory PinsA514

/-- The literal `Xe` of `DefsPins`. -/
abbrev Xe (X : Data) : Data := {X with K := 1, J := 0, band := fun _ => ∅, w := fun _ => 0}
/-- The literal `X0` of `DefsPins`. -/
abbrev X0 (X : Data) : Data := {X with K := 0, J := 0, band := Fin.elim0, w := Fin.elim0}

/-! Filter lemmas with the decidability instance as an ordinary implicit argument, so that
rewriting unifies it with the (classical) instance inside the frozen definitions. -/
theorem mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem filter_true_of_mem' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α}
    (h : ∀ x ∈ s, p x) : @Finset.filter α p inst s = s := Finset.filter_true_of_mem h

theorem filter_eq_empty_iff' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} :
    @Finset.filter α p inst s = ∅ ↔ ∀ ⦃x⦄, x ∈ s → ¬ p x := Finset.filter_eq_empty_iff

theorem filter_congr' {α : Type} {p q : α → Prop} {ip : DecidablePred p} [iq : DecidablePred q]
    {s : Finset α} (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p ip s = @Finset.filter α q iq s := Finset.filter_congr h

/-! ### Sites, lists and omissions of the two instances -/

lemma site_Xe_empty (X : Data) : IsEmpty (Site (Xe X)) :=
  ⟨fun q => by obtain ⟨i, p, hp⟩ := q; simp [P] at hp⟩

lemma site_X0_empty (X : Data) : IsEmpty (Site (X0 X)) :=
  ⟨fun q => q.1.elim0⟩

lemma not_isG_Xe (X : Data) (G : Finset (Site (Xe X))) : ¬ IsG (setup (Xe X)) G := by
  intro h
  have hS : IsEmpty (setup (Xe X)).S := site_Xe_empty X
  have hc : ∀ s : Finset (setup (Xe X)).S, s.card = 0 := fun s => by
    rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_isEmpty s
  have h0 := h (⟨0, Nat.one_pos⟩ : Fin 1)
  rw [hc] at h0
  omega

lemma isG_X0 (X : Data) (G : Finset (Site (X0 X))) : IsG (setup (X0 X)) G :=
  fun i => i.elim0

lemma noOm_Xe (X : Data) (G : Finset (Site (Xe X))) (Dd : ℕ) : ¬ IsOmission (Xe X) G Dd := by
  have := site_Xe_empty X
  rintro ⟨o, -, -⟩
  exact isEmptyElim (o (⟨0, Nat.one_pos⟩ : Fin 1))

lemma om_X0 (X : Data) (G : Finset (Site (X0 X))) : IsOmission (X0 X) G 1 := by
  have := site_X0_empty X
  refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
  rw [Finset.eq_empty_of_isEmpty G]
  simp

lemma lists_Xe (X : Data) : lists (Xe X) = ∅ := by
  unfold lists
  apply Finset.eq_empty_of_forall_notMem
  intro G hG
  exact not_isG_Xe X G (mem_filter'.mp hG).2

lemma lists_X0 (X : Data) : lists (X0 X) = {∅} := by
  have := site_X0_empty X
  ext G
  rw [Finset.eq_empty_of_isEmpty G]
  simp only [Finset.mem_singleton, iff_true]
  unfold lists
  exact mem_filter'.mpr ⟨Finset.mem_univ _, isG_X0 X ∅⟩

/-! ### Boxes -/

lemma boxT_one : boxT 1 = Finset.Icc (-1:ℤ) 1 ×ˢ Finset.Icc (-1:ℤ) 1 := by simp [boxT]

lemma boxT_half : boxT (1/2) = {(0,0)} := by
  have h : ⌊(1/2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [boxT, h]; decide

lemma boxT_neg : boxT (-1) = ∅ := by
  have h : ⌊(-1 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  simp [boxT, h]

lemma boxPts11 : boxPts 1 1 = (Finset.Icc (1:ℤ) 16 ×ˢ Finset.Icc (1:ℤ) 2).filter
    (fun z => Int.gcd z.1 z.2 = 1) := by
  ext z
  rw [boxPts, mem_filter', Finset.mem_filter]
  unfold Primitive
  norm_num

lemma boxPts11_card : (boxPts 1 1).card = 24 := by rw [boxPts11]; decide

lemma boxPts00 : boxPts 0 0 = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨a, b⟩ hz
  rw [boxPts, mem_filter'] at hz
  obtain ⟨hz, hp⟩ := hz
  simp only [mul_zero, Int.ceil_zero, Int.floor_zero, Finset.mem_product, Finset.mem_Icc] at hz
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb
  simp [Primitive] at hp

/-! ### Keys -/

lemma keys_Xe (X : Data) : keys (Xe X) 1 1 = ∅ := by
  unfold keys; rw [lists_Xe]; simp

lemma keys_X0_card (X : Data) : (keys (X0 X) 1 1).card = 8 := by
  have := site_X0_empty X
  unfold keys
  rw [filter_true_of_mem', lists_X0, Finset.card_product, Finset.card_product]
  · simp only [Finset.card_singleton, mul_one]
    rw [boxT_one, filter_congr' (q := fun z : Vec => Int.gcd z.1 z.2 = 1)]
    · decide
    · intro z _
      simp [Cnu, Primitive]
  · intro p _
    refine ⟨fun i => i.elim0, ?_⟩
    intro q hq
    rw [Finset.eq_empty_of_isEmpty (p.2.1 ∩ p.2.2)] at hq
    exact absurd hq (Finset.notMem_empty q)

lemma keys_X0_half (X : Data) : keys (X0 X) 1 (1/2) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨z, G1, G2⟩ h
  unfold keys at h
  rw [mem_filter', Finset.mem_product, mem_filter', boxT_half, Finset.mem_singleton] at h
  obtain ⟨⟨⟨hz, hc⟩, -⟩, -⟩ := h
  subst hz
  simp [Cnu, Primitive] at hc

lemma keys_X0_neg (X : Data) : keys (X0 X) 1 (-1) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨z, G1, G2⟩ h
  unfold keys at h
  rw [mem_filter', Finset.mem_product, mem_filter', boxT_neg] at h
  exact Finset.notMem_empty z h.1.1.1

lemma e1_mem_keys (X : Data) : ((e1, ∅, ∅) : Key (X0 X)) ∈ keys (X0 X) 1 1 := by
  unfold keys
  rw [mem_filter', Finset.mem_product, mem_filter', lists_X0]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [boxT_one]; simp [e1]
  · simp [Cnu, Primitive, e1]
  · simp
  · intro i; exact i.elim0
  · intro q hq; simp at hq

/-! ### Weights, densities, primes and modulus -/

lemma edgeC_Xe (X : Data) : edgeC (Xe X) = 0 := by
  simp [edgeC, Vb, P]

lemma edgeC_X0 (X : Data) : edgeC (X0 X) = 1 := by
  simp [edgeC]

lemma weight_Xe (X : Data) : weight (Xe X) ku false false (e1, ∅, ∅) = 0 := by
  simp [weight, edgeC_Xe]

lemma weight_X0 (X : Data) : weight (X0 X) ku false false (e1, ∅, ∅) = 1 := by
  simp only [weight, edgeC_X0, DprodG, aprodG, bprodG]
  norm_num [modelK, PsiRaw, env, Count.det, e1]

lemma densG_Xe (X : Data) : densG (Xe X) ∅ = 1 := by simp [densG]
lemma density_Xe (X : Data) : density (Xe X) (e1, ∅, ∅) = 1 := by simp [density, densG]
lemma primes_Xe (X : Data) : primes (Xe X) (e1, ∅, ∅) = ∅ := by simp [primes]
lemma modulus_Xe (X : Data) : RootEdge487.modulus (Xe X) (e1, ∅, ∅) = 1 := by
  simp [RootEdge487.modulus, primes, RootDecomp479.modulus]

/-! ### The tests, `bad` and `badRoot` -/

lemma test1_Xe (X : Data) (k : Kern) (G : Finset (Site (Xe X))) (r : ℝ) : Test1r (Xe X) k G r :=
  fun Dd hD => absurd hD (noOm_Xe X G Dd)

lemma test2_Xe (X : Data) (G : Finset (Site (Xe X))) (r : ℝ) : Test2r (Xe X) G r := by
  intro I hI
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · simp only [Finset.sum_empty]; exact (Real.exp_pos _).le
  · intro x _ _ Dd Dd' hD
    exact absurd hD (noOm_Xe X G Dd)

lemma not_bad_Xe (X : Data) (k : Kern) (G : Finset (Site (Xe X))) (r : ℝ) :
    ¬ bad (Xe X) k G r :=
  fun h => h ⟨test1_Xe X k G r, test2_Xe X G r⟩

lemma not_badRoot_Xe (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site (Xe X))) (r : ℝ) :
    ¬ badRoot (Xe X) k ν G r := not_bad_Xe X k G _

lemma not_test1_X0 (X : Data) (G : Finset (Site (X0 X))) (r : ℝ) : ¬ Test1r (X0 X) ku G r := by
  intro h
  have h1 := h 1 (om_X0 X G) (by norm_num) (by norm_num) 1 le_rfl (by norm_num)
  have h2 : dZ ((1:ℕ) * (1:ℕ) * r) ≤ 1/2 := abs_sub_round _
  norm_num at h1 h2
  linarith

lemma bad_X0 (X : Data) (G : Finset (Site (X0 X))) (r : ℝ) : bad (X0 X) ku G r :=
  fun h => not_test1_X0 X G r h.1

lemma badRoot_X0 (X : Data) (ν : ℤ) (G : Finset (Site (X0 X))) (r : ℝ) :
    badRoot (X0 X) ku ν G r := bad_X0 X G _

/-! ### Regions, lines and counts -/

lemma gEr_e1 (ν : ℤ) (A B s t0 r : ℝ) : gEr ν A B s t0 r e1 = (A * s, B * t0) := by
  simp [gEr, tau, e1]

lemma gEr_zero (ν : ℤ) (s t0 r : ℝ) (z : Vec) : gEr ν 0 0 s t0 r z = (0, 0) := by
  simp [gEr]

lemma region_Xe (X : Data) : region (Xe X) ku 1 1 1 (e1, ∅, ∅) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨-, -, h⟩
  exact not_badRoot_Xe X ku 1 ∅ q.2.2 h

lemma region_X0 (X : Data) : region (X0 X) ku 1 1 1 (e1, ∅, ∅) = rootBox := by
  ext ⟨s, t0, r⟩
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_, badRoot_X0 X 1 ∅ r⟩
    obtain ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩, -⟩ := h
    show InW 1 1 (gEr 1 1 1 s t0 r e1)
    rw [gEr_e1]
    simp only [InW, one_mul, mul_one]
    exact ⟨hs1, hs2, ht1, ht2⟩

lemma region_X0_00 (X : Data) : region (X0 X) ku 1 0 0 ((1,1), ∅, ∅) = rootBox := by
  ext ⟨s, t0, r⟩
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_, badRoot_X0 X 1 ∅ r⟩
    show InW 0 0 (gEr 1 0 0 s t0 r (1,1))
    rw [gEr_zero]
    simp [InW]

lemma linesAt_Xe (X : Data) : linesAt (Xe X) 1 (e1, ∅, ∅) (0,0) :=
  ⟨fun q hq => absurd hq (Finset.notMem_empty q), fun q hq => absurd hq (Finset.notMem_empty q)⟩

lemma count_Xe (X : Data) : count (Xe X) ku 1 1 1 (e1, ∅, ∅) = 0 := by
  unfold count
  rw [Finset.card_eq_zero, filter_eq_empty_iff']
  intro Q _ h
  rw [region_Xe] at h
  exact Set.notMem_empty _ h.1

lemma cof_bounds (Q : Vec) (h1 : 1 ≤ Q.1) : 0 ≤ cOf Q ∧ cOf Q < Q.1 := by
  unfold cOf
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

lemma count_X0 (X : Data) : count (X0 X) ku 1 1 1 (e1, ∅, ∅) = 24 := by
  unfold count
  rw [filter_true_of_mem', boxPts11_card]
  intro Q hQ
  rw [boxPts11, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hQ
  obtain ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, -⟩ := hQ
  obtain ⟨hc0, hc1⟩ := cof_bounds Q ha1
  refine ⟨?_, ⟨fun q hq => absurd hq (Finset.notMem_empty q),
    fun q hq => absurd hq (Finset.notMem_empty q)⟩⟩
  rw [region_X0]
  have ha1' : (1:ℝ) ≤ (Q.1:ℝ) := by exact_mod_cast ha1
  have ha2' : (Q.1:ℝ) ≤ 16 := by exact_mod_cast ha2
  have hb1' : (1:ℝ) ≤ (Q.2:ℝ) := by exact_mod_cast hb1
  have hb2' : (Q.2:ℝ) ≤ 2 := by exact_mod_cast hb2
  have hc0' : (0:ℝ) ≤ (cOf Q:ℝ) := by exact_mod_cast hc0
  have hc1' : (cOf Q:ℝ) < (Q.1:ℝ) := by exact_mod_cast hc1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa using ha1'
  · simpa using ha2'
  · simpa using hb1'
  · simpa using hb2'
  · exact div_nonneg hc0' (by linarith)
  · rw [div_lt_one (by linarith)]; exact hc1'

lemma count_X0_00 (X : Data) : count (X0 X) ku 1 0 0 (e1, ∅, ∅) = 0 := by
  unfold count; rw [boxPts00]; simp

end PinsB514

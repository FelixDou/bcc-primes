import EndPins567

/-!
Proof of the frozen endpoint pins `EngineEndPins567.Pins` (n29; the paper lines 889-902,
934-947, 1029-1035). Imports the frozen `EndPins567` by name; restates none of its definitions.
RawPin: one band {3,5}, J=0, the j=0 box at A=B=2; M_1 is empty at L=1/2, A0=1, so every
comparison integral is 0; fSig is supported on four states; exactly two raw kernel entries
(15/8 each) meet that support; opSum = pairSum = 225/16. WeightPin: one band {3,5,7}, J=1.
KBoundPin: rfl.
-/

namespace EngineEndPins575

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPins567

def Zz0 : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    unfold Primitive e1
    decide
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    simp only [tau, e1]
    norm_num

def W0 : CompanionChoice Zz0 where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = e1 := Finset.mem_singleton.1 hz
    subst hz'
    change det e1 (0, 1) = 1
    decide

def X3 : Data := ⟨1, 0, fun _ => {3, 5}, fun _ => 0, 0, Zz0, W0⟩

theorem fin3_eq (i j : Fin X3.K) : i = j := by
  have hi : i.val < 1 := i.2
  have hj : j.val < 1 := j.2
  exact Fin.ext (by omega)

theorem prodK3 {β : Type} [CommMonoid β] (f : Fin X3.K → β) : ∏ i, f i = f ⟨0, Nat.one_pos⟩ :=
  Fintype.prod_eq_single _ (fun i hi => absurd (fin3_eq i _) hi)

theorem P3 (i : Fin X3.K) : P X3 i = {3, 5} := by
  unfold P
  show Finset.filter Nat.Prime ({3, 5} : Finset ℕ) = {3, 5}
  rw [Finset.filter_true_of_mem]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num

theorem Vb3 (i : Fin X3.K) : Vb X3 i = (8 : ℝ) / 15 := by
  unfold Vb
  rw [P3, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

def q3 : Site X3 := ⟨⟨0, Nat.one_pos⟩, ⟨3, by rw [P3]; simp⟩⟩
def q5 : Site X3 := ⟨⟨0, Nat.one_pos⟩, ⟨5, by rw [P3]; simp⟩⟩

theorem site_cases (q : Site X3) : q = q3 ∨ q = q5 := by
  obtain ⟨i, p, hp⟩ := q
  have hi : i = ⟨0, Nat.one_pos⟩ := fin3_eq _ _
  subst hi
  have hp' := hp
  rw [P3] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with rfl | rfl
  · left; rfl
  · right; rfl

theorem val_q3 : val q3 = 3 := rfl
theorem val_q5 : val q5 = 5 := rfl
theorem q3_ne_q5 : q3 ≠ q5 := by
  intro h
  have := congrArg val h
  rw [val_q3, val_q5] at this
  omega

theorem fin_eq (i j : Fin (setup X3).K) : i = j := by
  have hi : i.val < 1 := i.2
  have hj : j.val < 1 := j.2
  exact Fin.ext (by omega)

theorem isG_single (p : Site X3) : IsG (setup X3) {p} := by
  intro i
  show _ = 1
  rw [Finset.card_eq_one]
  refine ⟨p, ?_⟩
  apply Finset.ext
  intro q
  constructor
  · intro h; exact (Finset.mem_filter.1 h).1
  · intro h; exact Finset.mem_filter.2 ⟨h, fin_eq _ _⟩

theorem isG_card (G : Finset (Site X3)) (h : IsG (setup X3) G) : ∃ q, G = {q} := by
  have h0 := h ⟨0, Nat.one_pos⟩
  have hf : G.filter (fun p => (setup X3).band p = ⟨0, Nat.one_pos⟩) = G :=
    Finset.filter_true_of_mem (fun p _ => fin_eq _ _)
  rw [hf] at h0
  exact Finset.card_eq_one.1 h0

theorem ceil2 : ⌈(2 : ℝ)⌉ = 2 := by norm_num
theorem floor32 : ⌊(16 : ℝ) * 2⌋ = 32 := by norm_num
theorem floor4 : ⌊(2 : ℝ) * 2⌋ = 4 := by norm_num

theorem box_mem (a b : ℤ) (ha1 : 2 ≤ a) (ha2 : a ≤ 32) (hb1 : 2 ≤ b) (hb2 : b ≤ 4)
    (hp : Int.gcd a b = 1) : ((a, b) : Vec) ∈ boxPts 2 2 := by
  classical
  unfold boxPts
  refine Finset.mem_filter.2 ⟨?_, hp⟩
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, ceil2, floor32, floor4]
  exact ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩

/-- The state `((a, s), {p})`. -/
def st (p : Site X3) (a s : ℤ) (h : (a, s) ∈ boxPts 2 2) (hd : ((val p : ℕ) : ℤ) ∣ a) :
    AState X3 2 2 :=
  ⟨⟨⟨(a, s), h⟩, {p}⟩, ⟨isG_single p, by
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact hd⟩⟩

def x32 : AState X3 2 2 :=
  st q3 3 2 (box_mem 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (3 : ℤ))
def x34 : AState X3 2 2 :=
  st q3 3 4 (box_mem 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (3 : ℤ))
def x52 : AState X3 2 2 :=
  st q5 5 2 (box_mem 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (5 : ℤ))
def x54 : AState X3 2 2 :=
  st q5 5 4 (box_mem 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide))
    (dvd_refl (5 : ℤ))

theorem pos32 : posA x32 = (3, 2) := rfl
theorem pos34 : posA x34 = (3, 4) := rfl
theorem pos52 : posA x52 = (5, 2) := rfl
theorem pos54 : posA x54 = (5, 4) := rfl
theorem grp32 : grpA x32 = {q3} := rfl
theorem grp34 : grpA x34 = {q3} := rfl
theorem grp52 : grpA x52 = {q5} := rfl
theorem grp54 : grpA x54 = {q5} := rfl

theorem sig3 : sig sigma 3 = Complex.I := by
  unfold sig
  rw [Nat.Prime.primeFactors Nat.prime_three, Finset.prod_singleton]
  simp [sigma]

theorem sig5 : sig sigma 5 = 1 := by
  unfold sig
  rw [Nat.Prime.primeFactors Nat.prime_five, Finset.prod_singleton]
  simp [sigma]

theorem prodG_single (p : Site X3) : prodG X3 {p} = val p := by
  unfold prodG; rw [Finset.prod_singleton]

theorem f_gen (x : AState X3 2 2) (p : Site X3) (hg : grpA x = {p}) :
    fSig X3 2 2 sigma alpha beta x =
      (starRingEnd ℂ) (sig sigma (val p)) * alpha ((posA x).1 / ((val p : ℕ) : ℤ)) *
        (starRingEnd ℂ) (beta (posA x).2) := by
  unfold fSig
  rw [hg, prodG_single]

theorem f32 : fSig X3 2 2 sigma alpha beta x32 = 1 - Complex.I := by
  rw [f_gen x32 q3 grp32, pos32, val_q3, sig3]
  simp [alpha, beta]
  ring_nf; simp [Complex.ext_iff]

theorem f34 : fSig X3 2 2 sigma alpha beta x34 = -1 - Complex.I := by
  rw [f_gen x34 q3 grp34, pos34, val_q3, sig3]
  simp [alpha, beta]
  ring_nf; simp [Complex.ext_iff]

theorem f52 : fSig X3 2 2 sigma alpha beta x52 = 1 + Complex.I := by
  rw [f_gen x52 q5 grp52, pos52, val_q5, sig5]
  simp [alpha, beta]

theorem f54 : fSig X3 2 2 sigma alpha beta x54 = 1 - Complex.I := by
  rw [f_gen x54 q5 grp54, pos54, val_q5, sig5]
  simp [alpha, beta]
  ring_nf; simp [Complex.ext_iff]

/-! ### The comparison integral vanishes: `M_1` is empty at `L = 1/2`, `A0 = 1`. -/

theorem M1_empty (Y : ℝ) : M1 ((1 : ℝ) / 2) 1 Y = ∅ := by
  ext θ
  simp only [M1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, kk, h, hkk1, hkk2, _⟩
  rw [Real.rpow_one] at hkk2
  have : (1 : ℝ) ≤ kk := by exact_mod_cast hkk1
  linarith

theorem M1nu_empty (Y : ℝ) (ν : ℤ) : M1nu ((1 : ℝ) / 2) 1 Y ν = ∅ := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, M1_empty]
  rintro ⟨_, _, h⟩
  exact h

theorem cmp0 (Y : ℝ) (ν n : ℤ) : cmpNu ((1 : ℝ) / 2) 1 Y ν n = 0 := by
  unfold cmpNu
  rw [M1nu_empty]
  exact MeasureTheory.setIntegral_empty

/-! ### Support of `fSig`. -/

theorem f_support (y : AState X3 2 2) (hy : fSig X3 2 2 sigma alpha beta y ≠ 0) :
    y = x32 ∨ y = x34 ∨ y = x52 ∨ y = x54 := by
  obtain ⟨⟨⟨P, hP⟩, G⟩, hG, hdiv⟩ := y
  obtain ⟨q, rfl⟩ := isG_card G hG
  have hd : ((val q : ℕ) : ℤ) ∣ P.1 := hdiv q (Finset.mem_singleton_self q)
  rw [f_gen _ q rfl] at hy
  simp only [posA] at hy
  have hα : P.1 / ((val q : ℕ) : ℤ) = 1 := by
    by_contra h
    apply hy
    simp [alpha, h]
  have hβ : P.2 = 2 ∨ P.2 = 4 := by
    by_contra h
    push Not at h
    apply hy
    simp [beta, h.1, h.2]
  have hP1 : P.1 = ((val q : ℕ) : ℤ) := by
    have := Int.ediv_mul_cancel hd
    rw [hα, one_mul] at this
    exact this.symm
  obtain ⟨P1, P2⟩ := P
  simp only at hP1 hβ
  subst hP1
  rcases site_cases q with rfl | rfl <;> rcases hβ with rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

theorem ne_of_pos {x y : AState X3 2 2} (h : posA x ≠ posA y) : x ≠ y := fun e => h (e ▸ rfl)

theorem sum_reduce (F : AState X3 2 2 → ℂ)
    (hF : ∀ y, fSig X3 2 2 sigma alpha beta y = 0 → F y = 0) :
    ∑ y, F y = F x32 + F x34 + F x52 + F x54 := by
  classical
  have hsub : ({x32, x34, x52, x54} : Finset (AState X3 2 2)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · rw [Finset.mem_singleton]
      exact ne_of_pos (by rw [pos52, pos54]; decide)
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_of_pos (by rw [pos34, pos52]; decide), ne_of_pos (by rw [pos34, pos54]; decide)⟩
    · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
      exact ⟨ne_of_pos (by rw [pos32, pos34]; decide), ne_of_pos (by rw [pos32, pos52]; decide),
        ne_of_pos (by rw [pos32, pos54]; decide)⟩
  · intro y _ hy
    apply hF
    by_contra hne
    rcases f_support y hne with rfl | rfl | rfl | rfl <;> simp at hy


/-! ### Kernel entries on the four supported states. -/

theorem KK_raw (x y : AState X3 2 2) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y = kNuRaw X3 (kAt kernel 0) 1 2 2 x y := by
  unfold KK kNuComp PsiCompNu
  rw [cmp0]
  simp

theorem inter35 : ({q3} : Finset (Site X3)) ∩ {q5} = ∅ :=
  Finset.singleton_inter_of_notMem (by rw [Finset.mem_singleton]; exact q3_ne_q5)
theorem inter53 : ({q5} : Finset (Site X3)) ∩ {q3} = ∅ :=
  Finset.singleton_inter_of_notMem (by rw [Finset.mem_singleton]; exact q3_ne_q5.symm)

theorem joined35 : JoinedG X3 {q3} {q5} := by
  intro i; rw [inter35]; rfl
theorem joined53 : JoinedG X3 {q5} {q3} := by
  intro i; rw [inter53]; rfl
theorem not_joined (p : Site X3) : ¬ JoinedG X3 {p} {p} := by
  intro h
  have h0 := h p.1
  rw [Finset.inter_self, Finset.filter_singleton, if_pos rfl, Finset.card_singleton] at h0
  exact absurd h0 (by decide)

theorem D35 : DprodG X3 {q3} {q5} = 1 := by unfold DprodG; rw [inter35]; rfl
theorem D53 : DprodG X3 {q5} {q3} = 1 := by unfold DprodG; rw [inter53]; rfl
theorem a35 : aprodG X3 {q3} {q5} = 5 := by
  unfold aprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5.symm),
    Finset.prod_singleton]; rfl
theorem b35 : bprodG X3 {q3} {q5} = 3 := by
  unfold bprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5),
    Finset.prod_singleton]; rfl
theorem a53 : aprodG X3 {q5} {q3} = 3 := by
  unfold aprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5),
    Finset.prod_singleton]; rfl
theorem b53 : bprodG X3 {q5} {q3} = 5 := by
  unfold bprodG
  rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton.2 q3_ne_q5.symm),
    Finset.prod_singleton]; rfl

theorem edgeC3 : edgeC X3 = 15 / 8 := by
  unfold edgeC
  rw [prodK3, Vb3]
  show (8 / 15 * (((0 : ℕ) : ℝ) + 1))⁻¹ = 15 / 8
  norm_num

theorem envNu1 (z z' : Vec) (a b : ℕ) (ha : a = 3 ∨ a = 5) (hb : b = 3 ∨ b = 5) :
    envNu (kAt kernel 0) 1 z z' 1 a b = 1 := by
  unfold envNu
  rw [if_pos (by simp)]
  simp only [kAt, kernel, eta]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem KK_same (x y : AState X3 2 2) (p : Site X3) (hx : grpA x = {p}) (hy : grpA y = {p}) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y = 0 := by
  rw [KK_raw]
  unfold kNuRaw
  rw [hx, hy, if_neg (not_joined p)]

theorem KK35 (x y : AState X3 2 2) (hx : grpA x = {q3}) (hy : grpA y = {q5}) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y =
      ((15 / 8 : ℝ) : ℂ) * (if det (posA x) (posA y) = 2 then 1 else 0) := by
  rw [KK_raw]
  unfold kNuRaw
  rw [hx, hy, if_pos joined35, D35, a35, b35, edgeC3]
  unfold PsiRawNu
  rw [envNu1 _ _ 5 3 (Or.inr rfl) (Or.inl rfl)]
  simp

theorem KK53 (x y : AState X3 2 2) (hx : grpA x = {q5}) (hy : grpA y = {q3}) :
    KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y =
      ((15 / 8 : ℝ) : ℂ) * (if det (posA x) (posA y) = -2 then 1 else 0) := by
  rw [KK_raw]
  unfold kNuRaw
  rw [hx, hy, if_pos joined53, D53, a53, b53, edgeC3]
  unfold PsiRawNu
  rw [envNu1 _ _ 3 5 (Or.inl rfl) (Or.inr rfl)]
  simp

theorem C3 : C (setup X3) ^ 2 = 15 / 8 := by
  unfold C
  rw [Fintype.prod_eq_single ⟨0, Nat.one_pos⟩ (fun i hi => absurd (fin_eq i _) hi)]
  show Real.sqrt ((Vb X3 ⟨0, Nat.one_pos⟩ ^ (0 + 1))⁻¹ * ((0 + 1).factorial : ℝ)) ^ 2 = 15 / 8
  rw [Vb3, Real.sq_sqrt (by norm_num)]
  norm_num

theorem pairStar_val :
    pairStar X3 (KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2) (fSig X3 2 2 sigma alpha beta) =
      225 / 16 := by
  unfold pairStar
  have hin : ∀ x : AState X3 2 2,
      ∑ y, KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x y * fSig X3 2 2 sigma alpha beta y =
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x32 * fSig X3 2 2 sigma alpha beta x32 +
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x34 * fSig X3 2 2 sigma alpha beta x34 +
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x52 * fSig X3 2 2 sigma alpha beta x52 +
        KK X3 (kAt kernel 0) ((1 : ℝ) / 2) 1 1 2 2 x x54 * fSig X3 2 2 sigma alpha beta x54 :=
    fun x => sum_reduce _ (fun y hy => by rw [hy, mul_zero])
  simp only [hin]
  rw [sum_reduce _ (fun y hy => by rw [hy, zero_mul])]
  rw [KK_same x32 x32 q3 grp32 grp32, KK_same x32 x34 q3 grp32 grp34,
    KK35 x32 x52 grp32 grp52, KK35 x32 x54 grp32 grp54,
    KK_same x34 x32 q3 grp34 grp32, KK_same x34 x34 q3 grp34 grp34,
    KK35 x34 x52 grp34 grp52, KK35 x34 x54 grp34 grp54,
    KK53 x52 x32 grp52 grp32, KK53 x52 x34 grp52 grp34,
    KK_same x52 x52 q5 grp52 grp52, KK_same x52 x54 q5 grp52 grp54,
    KK53 x54 x32 grp54 grp32, KK53 x54 x34 grp54 grp34,
    KK_same x54 x52 q5 grp54 grp52, KK_same x54 x54 q5 grp54 grp54]
  rw [pos32, pos34, pos52, pos54, f32, f34, f52, f54, C3]
  have d1 : det (3, 2) (5, 2) = -4 := by decide
  have d2 : det (3, 2) (5, 4) = 2 := by decide
  have d3 : det (3, 4) (5, 2) = -14 := by decide
  have d4 : det (3, 4) (5, 4) = -8 := by decide
  have d5 : det (5, 2) (3, 2) = 4 := by decide
  have d6 : det (5, 2) (3, 4) = 14 := by decide
  have d7 : det (5, 4) (3, 2) = -2 := by decide
  have d8 : det (5, 4) (3, 4) = 8 := by decide
  rw [d1, d2, d3, d4, d5, d6, d7, d8]
  simp only [map_add, map_mul, map_one, map_zero, map_sub, map_neg, Complex.conj_ofReal,
    Complex.conj_I]
  norm_num
  simp only [Complex.ext_iff]
  norm_num

theorem opSum_val : opSum X3 kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta 1 = 225 / 16 := by
  unfold opSum
  rw [Finset.sum_range_one]
  have hA : (2 : ℝ) ^ 0 * kernel.Y * 1 = 2 := by simp [kernel]
  rw [hA, pow_zero, inv_one, one_mul]
  exact pairStar_val

/-! ### The pair side. -/

def a3 : Tup X3 := fun _ => ⟨3, by rw [P3]; simp⟩
def a5 : Tup X3 := fun _ => ⟨5, by rw [P3]; simp⟩

theorem tup_cases (a : Tup X3) : a = a3 ∨ a = a5 := by
  have h : (a ⟨0, Nat.one_pos⟩).1 ∈ ({3, 5} : Finset ℕ) := by
    rw [← P3 ⟨0, Nat.one_pos⟩]; exact (a _).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · left; funext i
    have hi := fin3_eq i ⟨0, Nat.one_pos⟩
    subst hi
    exact Subtype.ext h
  · right; funext i
    have hi := fin3_eq i ⟨0, Nat.one_pos⟩
    subst hi
    exact Subtype.ext h

theorem a3_ne_a5 : a3 ≠ a5 := by
  intro h
  have := congrArg (fun a : Tup X3 => (a ⟨0, Nat.one_pos⟩).1) h
  simp [a3, a5] at this

theorem tup_sum (F : Tup X3 → ℂ) : ∑ a, F a = F a3 + F a5 :=
  Fintype.sum_eq_add a3 a5 a3_ne_a5 (fun a ⟨h3, h5⟩ => by
    rcases tup_cases a with rfl | rfl
    · exact absurd rfl h3
    · exact absurd rfl h5)

theorem aval3 : aval a3 = 3 := by unfold aval; rw [prodK3]; rfl
theorem aval5 : aval a5 = 5 := by unfold aval; rw [prodK3]; rfl

theorem wAB_one (a b : Tup X3) : wAB X3 a b = 1 := by
  unfold wAB
  rw [prodK3]
  show (Vb X3 ⟨0, Nat.one_pos⟩ ^ 0)⁻¹ * ((Nat.factorial 0 : ℕ) : ℝ) *
    ∑ S ∈ (((P X3 ⟨0, Nat.one_pos⟩).erase (a ⟨0, Nat.one_pos⟩).1).erase
      (b ⟨0, Nat.one_pos⟩).1).powersetCard 0, ∏ p ∈ S, (1 : ℝ) / p = 1
  rw [Finset.powersetCard_zero]
  simp

theorem floor2 : ⌊(2 : ℝ) * 1⌋ = 2 := by norm_num
theorem Icc12 : Finset.Icc (1 : ℤ) 2 = {1, 2} := by decide
theorem Icc14 : Finset.Icc (1 : ℤ) 4 = {1, 2, 3, 4} := by decide

theorem Dterm_eq (a b : ℕ) (m kk r s : ℤ) :
    Dterm kernel ((1 : ℝ) / 2) 1 1 alpha beta a b m kk r s =
      alpha m * (starRingEnd ℂ) (alpha r) * beta kk * (starRingEnd ℂ) (beta s) *
        (if (b : ℤ) * m * kk - a * r * s = 1 * ((a : ℤ) - b) then 1 else 0) := by
  unfold Dterm Hnu
  rw [cmp0]
  simp

theorem eta32 : kernel.η ((3 : ℕ) / kernel.Y) = 1 := by
  simp only [kernel, eta]; norm_num
theorem eta52 : kernel.η ((5 : ℕ) / kernel.Y) = 1 := by
  simp only [kernel, eta]; norm_num

theorem Dprim35 : Dprim kernel ((1 : ℝ) / 2) 1 1 alpha beta 1 2 3 5 = -2 * Complex.I := by
  unfold Dprim
  rw [floor2, floor4, Icc12, Icc14, eta32, eta52]
  simp only [Dterm_eq]
  simp [Finset.sum_insert, alpha, beta]
  simp only [Complex.ext_iff]
  norm_num

theorem Dprim53 : Dprim kernel ((1 : ℝ) / 2) 1 1 alpha beta 1 2 5 3 = 2 * Complex.I := by
  unfold Dprim
  rw [floor2, floor4, Icc12, Icc14, eta32, eta52]
  simp only [Dterm_eq]
  simp [Finset.sum_insert, alpha, beta]
  simp only [Complex.ext_iff]
  norm_num

theorem pairSum_val : pairSum X3 kernel ((1 : ℝ) / 2) 1 1 1 2 sigma alpha beta = 225 / 16 := by
  unfold pairSum
  rw [prodK3, Vb3]
  simp only [tup_sum, aval3, aval5, wAB_one]
  rw [if_neg (by decide), if_pos (by decide), if_pos (by decide), if_neg (by decide)]
  rw [Dprim35, Dprim53, sig3, sig5]
  simp only [Complex.ext_iff]
  norm_num

/-! ### Validity of the fixture and the assembled pins. -/

theorem rawValid : RawValid X3 := by
  refine ⟨by decide, by norm_num [kernel], by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q q' h
    rcases site_cases q with rfl | rfl <;> rcases site_cases q' with rfl | rfl
    · rfl
    · rw [val_q3, val_q5] at h; omega
    · rw [val_q3, val_q5] at h; omega
    · rfl
  · intro u hu
    simp only [kernel, eta] at hu
    by_contra hc
    exact hu (if_neg hc)
  · intro u _; rfl
  · intro p
    unfold sigma
    split_ifs <;> simp
  · intro m hm
    unfold alpha at hm
    split_ifs at hm with h
    · subst h; norm_num
    · exact absurd rfl hm
  · intro s hs
    unfold beta at hs
    split_ifs at hs with h2 h4
    · subst h2
      refine ⟨by norm_num, by norm_num, ?_⟩
      intro q
      rcases site_cases q with rfl | rfl
      · rw [val_q3]; decide
      · rw [val_q5]; decide
    · subst h4
      refine ⟨by norm_num, by norm_num, ?_⟩
      intro q
      rcases site_cases q with rfl | rfl
      · rw [val_q3]; decide
      · rw [val_q5]; decide
    · exact absurd rfl hs
  · intro G hG Dd hD
    obtain ⟨q, rfl⟩ := isG_card G hG
    obtain ⟨o, ho, rfl⟩ := hD
    have h0 : o ⟨0, Nat.one_pos⟩ = q := Finset.mem_singleton.1 (ho _).1
    have himg : Finset.univ.image o = {q} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      constructor
      · exact Finset.mem_image.2 ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _, h0⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        rw [fin3_eq i ⟨0, Nat.one_pos⟩]
        exact h0
    rw [himg, Finset.sdiff_self, Finset.prod_empty]
    norm_num

theorem rawPin : RawPin := by
  refine ⟨X3, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩, rawValid,
    M1_empty 2, Vb3, ⟨x32, x34, x52, x54, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
    f32, f34, f52, f54⟩, ⟨a3, a5, fun _ => rfl, fun _ => rfl, wAB_one a3 a5⟩,
    opSum_val, pairSum_val⟩
  · rw [grp32, Finset.image_singleton]; rfl
  · rw [grp34, Finset.image_singleton]; rfl
  · rw [grp52, Finset.image_singleton]; rfl
  · rw [grp54, Finset.image_singleton]; rfl

/-! ### WeightPin and KBoundPin. -/

abbrev X1 : Data := ⟨1, 1, fun _ => {3, 5, 7}, fun _ => 0, 0, Zz0, W0⟩

theorem P1 (i : Fin X1.K) : P X1 i = {3, 5, 7} := by
  unfold P
  show Finset.filter Nat.Prime ({3, 5, 7} : Finset ℕ) = {3, 5, 7}
  rw [Finset.filter_true_of_mem]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem Vb1 (i : Fin X1.K) : Vb X1 i = (71 : ℝ) / 105 := by
  unfold Vb
  rw [P1]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

theorem weightPin : WeightPin := by
  refine ⟨X1, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩, Vb1, ?_⟩
  refine ⟨fun i => ⟨3, by rw [P1]; simp⟩, fun i => ⟨5, by rw [P1]; simp⟩,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · unfold wAB
    rw [Fin.prod_univ_one]
    simp only [Vb1, P1]
    have h : ((({3, 5, 7} : Finset ℕ).erase 3).erase 5) = {7} := by decide
    rw [h, Finset.powersetCard_one]
    simp
    norm_num
  · unfold wAB
    rw [Fin.prod_univ_one]
    simp only [Vb1, P1]
    have h : ((({3, 5, 7} : Finset ℕ).erase 3).erase 3) = {5, 7} := by decide
    rw [h, Finset.powersetCard_one]
    simp
    norm_num

theorem kboundPin : KBoundPin := rfl

theorem pins : Pins := ⟨rawPin, weightPin, kboundPin⟩

end EngineEndPins575

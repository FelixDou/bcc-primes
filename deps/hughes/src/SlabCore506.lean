import RootDecompDefs479

/-! Abstract slab summation for n71 SlabEstimate.
A finite family of points `φ Q` (`Q ∈ Ω`) is counted in subsets of `ℝ³`; a measurable `V ⊆ rootBox` is
cut into the `M` slabs `r ∈ [i/M, i/M + 1/M)`. If every box `[a1,b1] × [a2,b2] × slab` has count within
`E` of `D` times its volume, every slab outside a set `Bad` is either empty or sandwiched between two
such boxes whose areas differ by at most `H`, then the count of `V` is within
`2 M E + Dmax H + Dmax 15 #Bad / M` of `D vol V`. No number theory here. -/

namespace SlabCore506
open MeasureTheory EngineRoot

/-- The slab `[i/M, i/M + 1/M)` (written so that it is literally `Ico a (a + δ)` with `δ = 1/M`). -/
def slab (M i : ℕ) : Set ℝ := Set.Ico ((i : ℝ) / M) ((i : ℝ) / M + 1 / M)

/-- The points of `ℝ³` whose third coordinate lies in the slab. -/
def slabSet (M i : ℕ) : Set (ℝ × ℝ × ℝ) := {q | q.2.2 ∈ slab M i}

lemma mem_slab_iff {M i : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 0 ≤ r) :
    r ∈ slab M i ↔ ⌊(M : ℝ) * r⌋₊ = i := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Nat.floor_eq_iff (mul_nonneg hM'.le hr)]
  simp only [slab, Set.mem_Ico]
  rw [← add_div, div_le_iff₀ hM', lt_div_iff₀ hM']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

lemma slab_nonneg {M i : ℕ} {r : ℝ} (h : r ∈ slab M i) : 0 ≤ r :=
  le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h.1

lemma slab_end_le_one {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) : (i : ℝ) / M + 1 / M ≤ 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← add_div, div_le_one hM']
  have : i + 1 ≤ M := hi
  exact_mod_cast this

lemma slab_lt_one {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) {r : ℝ} (h : r ∈ slab M i) : r < 1 :=
  lt_of_lt_of_le h.2 (slab_end_le_one hM hi)

lemma slab_sub {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) : slab M i ⊆ Set.Ico 0 1 :=
  fun _ h => ⟨slab_nonneg h, slab_lt_one hM hi h⟩

lemma slab_disj {M i i' : ℕ} (hM : 1 ≤ M) {r : ℝ} (h : r ∈ slab M i) (h' : r ∈ slab M i') :
    i = i' :=
  ((mem_slab_iff hM (slab_nonneg h)).1 h).symm.trans ((mem_slab_iff hM (slab_nonneg h)).1 h')

lemma mem_slab_floor {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : 0 ≤ r) : r ∈ slab M ⌊(M : ℝ) * r⌋₊ :=
  (mem_slab_iff hM hr).2 rfl

lemma floor_lt {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : ⌊(M : ℝ) * r⌋₊ < M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Nat.floor_lt (mul_nonneg hM'.le hr0)]
  nlinarith

lemma slab_lt {M i i' : ℕ} (hM : 1 ≤ M) (h : i < i') {x y : ℝ} (hx : x ∈ slab M i)
    (hy : y ∈ slab M i') : x < y := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : x < ((i : ℝ) + 1) / M := by rw [add_div]; exact hx.2
  have h2 : ((i : ℝ) + 1) / M ≤ (i' : ℝ) / M := by
    apply div_le_div_of_nonneg_right _ hM'.le
    have : i + 1 ≤ i' := h
    exact_mod_cast this
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hy.1

lemma measurableSet_slabSet (M i : ℕ) : MeasurableSet (slabSet M i) := by
  change MeasurableSet ((fun q : ℝ × ℝ × ℝ => q.2.2) ⁻¹' slab M i)
  exact measurable_snd.snd measurableSet_Ico

/-! Counting. -/

/-! Filter lemmas with the decidability instance as an ordinary implicit argument. -/
theorem mem_filter' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem filter_congr' {α : Type*} {p q : α → Prop} {ip : DecidablePred p} {iq : DecidablePred q}
    {s : Finset α} (H : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p ip s = @Finset.filter α q iq s := Finset.filter_congr H

/-- The number of `Q ∈ Ω` with `φ Q ∈ S`. -/
noncomputable def cnt {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ)) : ℕ := by
  classical exact (Ω.filter (fun Q => φ Q ∈ S)).card

lemma cnt_mono {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) {S S' : Set (ℝ × ℝ × ℝ)}
    (h : S ⊆ S') : cnt Ω φ S ≤ cnt Ω φ S' := by
  unfold cnt
  apply Finset.card_le_card
  intro Q hQ
  rw [mem_filter'] at hQ ⊢
  exact ⟨hQ.1, h hQ.2⟩

lemma cnt_empty {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) : cnt Ω φ ∅ = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro Q hQ
  exact (mem_filter'.1 hQ).2

lemma cnt_split {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) (S : Set (ℝ × ℝ × ℝ))
    (hS : ∀ q ∈ S, 0 ≤ q.2.2 ∧ q.2.2 < 1) (M : ℕ) (hM : 1 ≤ M) :
    cnt Ω φ S = ∑ i ∈ Finset.range M, cnt Ω φ (S ∩ slabSet M i) := by
  classical
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun Q => ⌊(M : ℝ) * (φ Q).2.2⌋₊)
    (t := Finset.range M)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.filter_filter]
    congr 1
    apply filter_congr'
    intro Q _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (mem_slab_iff hM (hS _ h1).1).2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (mem_slab_iff hM (hS _ h1).1).1 h2⟩
  · intro Q hQ
    have hQ' := (mem_filter'.1 hQ).2
    exact Finset.mem_range.2 (floor_lt hM (hS _ hQ').1 (hS _ hQ').2)

/-! Volumes. -/

lemma vol_rootBox : volume rootBox = 15 := by
  change (volume.prod (volume.prod volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [Measure.prod_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

lemma vol_ne_top {S : Set (ℝ × ℝ × ℝ)} (h : S ⊆ rootBox) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [vol_rootBox]; exact ENNReal.ofNat_ne_top) (measure_mono h)

lemma box_sub {a1 b1 a2 b2 : ℝ} {M i : ℕ} (hM : 1 ≤ M) (hi : i < M) (ha1 : 1 ≤ a1) (hb1 : b1 ≤ 16)
    (ha2 : 1 ≤ a2) (hb2 : b2 ≤ 2) :
    Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i ⊆ rootBox :=
  Set.prod_mono (Set.Icc_subset_Icc ha1 hb1)
    (Set.prod_mono (Set.Icc_subset_Icc ha2 hb2) (slab_sub hM hi))

lemma vol_box (a1 b1 a2 b2 : ℝ) (M i : ℕ) :
    (volume (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i)).toReal =
      max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M) := by
  change ((volume.prod (volume.prod volume))
    (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i)).toReal = _
  rw [Measure.prod_prod, Measure.prod_prod]
  simp only [slab, Real.volume_Icc, Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  have h1 : (i : ℝ) / M + 1 / M - (i : ℝ) / M = 1 / M := by ring
  have h2 : max (1 / (M : ℝ)) 0 = 1 / M := max_eq_left (div_nonneg zero_le_one (Nat.cast_nonneg _))
  rw [h1, h2, max_comm (b1 - a1), max_comm (b2 - a2), mul_assoc]

lemma vol_split (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) (hsub : ∀ q ∈ S, 0 ≤ q.2.2 ∧ q.2.2 < 1)
    (M : ℕ) (hM : 1 ≤ M) :
    volume S = ∑ i ∈ Finset.range M, volume (S ∩ slabSet M i) := by
  have hU : S = ⋃ i ∈ Finset.range M, (S ∩ slabSet M i) := by
    ext q
    constructor
    · intro hq
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
      exact ⟨⌊(M : ℝ) * q.2.2⌋₊, floor_lt hM (hsub q hq).1 (hsub q hq).2, hq,
        mem_slab_floor hM (hsub q hq).1⟩
    · intro hq
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hq
      obtain ⟨i, _, h, _⟩ := hq
      exact h
  conv_lhs => rw [hU]
  apply measure_biUnion_finset
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro q ⟨_, hqi⟩ ⟨_, hqj⟩
    exact hij (slab_disj hM hqi hqj)
  · intro i _
    exact hS.inter (measurableSet_slabSet M i)

/-! The abstract slab summation. -/

theorem slab_sum {ι : Type*} (Ω : Finset ι) (φ : ι → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ))
    (hVm : MeasurableSet V) (hVsub : V ⊆ rootBox) (M : ℕ) (hM : 1 ≤ M)
    (D Dmax E H : ℝ) (NB : ℕ) (Bad : Finset ℕ)
    (hD0 : 0 ≤ D) (hDmax : D ≤ Dmax) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hbox : ∀ a1 b1 a2 b2 : ℝ, 1 ≤ a1 → b1 ≤ 16 → 1 ≤ a2 → b2 ≤ 2 → ∀ i < M,
      |(cnt Ω φ (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i) : ℝ) -
        D * (max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M))| ≤ E)
    (hbad : Bad.card ≤ NB)
    (hgood : ∀ i < M, i ∉ Bad → V ∩ slabSet M i = ∅ ∨
      ∃ sI tI sO tO : ℝ × ℝ, 1 ≤ sO.1 ∧ sO.2 ≤ 16 ∧ 1 ≤ tO.1 ∧ tO.2 ≤ 2 ∧
        sO.1 ≤ sI.1 ∧ sI.2 ≤ sO.2 ∧ tO.1 ≤ tI.1 ∧ tI.2 ≤ tO.2 ∧
        Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i ⊆ V ∧
        V ∩ slabSet M i ⊆ Set.Icc sO.1 sO.2 ×ˢ Set.Icc tO.1 tO.2 ×ˢ slab M i ∧
        max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) - max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1) ≤ H) :
    |(cnt Ω φ V : ℝ) - D * (volume V).toReal| ≤ 2 * M * E + Dmax * H + Dmax * 15 * NB / M := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hDm0 : 0 ≤ Dmax := hD0.trans hDmax
  have hV01 : ∀ q ∈ V, 0 ≤ q.2.2 ∧ q.2.2 < 1 := fun q hq => (hVsub hq).2.2
  have hVi : ∀ i, V ∩ slabSet M i ⊆ rootBox := fun i => Set.inter_subset_left.trans hVsub
  have hvolR : (volume V).toReal = ∑ i ∈ Finset.range M, (volume (V ∩ slabSet M i)).toReal := by
    rw [vol_split V hVm hV01 M hM, ENNReal.toReal_sum (fun i _ => vol_ne_top (hVi i))]
  have hHM : 0 ≤ Dmax * H / M := div_nonneg (mul_nonneg hDm0 hH) hM0.le
  have h15 : 0 ≤ Dmax * 15 / M := div_nonneg (mul_nonneg hDm0 (by norm_num)) hM0.le
  have hper : ∀ i ∈ Finset.range M,
      |(cnt Ω φ (V ∩ slabSet M i) : ℝ) - D * (volume (V ∩ slabSet M i)).toReal| ≤
        2 * E + Dmax * H / M + (if i ∈ Bad then Dmax * 15 / M else 0) := by
    intro i hi
    have hi' : i < M := Finset.mem_range.1 hi
    have hc0 : (0 : ℝ) ≤ cnt Ω φ (V ∩ slabSet M i) := Nat.cast_nonneg _
    have hv0 : 0 ≤ (volume (V ∩ slabSet M i)).toReal := ENNReal.toReal_nonneg
    -- the bound valid on every slab
    have hgen : |(cnt Ω φ (V ∩ slabSet M i) : ℝ) - D * (volume (V ∩ slabSet M i)).toReal| ≤
        E + Dmax * 15 / M := by
      have hsubB : V ∩ slabSet M i ⊆ Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ slab M i := by
        rintro ⟨s, t, r⟩ ⟨hq, hr⟩
        have h := hVsub hq
        exact ⟨h.1, h.2.1, hr⟩
      have hb := hbox 1 16 1 2 le_rfl le_rfl le_rfl le_rfl i hi'
      have hb' : max (0 : ℝ) (16 - 1) * max 0 (2 - 1) * (1 / M) = 15 / M := by
        rw [max_eq_right (by norm_num), max_eq_right (by norm_num)]
        ring
      rw [hb'] at hb
      have hcB : (cnt Ω φ (V ∩ slabSet M i) : ℝ) ≤ cnt Ω φ (Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ slab M i) := by
        exact_mod_cast cnt_mono Ω φ hsubB
      have hvB : (volume (V ∩ slabSet M i)).toReal ≤ 15 / M := by
        have h1 := vol_box 1 16 1 2 M i
        rw [hb'] at h1
        rw [← h1]
        exact ENNReal.toReal_mono (vol_ne_top (box_sub hM hi' le_rfl le_rfl le_rfl le_rfl))
          (measure_mono hsubB)
      have hDv : D * (volume (V ∩ slabSet M i)).toReal ≤ D * (15 / M) :=
        mul_le_mul_of_nonneg_left hvB hD0
      have hDD : D * (15 / M) ≤ Dmax * 15 / M := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hDmax (div_nonneg (by norm_num) hM0.le)
      have hDv0 : 0 ≤ D * (volume (V ∩ slabSet M i)).toReal := mul_nonneg hD0 hv0
      rw [abs_le]
      constructor
      · linarith
      · linarith [(abs_le.1 hb).2]
    by_cases hb : i ∈ Bad
    · rw [if_pos hb]
      linarith
    · rw [if_neg hb, add_zero]
      rcases hgood i hi' hb with h0 | h
      · rw [h0, cnt_empty, measure_empty, ENNReal.toReal_zero, Nat.cast_zero, mul_zero, sub_zero,
          abs_zero]
        linarith
      · obtain ⟨sI, tI, sO, tO, hsO1, hsO2, htO1, htO2, hsIO1, hsIO2, htIO1, htIO2, hIn, hOut,
          hgap⟩ := h
        have hO := hbox sO.1 sO.2 tO.1 tO.2 hsO1 hsO2 htO1 htO2 i hi'
        have hI := hbox sI.1 sI.2 tI.1 tI.2 (hsO1.trans hsIO1) (hsIO2.trans hsO2)
          (htO1.trans htIO1) (htIO2.trans htO2) i hi'
        have hInV : Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i ⊆ V ∩ slabSet M i :=
          fun q hq => ⟨hIn hq, hq.2.2⟩
        have c1 : (cnt Ω φ (V ∩ slabSet M i) : ℝ) ≤
            cnt Ω φ (Set.Icc sO.1 sO.2 ×ˢ Set.Icc tO.1 tO.2 ×ˢ slab M i) := by
          exact_mod_cast cnt_mono Ω φ hOut
        have c2 : (cnt Ω φ (Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i) : ℝ) ≤
            cnt Ω φ (V ∩ slabSet M i) := by
          exact_mod_cast cnt_mono Ω φ hInV
        have v1 : (volume (V ∩ slabSet M i)).toReal ≤
            max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) * (1 / M) := by
          rw [← vol_box]
          exact ENNReal.toReal_mono (vol_ne_top (box_sub hM hi' hsO1 hsO2 htO1 htO2))
            (measure_mono hOut)
        have v2 : max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1) * (1 / M) ≤
            (volume (V ∩ slabSet M i)).toReal := by
          rw [← vol_box]
          exact ENNReal.toReal_mono (vol_ne_top (hVi i)) (measure_mono hInV)
        have hO' := (abs_le.1 hO).2
        have hI' := (abs_le.1 hI).1
        have d1 := mul_le_mul_of_nonneg_left v1 hD0
        have d2 := mul_le_mul_of_nonneg_left v2 hD0
        have hgapM : (max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) -
            max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1)) * (1 / M) ≤ H * (1 / M) :=
          mul_le_mul_of_nonneg_right hgap (div_nonneg zero_le_one hM0.le)
        have hgapD := mul_le_mul_of_nonneg_left hgapM hD0
        have hDH : D * (H * (1 / M)) ≤ Dmax * H / M := by
          rw [mul_one_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDmax hH) hM0.le
        rw [abs_le]
        constructor
        · nlinarith
        · nlinarith
  have hcnt := cnt_split Ω φ V hV01 M hM
  rw [hcnt, hvolR, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum := Finset.sum_le_sum hper
  have hcalc : ∑ i ∈ Finset.range M, (2 * E + Dmax * H / M + (if i ∈ Bad then Dmax * 15 / M else 0))
      = M * (2 * E + Dmax * H / M) + ((Finset.range M ∩ Bad).card : ℝ) * (Dmax * 15 / M) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard : ((Finset.range M ∩ Bad).card : ℝ) ≤ NB := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hbad
  have hfin : (M : ℝ) * (2 * E + Dmax * H / M) + ((Finset.range M ∩ Bad).card : ℝ) * (Dmax * 15 / M)
      ≤ 2 * M * E + Dmax * H + Dmax * 15 * NB / M := by
    have e1 : (M : ℝ) * (2 * E + Dmax * H / M) = 2 * M * E + Dmax * H := by
      field_simp
    have e2 : ((Finset.range M ∩ Bad).card : ℝ) * (Dmax * 15 / M) ≤ (NB : ℝ) * (Dmax * 15 / M) :=
      mul_le_mul_of_nonneg_right hcard h15
    have e3 : (NB : ℝ) * (Dmax * 15 / M) = Dmax * 15 * NB / M := by ring
    linarith
  calc _ ≤ ∑ i ∈ Finset.range M, |(cnt Ω φ (V ∩ slabSet M i) : ℝ) -
        D * (volume (V ∩ slabSet M i)).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := hsum
    _ = _ := hcalc
    _ ≤ _ := hfin

/-- At most two slabs meet an order-convex set without lying inside it. -/
lemma boundary_count (C : Set ℝ) (hC : ∀ x y z : ℝ, x ≤ y → y ≤ z → x ∈ C → z ∈ C → y ∈ C)
    (M : ℕ) (hM : 1 ≤ M) [DecidablePred (fun i : ℕ => (∃ x ∈ slab M i, x ∈ C) ∧ (∃ y ∈ slab M i, y ∉ C))] :
    ((Finset.range M).filter
      (fun i => (∃ x ∈ slab M i, x ∈ C) ∧ (∃ y ∈ slab M i, y ∉ C))).card ≤ 2 := by
  set S := (Finset.range M).filter (fun i => (∃ x ∈ slab M i, x ∈ C) ∧ (∃ y ∈ slab M i, y ∉ C))
    with hSdef
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]
    simp
  · have hsub : S ⊆ {S.min' h, S.max' h} := by
      intro i hi
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      have h1 : S.min' h < i := lt_of_le_of_ne (S.min'_le i hi) (Ne.symm hne.1)
      have h2 : i < S.max' h := lt_of_le_of_ne (S.le_max' i hi) hne.2
      obtain ⟨⟨x, hx, hxC⟩, -⟩ := (Finset.mem_filter.1 (S.min'_mem h)).2
      obtain ⟨-, ⟨y, hy, hyC⟩⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨⟨z, hz, hzC⟩, -⟩ := (Finset.mem_filter.1 (S.max'_mem h)).2
      exact hyC (hC x y z (slab_lt hM h1 hx hy).le (slab_lt hM h2 hy hz).le hxC hzC)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- At most `#Bp` slabs contain a point of a finite set. -/
lemma breakpoint_count (Bp : Finset ℝ) (M : ℕ) (hM : 1 ≤ M)
    [DecidablePred (fun i : ℕ => ∃ b ∈ Bp, b ∈ slab M i)] :
    ((Finset.range M).filter (fun i => ∃ b ∈ Bp, b ∈ slab M i)).card ≤ Bp.card := by
  classical
  calc _ ≤ (Bp.image (fun b => ⌊(M : ℝ) * b⌋₊)).card := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨b, hb, hbi⟩ := (Finset.mem_filter.1 hi).2
        exact Finset.mem_image.2 ⟨b, hb, (mem_slab_iff hM (slab_nonneg hbi)).1 hbi⟩
    _ ≤ Bp.card := Finset.card_image_le

end SlabCore506

import RG534Region

/-! unit, module 4 of 4: assembly of `RootEdge487.RegionGrid`.
Gap bound proved: `δ * (2040 + 30 * cuts.card)`, then weakened to the frozen
`δ * (10240 * (|ν| T + 1) + 30 * cuts.card)`. -/

namespace RG534

open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

/-- Ambiguity of region membership on a cell gives ambiguity of one of its five conditions. -/
theorem amb_split {X : Data} {k : Kern} {ν : ℤ} {A B : ℝ} {p : Key X} {Q : Cell}
    (hQ : Q.set ⊆ rootBox)
    (h1 : ∃ q ∈ Q.set, q ∈ region X k ν A B p) (h2 : ¬ Q.set ⊆ region X k ν A B p) :
    ambP (P1 ν A B p.1) Q ∨ ambP (P2 ν A B p.1) Q ∨ ambP (P3 ν A B p.1) Q ∨
    ambP (P4 ν A B p.1) Q ∨ ambP (fun q => badRoot X k ν p.2.1 q.2.2) Q := by
  obtain ⟨q, hq, hqR⟩ := h1
  rw [Set.not_subset] at h2
  obtain ⟨q', hq', hq'R⟩ := h2
  rw [mem_region_iff] at hqR hq'R
  obtain ⟨_, ⟨a1, a2, a3, a4⟩, a5⟩ := hqR
  have hbox' := hQ hq'
  by_cases b1 : P1 ν A B p.1 q'
  · by_cases b2 : P2 ν A B p.1 q'
    · by_cases b3 : P3 ν A B p.1 q'
      · by_cases b4 : P4 ν A B p.1 q'
        · by_cases b5 : badRoot X k ν p.2.1 q'.2.2
          · exact absurd ⟨hbox', ⟨b1, b2, b3, b4⟩, b5⟩ hq'R
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, q', hq', a5, b5⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, q', hq', a4, b4⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨q, hq, q', hq', a3, b3⟩))
    · exact Or.inr (Or.inl ⟨q, hq, q', hq', a2, b2⟩)
  · exact Or.inl ⟨q, hq, q', hq', a1, b1⟩

/-- If badness is ambiguous on a cell, a cut lies in the closed hull of its `r`-slab. -/
theorem bad_slab {X : Data} {k : Kern} {ν : ℤ} {G : Finset (Site X)} {cuts : Finset ℝ}
    (hcuts : BadCuts X k ν G cuts) {N : ℕ} (hN : 1 ≤ N) {i j kk : ℕ}
    (hamb : ambP (fun q => badRoot X k ν G q.2.2) (mkCell N i j kk)) :
    ∃ b ∈ cuts, (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨q, hq, q', hq', h1, h2⟩ := hamb
  have bq := (mkCell_bounds hN hq).2.2
  have bq' := (mkCell_bounds hN hq').2.2
  obtain ⟨_, _, rq⟩ := mkCell_sub_rootBox hq
  obtain ⟨_, _, rq'⟩ := mkCell_sub_rootBox hq'
  apply h2
  refine (hcuts q.2.2 q'.2.2 rq rq' ?_).mp h1
  intro b hb
  by_cases hlo : (kk : ℝ) / N ≤ b
  · have hhi := hcon b hb hlo
    right
    exact max_lt (lt_of_le_of_lt bq.2 hhi) (lt_of_le_of_lt bq'.2 hhi)
  · left
    push_neg at hlo
    exact lt_min (lt_of_lt_of_le hlo bq.1) (lt_of_lt_of_le hlo bq'.1)

/-- At most two closed slabs `[k/N, (k+1)/N]` contain a given real. -/
theorem slabs_of_point (N : ℕ) (hN : 1 ≤ N) (b : ℝ) :
    ((Finset.range N).filter
      (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)).card ≤ 2 := by
  have hn := npos hN
  have hsub : (Finset.range N).filter
      (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N) ⊆
      (Finset.range N).filter
      (fun kk : ℕ => (N : ℝ) * b - 1 ≤ (kk : ℝ) ∧ (kk : ℝ) ≤ (N : ℝ) * b) := by
    intro kk hkk
    rw [Finset.mem_filter] at hkk ⊢
    obtain ⟨hr, h1, h2⟩ := hkk
    refine ⟨hr, ?_, ?_⟩
    · rw [le_div_iff₀ hn] at h2
      linarith [mul_comm b (N : ℝ)]
    · rw [div_le_iff₀ hn] at h1
      linarith [mul_comm b (N : ℝ)]
  refine le_trans (Finset.card_le_card hsub) ?_
  have hw := card_window N ((N : ℝ) * b - 1) ((N : ℝ) * b) (by linarith)
  have e : (N : ℝ) * b - ((N : ℝ) * b - 1) + 1 = 2 := by ring
  rw [e] at hw
  exact_mod_cast hw

open Classical in
/-- At most `2 * cuts.card` slabs contain a cut. -/
theorem marked_slabs (N : ℕ) (hN : 1 ≤ N) (cuts : Finset ℝ) :
    ((Finset.range N).filter (fun kk : ℕ =>
      ∃ b ∈ cuts, (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)).card ≤ 2 * cuts.card := by
  have hsub : (Finset.range N).filter (fun kk : ℕ =>
      ∃ b ∈ cuts, (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N) ⊆
      cuts.biUnion (fun b => (Finset.range N).filter
        (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)) := by
    intro kk hkk
    rw [Finset.mem_filter] at hkk
    obtain ⟨hr, b, hb, h1, h2⟩ := hkk
    rw [Finset.mem_biUnion]
    exact ⟨b, hb, Finset.mem_filter.mpr ⟨hr, h1, h2⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ cuts, ((Finset.range N).filter
          (fun kk : ℕ => (kk : ℝ) / N ≤ b ∧ b ≤ ((kk : ℝ) + 1) / N)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ cuts, 2 := Finset.sum_le_sum (fun b _ => slabs_of_point N hN b)
    _ = 2 * cuts.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `card_filter_prod3` on `dom N`. -/
theorem card_filter_dom (N c : ℕ) (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    (h : ∀ i < 15 * N, ∀ j < N, ((Finset.range N).filter (fun k => P (i, j, k))).card ≤ c) :
    ((dom N).filter P).card ≤ 15 * N * N * c :=
  card_filter_prod3 (15 * N) N N c P h

open Classical in
/-- The number of cells in `outside \ inside`. -/
theorem card_out_in {X : Data} {k : Kern} {ν : ℤ} {A B : ℝ} {p : Key X} {cuts : Finset ℝ}
    (S : Setup ν A B p.1) (hcuts : BadCuts X k ν p.2.1 cuts) {N : ℕ} (hN : 1 ≤ N) :
    (((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p)) \
      ((cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p))).card ≤
    15 * N * N * (4 * 34 + 2 * cuts.card) := by
  have c1 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P1 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).1)
  have c2 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P2 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).2.1)
  have c3 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P3 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).2.2.1)
  have c4 := card_filter_dom N 34 (fun x : ℕ × ℕ × ℕ => ambP (P4 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))
    (fun i hi j hj => (columns S hN hi hj).2.2.2)
  have cb := card_filter_dom N (2 * cuts.card)
    (fun x : ℕ × ℕ × ℕ => ∃ b ∈ cuts, (x.2.2 : ℝ) / N ≤ b ∧ b ≤ ((x.2.2 : ℝ) + 1) / N)
    (fun i _ j _ => marked_slabs N hN cuts)
  have hsub : ((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p)) \
      ((cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)) ⊆
      Finset.image (fun x : ℕ × ℕ × ℕ => mkCell N x.1 x.2.1 x.2.2)
      (((((dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P1 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2)) ∪
        (dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P2 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))) ∪
        (dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P3 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))) ∪
        (dom N).filter (fun x : ℕ × ℕ × ℕ => ambP (P4 ν A B p.1) (mkCell N x.1 x.2.1 x.2.2))) ∪
        (dom N).filter
          (fun x : ℕ × ℕ × ℕ => ∃ b ∈ cuts, (x.2.2 : ℝ) / N ≤ b ∧ b ≤ ((x.2.2 : ℝ) + 1) / N)) := by
    intro Q hQ
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hQ
    obtain ⟨⟨hQc, hex⟩, hnot⟩ := hQ
    have hns : ¬ Q.set ⊆ region X k ν A B p := fun h => hnot ⟨hQc, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQc
    rw [Finset.mem_image]
    refine ⟨x, ?_, rfl⟩
    have hsp := amb_split mkCell_sub_rootBox hex hns
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hsp with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hx, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hx, h⟩))
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, bad_slab hcuts hN h⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
  refine le_trans (Finset.card_union_le _ _) ?_
  refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) ?_
  have e : 15 * N * N * (4 * 34 + 2 * cuts.card) =
      15 * N * N * 34 + 15 * N * N * 34 + 15 * N * N * 34 + 15 * N * N * 34 +
        15 * N * N * (2 * cuts.card) := by ring
  rw [e]
  omega

/-- RootEdge487.RegionGrid (paper lines 994-996, 1000). -/
theorem regionGrid : RootEdge487.RegionGrid := by
  classical
  intro X k ν A B T δ p cuts hν hA hB hT hδ hδ' hνT hp hcuts
  obtain ⟨hprim, hz2⟩ := key_facts hp
  -- the mesh `N = ⌈1/δ⌉₊`
  have hδinv : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hNge : 1 / δ ≤ ((⌈1 / δ⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hNlt : ((⌈1 / δ⌉₊ : ℕ) : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈1 / δ⌉₊ := ⟨_, rfl⟩
  rw [← hNdef] at hNge hNlt
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hn := npos hN1
  -- standing data of the key
  have hm : |mz ν p.1| ≤ A * B / 2 := by
    unfold mz
    rw [abs_mul]
    have h1 : |(ν : ℝ)| * |((p.1.2 : ℤ) : ℝ)| ≤ |(ν : ℝ)| * T :=
      mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
    linarith
  have S : Setup ν A B p.1 := ⟨hν, hA, hB, hprim, hm⟩
  have hin_out : (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p) ⊆
      (cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    refine ⟨hQ.1, ?_⟩
    obtain ⟨hQc, hQs⟩ := hQ
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQc
    obtain ⟨h1, h2, h3⟩ := mem_dom.mp hx
    exact ⟨_, mkCell_corner hN1 h1 h2 h3, hQs (mkCell_corner hN1 h1 h2 h3)⟩
  refine ⟨cellsOf N, (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p),
    (cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p),
    ?_, hin_out, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · -- the number of cells
    have hd0 : δ ≠ 0 := hδ.ne'
    have hNd : (N : ℝ) * δ ≤ 5 / 4 := by
      have h1 : (N : ℝ) * δ < (1 / δ + 1) * δ := mul_lt_mul_of_pos_right hNlt hδ
      have e : (1 / δ + 1) * δ = 1 + δ := by field_simp
      linarith
    have hNd0 : 0 ≤ (N : ℝ) * δ := by positivity
    have hcube : ((N : ℝ) * δ) ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ hNd0 hNd 3
    have ez : δ ^ (-(3 : ℤ)) = 1 / δ ^ 3 := by
      rw [zpow_neg, one_div]
      norm_cast
    have hc : ((cellsOf N).card : ℝ) ≤ ((15 * N * N * N : ℕ) : ℝ) := by
      exact_mod_cast cellsOf_card
    have e2 : ((15 * N * N * N : ℕ) : ℝ) = 15 * ((N : ℝ) * δ) ^ 3 / δ ^ 3 := by
      push_cast
      field_simp
    have hd3 : 0 < δ ^ 3 := by positivity
    rw [ez]
    calc ((cellsOf N).card : ℝ) ≤ 15 * ((N : ℝ) * δ) ^ 3 / δ ^ 3 := by rw [← e2]; exact hc
      _ ≤ 15 * (5 / 4) ^ 3 / δ ^ 3 := by gcongr
      _ ≤ 64 / δ ^ 3 := by
          apply div_le_div_of_nonneg_right _ hd3.le
          norm_num
      _ = 64 * (1 / δ ^ 3) := by ring
  · -- validity
    intro Q hQ
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQ
    obtain ⟨h1, h2, h3⟩ := mem_dom.mp hx
    exact mkCell_valid hN1 h1 h2 h3
  · -- pairwise disjointness
    intro Q hQ Q' hQ' hne
    obtain ⟨x, hx, rfl⟩ := mem_cellsOf.mp hQ
    obtain ⟨y, hy, rfl⟩ := mem_cellsOf.mp hQ'
    have hxy : x ≠ y := by
      intro e
      exact hne (by rw [e])
    exact mkCell_disjoint hxy
  · -- cellUnion inside ⊆ region
    intro q hq
    obtain ⟨Q, hQ, hqQ⟩ := hq
    rw [Finset.mem_filter] at hQ
    exact hQ.2 hqQ
  · -- region ⊆ cellUnion outside
    intro q hq
    have hbox : q ∈ rootBox := (mem_region_iff.mp hq).1
    obtain ⟨x, hx, hqx⟩ := mem_cover hN1 hbox
    refine ⟨mkCell N x.1 x.2.1 x.2.2, ?_, hqx⟩
    rw [Finset.mem_filter]
    exact ⟨mem_cellsOf.mpr ⟨x, hx, rfl⟩, q, hqx, hq⟩
  · -- the volume gap
    have hsd := Finset.sum_sdiff hin_out (f := Cell.vol)
    have hvol : ∀ Q ∈ (cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p),
        Q.vol = 1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ)) := by
      intro Q hQ
      rw [Finset.mem_sdiff, Finset.mem_filter] at hQ
      obtain ⟨x, _, rfl⟩ := mem_cellsOf.mp hQ.1.1
      exact mkCell_vol
    rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul] at hsd
    have hcard := card_out_in S hcuts hN1
    have hcardR : (((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)).card : ℝ) ≤
        15 * (N : ℝ) * N * (136 + 2 * (cuts.card : ℝ)) := by
      have : ((((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)).card : ℕ) : ℝ) ≤
          ((15 * N * N * (4 * 34 + 2 * cuts.card) : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at this
      linarith
    have hN3 : 0 ≤ 1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ)) := by positivity
    have hstep : (((cellsOf N).filter (fun Q => ∃ q ∈ Q.set, q ∈ region X k ν A B p) \
        (cellsOf N).filter (fun Q => Q.set ⊆ region X k ν A B p)).card : ℝ) *
        (1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ))) ≤
        (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) := by
      have e : 15 * (N : ℝ) * N * (136 + 2 * (cuts.card : ℝ)) *
          (1 / (N : ℝ) * (1 / (N : ℝ)) * (1 / (N : ℝ))) =
          (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) := by
        field_simp
        ring
      rw [← e]
      exact mul_le_mul_of_nonneg_right hcardR hN3
    have h1N : 1 / (N : ℝ) ≤ δ := by
      rw [div_le_iff₀ hn]
      have := mul_le_mul_of_nonneg_left hNge hδ.le
      rw [mul_one_div_cancel hδ.ne'] at this
      linarith
    have hc0 : (0 : ℝ) ≤ 2040 + 30 * (cuts.card : ℝ) := by positivity
    have hνT0 : 0 ≤ |(ν : ℝ)| * T := mul_nonneg (abs_nonneg _) (by linarith)
    have hfin : (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) ≤
        δ * (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ)) := by
      calc (2040 + 30 * (cuts.card : ℝ)) * (1 / (N : ℝ)) ≤
            (2040 + 30 * (cuts.card : ℝ)) * δ := mul_le_mul_of_nonneg_left h1N hc0
        _ ≤ (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ)) * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ.le
            linarith
        _ = δ * (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ)) := by ring
    linarith

end RG534

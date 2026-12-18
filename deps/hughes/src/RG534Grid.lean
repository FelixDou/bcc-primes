import RG534Gen

/-! unit, module 2 of 4: the uniform endpoint-aware grid of `rootBox`.
Mesh `1/N`: `15N` pieces in `s ∈ [1,16]`, `N` in `t ∈ [1,2]`, `N` in `r ∈ [0,1)`.
The last `s` and `t` pieces are closed at the top (they contain `16`, resp. `2`);
every `r` piece is half-open, so `r = 1` is never covered, as in `rootBox`. -/

namespace RG534

open RootEdge487 EngineRoot

/-- The cell with index triple `(i, j, k)`. -/
noncomputable def mkCell (N i j k : ℕ) : Cell where
  a1 := 1 + (i : ℝ) / (N : ℝ)
  b1 := 1 + ((i : ℝ) + 1) / (N : ℝ)
  a2 := 1 + (j : ℝ) / (N : ℝ)
  b2 := 1 + ((j : ℝ) + 1) / (N : ℝ)
  a3 := (k : ℝ) / (N : ℝ)
  b3 := ((k : ℝ) + 1) / (N : ℝ)
  I1 := gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i
  I2 := gset (Set.Icc 1 2) 1 (N : ℝ) N j
  I3 := gset (Set.Ico 0 1) 0 (N : ℝ) N k

/-- Index triples. -/
def dom (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (15 * N) ×ˢ (Finset.range N ×ˢ Finset.range N)

open Classical in
/-- The grid. -/
noncomputable def cellsOf (N : ℕ) : Finset Cell :=
  (dom N).image (fun x => mkCell N x.1 x.2.1 x.2.2)

section grid
variable {N : ℕ}

theorem top_s (hN : 1 ≤ N) : (1 : ℝ) + ((15 * N : ℕ) : ℝ) / (N : ℝ) = 16 := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  rw [mul_div_assoc, div_self h0]
  norm_num

theorem top_t (hN : 1 ≤ N) : (1 : ℝ) + (N : ℝ) / (N : ℝ) = 2 := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self h0]
  norm_num

theorem top_r (hN : 1 ≤ N) : (0 : ℝ) + (N : ℝ) / (N : ℝ) = 1 := by
  have h0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self h0]
  norm_num

theorem npos (hN : 1 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

theorem hS1a (hN : 1 ≤ N) :
    Set.Ico (1 : ℝ) (1 + ((15 * N : ℕ) : ℝ) / (N : ℝ)) ⊆ Set.Icc 1 16 := by
  rw [top_s hN]
  exact Set.Ico_subset_Icc_self

theorem hS1b (hN : 1 ≤ N) :
    Set.Icc (1 : ℝ) 16 ⊆ Set.Icc 1 (1 + ((15 * N : ℕ) : ℝ) / (N : ℝ)) := by
  rw [top_s hN]

theorem hS2a (hN : 1 ≤ N) : Set.Ico (1 : ℝ) (1 + (N : ℝ) / (N : ℝ)) ⊆ Set.Icc 1 2 := by
  rw [top_t hN]
  exact Set.Ico_subset_Icc_self

theorem hS2b (hN : 1 ≤ N) : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc 1 (1 + (N : ℝ) / (N : ℝ)) := by
  rw [top_t hN]

theorem hS3a (hN : 1 ≤ N) : Set.Ico (0 : ℝ) (0 + (N : ℝ) / (N : ℝ)) ⊆ Set.Ico 0 1 := by
  rw [top_r hN]

theorem hS3b (hN : 1 ≤ N) : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc 0 (0 + (N : ℝ) / (N : ℝ)) := by
  rw [top_r hN]
  exact Set.Ico_subset_Icc_self

theorem mem_mkCell {i j k : ℕ} {q : ℝ × ℝ × ℝ} :
    q ∈ (mkCell N i j k).set ↔ q.1 ∈ gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i ∧
      q.2.1 ∈ gset (Set.Icc 1 2) 1 (N : ℝ) N j ∧ q.2.2 ∈ gset (Set.Ico 0 1) 0 (N : ℝ) N k := by
  simp only [Cell.set, mkCell, Set.mem_prod]

theorem mkCell_sub_rootBox {i j k : ℕ} : (mkCell N i j k).set ⊆ rootBox := by
  intro q hq
  rw [mem_mkCell] at hq
  exact ⟨gset_sub hq.1, gset_sub hq.2.1, gset_sub hq.2.2⟩

/-- Coordinates of a point of a cell lie in the closed hull of the cell. -/
theorem mkCell_bounds (hN : 1 ≤ N) {i j k : ℕ} {q : ℝ × ℝ × ℝ} (hq : q ∈ (mkCell N i j k).set) :
    q.1 ∈ Set.Icc (1 + (i : ℝ) / N) (1 + ((i : ℝ) + 1) / N) ∧
    q.2.1 ∈ Set.Icc (1 + (j : ℝ) / N) (1 + ((j : ℝ) + 1) / N) ∧
    q.2.2 ∈ Set.Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  rw [mem_mkCell] at hq
  have hn := npos hN
  have hM15 : 1 ≤ 15 * N := by omega
  refine ⟨gset_Icc hn hM15 (hS1b hN) hq.1, gset_Icc hn hN (hS2b hN) hq.2.1, ?_⟩
  have h3 := gset_Icc hn hN (hS3b hN) hq.2.2
  simpa only [zero_add] using h3

theorem mkCell_corner (hN : 1 ≤ N) {i j k : ℕ} (hi : i < 15 * N) (hj : j < N) (hk : k < N) :
    ((1 + (i : ℝ) / N, 1 + (j : ℝ) / N, (k : ℝ) / N) : ℝ × ℝ × ℝ) ∈ (mkCell N i j k).set := by
  rw [mem_mkCell]
  have hn := npos hN
  refine ⟨gset_corner hn (hS1a hN) hi, gset_corner hn (hS2a hN) hj, ?_⟩
  have h3 := gset_corner hn (hS3a hN) hk
  simpa only [zero_add] using h3

theorem mkCell_vol {i j k : ℕ} :
    (mkCell N i j k).vol = (1 / (N : ℝ)) * (1 / (N : ℝ)) * (1 / (N : ℝ)) := by
  simp only [Cell.vol, mkCell]
  ring

theorem mkCell_valid (hN : 1 ≤ N) {i j k : ℕ} (hi : i < 15 * N) (hj : j < N) (hk : k < N) :
    (mkCell N i j k).valid := by
  have hn := npos hN
  have hM15 : 1 ≤ 15 * N := by omega
  have hi' : (i : ℝ) + 1 ≤ 15 * (N : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
  have hk' : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hii : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N := by gcongr; linarith
  have hjj : (j : ℝ) / N ≤ ((j : ℝ) + 1) / N := by gcongr; linarith
  have hkk : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N := by gcongr; linarith
  have hi15 : ((i : ℝ) + 1) / N ≤ 15 := by rw [div_le_iff₀ hn]; linarith
  have hj1 : ((j : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hn]; linarith
  have hk1 : ((k : ℝ) + 1) / N ≤ 1 := by rw [div_le_iff₀ hn]; linarith
  have o1 : Set.Ioo (1 + (i : ℝ) / N) (1 + ((i : ℝ) + 1) / N) ⊆
      gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i := gset_Ioo hn (hS1a hN) hi
  have c1 : gset (Set.Icc 1 16) 1 (N : ℝ) (15 * N) i ⊆
      Set.Icc (1 + (i : ℝ) / N) (1 + ((i : ℝ) + 1) / N) :=
    fun _ hx => gset_Icc hn hM15 (hS1b hN) hx
  have o2 : Set.Ioo (1 + (j : ℝ) / N) (1 + ((j : ℝ) + 1) / N) ⊆
      gset (Set.Icc 1 2) 1 (N : ℝ) N j := gset_Ioo hn (hS2a hN) hj
  have c2 : gset (Set.Icc 1 2) 1 (N : ℝ) N j ⊆
      Set.Icc (1 + (j : ℝ) / N) (1 + ((j : ℝ) + 1) / N) :=
    fun _ hx => gset_Icc hn hN (hS2b hN) hx
  have o3 : Set.Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N) ⊆ gset (Set.Ico 0 1) 0 (N : ℝ) N k := by
    have h := gset_Ioo hn (hS3a hN) hk
    simpa only [zero_add] using h
  have c3 : gset (Set.Ico 0 1) 0 (N : ℝ) N k ⊆ Set.Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
    intro x hx
    have h := gset_Icc hn hN (hS3b hN) hx
    simpa only [zero_add] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, o1, c1, o2, c2, o3, c3, gset_sub,
    measurable_between o1 c1, measurable_between o2 c2, measurable_between o3 c3⟩
  · show (1 : ℝ) ≤ 1 + (i : ℝ) / N
    linarith
  · show 1 + (i : ℝ) / N ≤ 1 + ((i : ℝ) + 1) / N
    linarith
  · show 1 + ((i : ℝ) + 1) / N ≤ 16
    linarith
  · show (1 : ℝ) ≤ 1 + (j : ℝ) / N
    linarith
  · show 1 + (j : ℝ) / N ≤ 1 + ((j : ℝ) + 1) / N
    linarith
  · show 1 + ((j : ℝ) + 1) / N ≤ 2
    linarith
  · show (0 : ℝ) ≤ (k : ℝ) / N
    exact hk0
  · show (k : ℝ) / N ≤ ((k : ℝ) + 1) / N
    exact hkk
  · show ((k : ℝ) + 1) / N ≤ 1
    exact hk1

/-- Every point of `rootBox` lies in the cell of its index triple. -/
theorem mem_cover (hN : 1 ≤ N) {q : ℝ × ℝ × ℝ} (hq : q ∈ rootBox) :
    ∃ x ∈ dom N, q ∈ (mkCell N x.1 x.2.1 x.2.2).set := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hM15 : 1 ≤ 15 * N := by omega
  obtain ⟨m1, l1⟩ := gset_mem_idx (lo := 1) (n := (N : ℝ)) hM15 h1
  obtain ⟨m2, l2⟩ := gset_mem_idx (lo := 1) (n := (N : ℝ)) hN h2
  obtain ⟨m3, l3⟩ := gset_mem_idx (lo := 0) (n := (N : ℝ)) hN h3
  refine ⟨(gidx 1 (N : ℝ) (15 * N) q.1, gidx 1 (N : ℝ) N q.2.1, gidx 0 (N : ℝ) N q.2.2), ?_, ?_⟩
  · simp only [dom, Finset.mem_product, Finset.mem_range]
    exact ⟨l1, l2, l3⟩
  · rw [mem_mkCell]
    exact ⟨m1, m2, m3⟩

theorem mkCell_disjoint {x y : ℕ × ℕ × ℕ} (hxy : x ≠ y) :
    Disjoint (mkCell N x.1 x.2.1 x.2.2).set (mkCell N y.1 y.2.1 y.2.2).set := by
  simp only [Cell.set, mkCell]
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  by_cases e1 : x1 = y1
  · by_cases e2 : x2 = y2
    · have e3 : x3 ≠ y3 := by
        intro e3
        exact hxy (by rw [e1, e2, e3])
      exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inr (gset_disjoint e3))))
    · exact Set.disjoint_prod.mpr (Or.inr (Set.disjoint_prod.mpr (Or.inl (gset_disjoint e2))))
  · exact Set.disjoint_prod.mpr (Or.inl (gset_disjoint e1))

theorem cellsOf_card : (cellsOf N).card ≤ 15 * N * N * N := by
  classical
  unfold cellsOf
  calc ((dom N).image (fun x => mkCell N x.1 x.2.1 x.2.2)).card ≤ (dom N).card :=
        Finset.card_image_le
    _ = 15 * N * N * N := by
        simp only [dom, Finset.card_product, Finset.card_range]
        ring

theorem mem_cellsOf {Q : Cell} :
    Q ∈ cellsOf N ↔ ∃ x ∈ dom N, mkCell N x.1 x.2.1 x.2.2 = Q := by
  classical
  unfold cellsOf
  rw [Finset.mem_image]

theorem mem_dom {x : ℕ × ℕ × ℕ} : x ∈ dom N ↔ x.1 < 15 * N ∧ x.2.1 < N ∧ x.2.2 < N := by
  simp only [dom, Finset.mem_product, Finset.mem_range]

end grid

end RG534

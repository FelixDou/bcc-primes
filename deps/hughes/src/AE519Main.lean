import AE519Pairs

/-! The frozen `RootEdge487.ArithmeticExpansion` (n109). A nonzero bad arithmetic summand
lifts to a counted pair: `ν ∣ det` gives `z` with `gE(z) = posA t`, and `PathBoundAt` at
`R = 1`, used once at `n = 1`, puts `z` in `boxT T`. `Finset.sum_bij_ne_zero` reindexes, and
the fibres over a key give `weight * count`. -/

namespace AE519Main
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487
open AE519Geometry AE519Base AE519Good AE519Arith AE519Pairs

set_option backward.isDefEq.respectTransparency false

lemma boxT_of_abs (T : ℝ) (z : Vec) (hz : |(z.1 : ℝ)| ≤ T ∧ |(z.2 : ℝ)| ≤ T) :
    z ∈ boxT T := by
  have h1 : z.1 ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hz.1)
  have h2 : -z.1 ≤ ⌊T⌋ := Int.le_floor.mpr (by
    push_cast
    exact (neg_le_abs _).trans hz.1)
  have h3 : z.2 ≤ ⌊T⌋ := Int.le_floor.mpr ((le_abs_self _).trans hz.2)
  have h4 : -z.2 ≤ ⌊T⌋ := Int.le_floor.mpr (by
    push_cast
    exact (neg_le_abs _).trans hz.2)
  simp only [boxT, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The single use of `PathBoundAt`: the one-step sequence `e1, z` at the root of `Q`. -/
lemma one_step_bound (ν : ℤ) (k : Kern) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hbound : PathBoundAt ν k A B T 1) (Q z : Vec) (hQb : Q ∈ boxPts A B)
    (hzb : image ν Q z ∈ boxPts A B) (D a' b' : ℕ)
    (henv : env k e1 z D a' b' ≠ 0 ∨ env k z e1 D a' b' ≠ 0) :
    z ∈ boxT T := by
  have hQ := box_primitive hQb
  have hu := box_pos hA hQb
  have hr := root_ranges A B hA Q hQb
  have hfirst : ∀ j ≤ 1,
      A ≤ (gEr ν A B ((Q.1 : ℝ) / A) ((Q.2 : ℝ) / B) ((cOf Q : ℝ) / Q.1)
        (if j = 0 then e1 else z)).1 ∧
      (gEr ν A B ((Q.1 : ℝ) / A) ((Q.2 : ℝ) / B) ((cOf Q : ℝ) / Q.1)
        (if j = 0 then e1 else z)).1 ≤ 16 * A := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp only [↓reduceIte]
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) Q hQ hu e1, image_e1]
      have hw := ((box_mem A B Q).mp hQb).2
      exact ⟨hw.1, hw.2.1⟩
    · simp only [one_ne_zero, ↓reduceIte]
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) Q hQ hu z]
      have hw := ((box_mem A B _).mp hzb).2
      exact ⟨hw.1, hw.2.1⟩
  have hsteps : ∀ j < 1,
      env k (if j = 0 then e1 else z) (if j + 1 = 0 then e1 else z)
          ((fun _ : ℕ => D) j) ((fun _ : ℕ => a') j) ((fun _ : ℕ => b') j) ≠ 0 ∨
        env k (if j + 1 = 0 then e1 else z) (if j = 0 then e1 else z)
          ((fun _ : ℕ => D) j) ((fun _ : ℕ => a') j) ((fun _ : ℕ => b') j) ≠ 0 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa only [↓reduceIte, zero_add, one_ne_zero] using henv
  have hb := hbound ((Q.1 : ℝ) / A) ((Q.2 : ℝ) / B) ((cOf Q : ℝ) / Q.1) 1
    (fun j => if j = 0 then e1 else z) (fun _ => D) (fun _ => a') (fun _ => b')
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 le_rfl (by norm_num) (by simp only [↓reduceIte])
    hfirst hsteps 1 le_rfl
  simp only [one_ne_zero, ↓reduceIte] at hb
  exact boxT_of_abs T z hb

variable (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ)

/-- Every nonzero bad arithmetic summand is the image of a counted pair. -/
lemma covers (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (hbound : PathBoundAt ν k A B T 1) (comp rev : Bool)
    (x : AState X A B × AState X A B)
    (hx : ‖arithK X k L A0 ν A B comp rev x.1 x.2‖ *
        (if GoodA X k ν (posA x.1) (grpA x.1) then (0 : ℝ) else 1) ≠ 0) :
    ∃ v : Pair X k ν A B T, pairMap X k ν A B T hA hB hband v = x := by
  obtain ⟨s, t⟩ := x
  have hbad : ¬ GoodA X k ν (posA s) (grpA s) := by
    intro hg
    apply hx
    simp only [if_pos hg, mul_zero]
  have hne : arithK X k L A0 ν A B comp rev s t ≠ 0 := by
    intro h0
    apply hx
    simp only [h0, norm_zero, zero_mul]
  obtain ⟨hj, hdiv⟩ := arithK_ne_zero X k L A0 ν hν A B comp rev s t hne
  have hQb : posA s ∈ boxPts A B := s.1.1.2
  have hQ := box_primitive hQb
  have hu := box_pos hA hQb
  have htb : posA t ∈ boxPts A B := t.1.1.2
  obtain ⟨z, hz, hzQ⟩ := image_onto ν (posA s).1 (cOf (posA s)) (posA s).2 (dRoot (posA s))
    (canonical (posA s) hQ hu).2.2 (posA t) (box_primitive htb) hdiv
  have hzQ' : posA t = image ν (posA s) z := hzQ.symm
  have hK := arithK_eq X k L A0 ν hν hk hband A B comp rev s t (posA s) z hQ hu rfl hzQ' hj
  have hmod : modelK k comp rev e1 z (DprodG X (grpA s) (grpA t))
      (aprodG X (grpA s) (grpA t)) (bprodG X (grpA s) (grpA t)) ≠ 0 := by
    intro h0
    apply hne
    rw [hK, h0, mul_zero]
  obtain ⟨a', b', henv⟩ := env_of_modelK k comp rev z _ _ _ hmod
  have hzb : image ν (posA s) z ∈ boxPts A B := by rw [← hzQ']; exact htb
  have hzT := one_step_bound ν k A B T hA hB hbound (posA s) z hQb hzb _ a' b' henv
  have hlineS : ∀ q ∈ grpA s, ellP (val q) ν (posA s).1 (cOf (posA s)) = lineP (val q) e1 :=
    fun q hq => (src_line X ν hband (posA s) hQ hu q).mp (s.2.2 q hq)
  have hlineT : ∀ q ∈ grpA t, ellP (val q) ν (posA s).1 (cOf (posA s)) = lineP (val q) z := by
    intro q hq
    apply (image_line X ν hband (posA s) z hQ hu hz.1 q).mp
    rw [← hzQ']
    exact t.2.2 q hq
  have hkey : ((z, grpA s, grpA t) : Key X) ∈ keys X ν T := by
    apply (keys_mem X ν T _).mpr
    refine ⟨⟨⟨hzT, hz⟩, s.2.1, t.2.1⟩, hj, ?_⟩
    intro q hq
    rw [Finset.mem_inter] at hq
    exact (hlineS q hq.1).symm.trans (hlineT q hq.2)
  have hr := root_ranges A B hA (posA s) hQb
  have hw := ((box_mem A B _).mp hQb).2
  have hmem : (((z, grpA s, grpA t) : Key X), posA s) ∈ pairSet X k ν A B T := by
    apply (pair_mem X k ν A B T _).mpr
    refine ⟨hkey, hQb, ⟨?_, ?_, (bad_iff X k ν _ (posA s) hQ hu).mp hbad⟩, hlineS, hlineT⟩
    · refine ⟨⟨hr.1, hr.2.1⟩, ⟨?_, ?_⟩, hr.2.2.1, hr.2.2.2⟩
      · exact (le_div_iff₀ hB).mpr (by simpa using hw.2.2.1)
      · exact (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hw.2.2.2)
    · change InW A B (gEr ν A B (((posA s).1 : ℝ) / A) (((posA s).2 : ℝ) / B)
        ((cOf (posA s) : ℝ) / (posA s).1) z)
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) (posA s) hQ hu z]
      exact ((box_mem A B _).mp hzb).2
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact hzQ
    · rfl

lemma pair_sum_eq (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y) (hA : 0 < A) (hB : 0 < B)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (hbound : PathBoundAt ν k A B T 1) (comp rev : Bool) :
    (∑ v : Pair X k ν A B T, weight X k comp rev v.1.1) =
      ∑ x : AState X A B × AState X A B, ‖arithK X k L A0 ν A B comp rev x.1 x.2‖ *
        (if GoodA X k ν (posA x.1) (grpA x.1) then (0 : ℝ) else 1) := by
  apply Finset.sum_bij_ne_zero (fun v _ _ => pairMap X k ν A B T hA hB hband v)
  · intro v _ _
    exact Finset.mem_univ _
  · intro v _ _ w _ _ he
    exact pair_inj X k ν A B T hA hB hband hν he
  · intro x _ hx
    obtain ⟨v, hv⟩ := covers X k L A0 ν A B T hν hk hA hB hband hbound comp rev x hx
    refine ⟨v, Finset.mem_univ _, ?_, hv⟩
    rw [pair_weight X k ν A B T hA hB hband L A0 hν hk comp rev v, hv]
    exact hx
  · intro v _ _
    exact pair_weight X k ν A B T hA hB hband L A0 hν hk comp rev v

lemma pair_sum_counts (comp rev : Bool) :
    (∑ v : Pair X k ν A B T, weight X k comp rev v.1.1) =
      ∑ p ∈ keys X ν T, weight X k comp rev p * (count X k ν A B p : ℝ) := by
  change (∑ v : ↥(pairSet X k ν A B T),
    (fun t : Key X × Vec => weight X k comp rev t.1) (v : Key X × Vec)) = _
  rw [Finset.sum_coe_sort (pairSet X k ν A B T)
    (fun t : Key X × Vec => weight X k comp rev t.1)]
  unfold pairSet
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ Q ∈ boxPts A B, if
    ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∈ region X k ν A B p ∧ linesAt X ν p Q
    then weight X k comp rev p else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [count, mul_comm]

/-- `RootEdge487.ArithmeticExpansion` (n109), with no assumed node. -/
theorem arithmeticExpansion : RootEdge487.ArithmeticExpansion := by
  intro X k L A0 ν A B T hν hA hB _hT _hBand hband hk hbound comp rev
  unfold oneMass
  congr 1
  rw [← pair_sum_counts X k ν A B T comp rev,
    pair_sum_eq X k L A0 ν A B T hν hk hA hB hband hbound comp rev]
  exact (Fintype.sum_prod_type' (fun s t : AState X A B =>
    ‖arithK X k L A0 ν A B comp rev s t‖ *
      (if GoodA X k ν (posA s) (grpA s) then (0 : ℝ) else 1))).symm

end AE519Main

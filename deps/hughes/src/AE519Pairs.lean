import AE519Arith

/-! Pairs `(p, Q)` with `p = (z, G, H) ∈ keys` and `Q` counted by `count p`, and the map to
the arithmetic pair `((Q, G), (gE(z), H))`. It is injective and preserves the summand. -/

namespace AE519Pairs
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487
open AE519Geometry AE519Base AE519Good AE519Arith

set_option backward.isDefEq.respectTransparency false

lemma keys_mem (X : Data) (ν : ℤ) (T : ℝ) (p : Key X) :
    p ∈ keys X ν T ↔
      ((p.1 ∈ boxT T ∧ Cnu ν p.1) ∧ IsG (setup X) p.2.1 ∧ IsG (setup X) p.2.2) ∧
        JoinedG X p.2.1 p.2.2 ∧ ∀ q ∈ p.2.1 ∩ p.2.2, lineP (val q) e1 = lineP (val q) p.1 := by
  simp only [keys, lists, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]

noncomputable def pairSet (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) : Finset (Key X × Vec) :=
  ((keys X ν T) ×ˢ boxPts A B).filter (fun v =>
    ((v.2.1 : ℝ) / A, (v.2.2 : ℝ) / B, (cOf v.2 : ℝ) / v.2.1) ∈ region X k ν A B v.1 ∧
      linesAt X ν v.1 v.2)

abbrev Pair (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) := ↥(pairSet X k ν A B T)

lemma pair_mem (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (v : Key X × Vec) :
    v ∈ pairSet X k ν A B T ↔
      v.1 ∈ keys X ν T ∧ v.2 ∈ boxPts A B ∧
        (((v.2.1 : ℝ) / A, (v.2.2 : ℝ) / B, (cOf v.2 : ℝ) / v.2.1) ∈ rootBox ∧
          InW A B (gEr ν A B ((v.2.1 : ℝ) / A) ((v.2.2 : ℝ) / B) ((cOf v.2 : ℝ) / v.2.1)
            v.1.1) ∧
          badRoot X k ν v.1.2.1 ((cOf v.2 : ℝ) / v.2.1)) ∧
        linesAt X ν v.1 v.2 := by
  simp only [pairSet, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

variable (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ)
  (hA : 0 < A) (hB : 0 < B)
  (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)

include hA hB in
lemma pair_image_box (v : Pair X k ν A B T) : image ν v.1.2 v.1.1.1 ∈ boxPts A B := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hk := (keys_mem X ν T _).mp hv.1
  have hu := box_pos hA hv.2.1
  apply (box_mem A B _).mpr
  refine ⟨image_primitive ν v.1.2 _ (box_primitive hv.2.1) hu hk.1.1.2, ?_⟩
  have hi := hv.2.2.1.2.1
  rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) v.1.2 (box_primitive hv.2.1) hu] at hi
  exact hi

/-- The source state `(Q, G)`. -/
noncomputable def srcState (v : Pair X k ν A B T) : AState X A B := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hk := (keys_mem X ν T _).mp hv.1
  refine ⟨(⟨v.1.2, hv.2.1⟩, v.1.1.2.1), hk.1.2.1, ?_⟩
  intro q hq
  exact (src_line X ν hband v.1.2 (box_primitive hv.2.1) (box_pos hA hv.2.1) q).mpr
    (hv.2.2.2.1 q hq)

/-- The target state `(gE(z), H)`. -/
noncomputable def tgtState (v : Pair X k ν A B T) : AState X A B := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hk := (keys_mem X ν T _).mp hv.1
  refine ⟨(⟨image ν v.1.2 v.1.1.1, pair_image_box X k ν A B T hA hB v⟩, v.1.1.2.2),
    hk.1.2.2, ?_⟩
  intro q hq
  exact (image_line X ν hband v.1.2 v.1.1.1 (box_primitive hv.2.1) (box_pos hA hv.2.1)
    hk.1.1.2.1 q).mpr (hv.2.2.2.2 q hq)

noncomputable def pairMap (v : Pair X k ν A B T) : AState X A B × AState X A B :=
  (srcState X k ν A B T hA hband v, tgtState X k ν A B T hA hB hband v)

lemma src_pos (v : Pair X k ν A B T) : posA (srcState X k ν A B T hA hband v) = v.1.2 := rfl

lemma src_grp (v : Pair X k ν A B T) :
    grpA (srcState X k ν A B T hA hband v) = v.1.1.2.1 := rfl

lemma tgt_pos (v : Pair X k ν A B T) :
    posA (tgtState X k ν A B T hA hB hband v) = image ν v.1.2 v.1.1.1 := rfl

lemma tgt_grp (v : Pair X k ν A B T) :
    grpA (tgtState X k ν A B T hA hB hband v) = v.1.1.2.2 := rfl

lemma pair_inj (hν : ν ≠ 0) : Function.Injective (pairMap X k ν A B T hA hB hband) := by
  intro v w he
  have h1 : v.1.2 = w.1.2 :=
    congrArg (fun x : AState X A B × AState X A B => posA x.1) he
  have h2 : v.1.1.2.1 = w.1.1.2.1 :=
    congrArg (fun x : AState X A B × AState X A B => grpA x.1) he
  have h3 : image ν v.1.2 v.1.1.1 = image ν w.1.2 w.1.1.1 :=
    congrArg (fun x : AState X A B × AState X A B => posA x.2) he
  have h4 : v.1.1.2.2 = w.1.1.2.2 :=
    congrArg (fun x : AState X A B × AState X A B => grpA x.2) he
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  rw [← h1] at h3
  have hz := image_inj ν v.1.2 hν (box_primitive hv.2.1) (box_pos hA hv.2.1) h3
  apply Subtype.ext
  apply Prod.ext
  · exact Prod.ext hz (Prod.ext h2 h4)
  · exact h1

/-- The arithmetic summand at the image of a pair is the weight of its key. -/
lemma pair_weight (L A0 : ℝ) (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y) (comp rev : Bool)
    (v : Pair X k ν A B T) :
    weight X k comp rev v.1.1 =
      ‖arithK X k L A0 ν A B comp rev (pairMap X k ν A B T hA hB hband v).1
          (pairMap X k ν A B T hA hB hband v).2‖ *
        (if GoodA X k ν (posA (pairMap X k ν A B T hA hB hband v).1)
            (grpA (pairMap X k ν A B T hA hB hband v).1) then (0 : ℝ) else 1) := by
  have hv := (pair_mem X k ν A B T v.1).mp v.2
  have hkey := (keys_mem X ν T _).mp hv.1
  have hQ := box_primitive hv.2.1
  have hu := box_pos hA hv.2.1
  have hbad : ¬ GoodA X k ν v.1.2 v.1.1.2.1 := (bad_iff X k ν _ v.1.2 hQ hu).mpr hv.2.2.1.2.2
  change weight X k comp rev v.1.1 =
    ‖arithK X k L A0 ν A B comp rev (srcState X k ν A B T hA hband v)
        (tgtState X k ν A B T hA hB hband v)‖ *
      (if GoodA X k ν v.1.2 v.1.1.2.1 then (0 : ℝ) else 1)
  rw [if_neg hbad, mul_one,
    norm_arithK X k L A0 ν hν hk hband A B comp rev (srcState X k ν A B T hA hband v)
      (tgtState X k ν A B T hA hB hband v) v.1.2 v.1.1.1 hQ hu rfl rfl hkey.2.1]
  rfl

end AE519Pairs

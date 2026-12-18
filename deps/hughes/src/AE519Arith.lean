import AE519Good

/-! The four modes of `arithK` at a pair of states whose positions are `gE(e1) = Q` and
`gE(z)`: each equals `edgeC * modelK` at `(e1, z)`, with the reversed mode at `(z, e1)` and
`a, b` swapped. Non-joined pairs give zero; a nonzero entry forces `ν ∣ det`. -/

namespace AE519Arith
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487
open AE519Geometry AE519Base AE519Good

lemma arithK_not_joined (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (comp rev : Bool)
    (s t : AState X A B) (hj : ¬ JoinedG X (grpA s) (grpA t)) :
    arithK X k L A0 ν A B comp rev s t = 0 := by
  have hj' : ¬ JoinedG X (grpA t) (grpA s) := fun h => hj ((joined_symm X _ _).mp h)
  cases comp <;> cases rev <;>
    simp only [arithK, kNuRaw, kNuComp, if_neg hj, if_neg hj', Bool.false_eq_true,
      ↓reduceIte]

lemma arithK_eq (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (A B : ℝ) (comp rev : Bool) (s t : AState X A B) (Q z : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1)
    (hs : posA s = Q) (ht : posA t = image ν Q z) (hj : JoinedG X (grpA s) (grpA t)) :
    arithK X k L A0 ν A B comp rev s t =
      (edgeC X : ℂ) * modelK k comp rev e1 z (DprodG X (grpA s) (grpA t))
        (aprodG X (grpA s) (grpA t)) (bprodG X (grpA s) (grpA t)) := by
  have hg := (canonical Q hQ hu).2.2
  have hM := AE519Measure.measurableSet_M1 L A0 k.Y
  have hNu := AE519Measure.measurableSet_M1nu L A0 k.Y ν
  have hs' : posA s = image ν Q e1 := by rw [hs, image_e1]
  have hj' : JoinedG X (grpA t) (grpA s) := (joined_symm X _ _).mp hj
  have hD : DprodG X (grpA t) (grpA s) = DprodG X (grpA s) (grpA t) := by
    simp only [DprodG, Finset.inter_comm]
  have ha : aprodG X (grpA t) (grpA s) = bprodG X (grpA s) (grpA t) := rfl
  have hb : bprodG X (grpA t) (grpA s) = aprodG X (grpA s) (grpA t) := rfl
  have hc := list_coprime X ν hband (grpA s) (grpA t)
  cases comp <;> cases rev
  · simp only [arithK, modelK, kNuRaw, if_pos hj, Bool.false_eq_true, ↓reduceIte]
    rw [hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν hg hM hNu
      e1 z _ _ _ hc).1]
  · simp only [arithK, modelK, kNuRaw, if_pos hj', Bool.false_eq_true, ↓reduceIte]
    rw [hD, ha, hb, hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν
      hg hM hNu z e1 _ _ _ hc).1]
  · simp only [arithK, modelK, kNuComp, if_pos hj, Bool.false_eq_true, ↓reduceIte]
    rw [hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν hg hM hNu
      e1 z _ _ _ hc).2.1]
  · simp only [arithK, modelK, kNuComp, if_pos hj', Bool.false_eq_true, ↓reduceIte]
    rw [hD, ha, hb, hs', ht, (AE519Kernel.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν
      hg hM hNu z e1 _ _ _ hc).2.1]

lemma norm_arithK (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (A B : ℝ) (comp rev : Bool) (s t : AState X A B) (Q z : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1)
    (hs : posA s = Q) (ht : posA t = image ν Q z) (hj : JoinedG X (grpA s) (grpA t)) :
    ‖arithK X k L A0 ν A B comp rev s t‖ = weight X k comp rev (z, grpA s, grpA t) := by
  rw [arithK_eq X k L A0 ν hν hk hband A B comp rev s t Q z hQ hu hs ht hj]
  rfl

lemma arithK_ne_zero (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0) (A B : ℝ)
    (comp rev : Bool) (s t : AState X A B) (h : arithK X k L A0 ν A B comp rev s t ≠ 0) :
    JoinedG X (grpA s) (grpA t) ∧ ν ∣ Count.det (posA s) (posA t) := by
  have hj : JoinedG X (grpA s) (grpA t) := by
    by_contra hn
    exact h (arithK_not_joined X k L A0 ν A B comp rev s t hn)
  refine ⟨hj, ?_⟩
  by_contra hd
  have hd' : ¬ ν ∣ Count.det (posA t) (posA s) := fun h' => hd ((det_swap ν _ _).mp h')
  have hM := AE519Measure.measurableSet_M1nu L A0 k.Y ν
  have hj' : JoinedG X (grpA t) (grpA s) := (joined_symm X _ _).mp hj
  apply h
  cases comp <;> cases rev
  · simp only [arithK, kNuRaw, if_pos hj, Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd).1, mul_zero]
  · simp only [arithK, kNuRaw, if_pos hj', Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd').1, mul_zero]
  · simp only [arithK, kNuComp, if_pos hj, Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd).2.1, mul_zero]
  · simp only [arithK, kNuComp, if_pos hj', Bool.false_eq_true, ↓reduceIte]
    rw [(AE519Kernel.vanish L A0 k ν hν hM _ _ _ _ _ hd').2.1, mul_zero]

/-- A nonzero model kernel at `(e1, z)` has a nonzero envelope in one orientation, with
one choice of the step data (`a, b` in the forward mode, `b, a` in the reversed mode). -/
lemma env_of_modelK (k : Kern) (comp rev : Bool) (z : Vec) (D a b : ℕ)
    (h : modelK k comp rev e1 z D a b ≠ 0) :
    ∃ a' b' : ℕ, env k e1 z D a' b' ≠ 0 ∨ env k z e1 D a' b' ≠ 0 := by
  cases comp <;> cases rev
  · refine ⟨a, b, Or.inl ?_⟩
    intro he
    apply h
    simp only [modelK, PsiRaw, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]
  · refine ⟨b, a, Or.inr ?_⟩
    intro he
    apply h
    simp only [modelK, PsiRaw, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]
  · refine ⟨a, b, Or.inl ?_⟩
    intro he
    apply h
    simp only [modelK, PsiComp, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]
  · refine ⟨b, a, Or.inr ?_⟩
    intro he
    apply h
    simp only [modelK, PsiComp, he, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero,
      zero_mul]

end AE519Arith

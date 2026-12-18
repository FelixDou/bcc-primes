import EngineB

namespace BNonVacProof

/-- One admissible position and its determinant-one companion. -/
def onePosition : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau, Count.e1]

def oneCompanion : Count.CompanionChoice onePosition where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det, Count.e1]

noncomputable def exactBand (c w : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Real.exp (c*w)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))

noncomputable def bandData (K J : ℕ) (c : ℝ) (w : Fin K → ℝ) : Dirty.Data where
  K := K
  J := J
  band := fun i => exactBand c (w i)
  w := w
  ρ := 0
  Zz := onePosition
  W := oneCompanion

theorem in_exactBand (c w : ℝ) (p : ℕ) (hp : p.Prime)
    (hlo : Real.exp w < (p : ℝ)) (hhi : (p : ℝ) ≤ Real.exp (c*w)) :
    p ∈ exactBand c w := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_, hp, hlo⟩
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hhi)

/-- Assemble independently chosen per-band subsets and a positive omission product. -/
theorem group_omission (X : Dirty.Data) (s : Fin X.K → Finset ℕ)
    (hsub : ∀ i, s i ⊆ Dirty.P X i) (hcard : ∀ i, (s i).card = X.J+1) :
    ∃ G : Finset (Dirty.Site X), Reg.IsG (Dirty.setup X) G ∧
      ∃ D : ℕ, Dirty.IsOmission X G D ∧ 0 < D := by
  classical
  let e (i : Fin X.K) : {p : ℕ // p ∈ s i} ↪ {p : ℕ // p ∈ Dirty.P X i} :=
    { toFun := fun p => ⟨p.1, hsub i p.2⟩
      inj' := by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun q : {p : ℕ // p ∈ Dirty.P X i} => q.1) h }
  let t : (i : Fin X.K) → Finset {p : ℕ // p ∈ Dirty.P X i} := fun i =>
    (s i).attach.map (e i)
  have htcard (i : Fin X.K) : (t i).card = X.J+1 := by
    simp [t, hcard]
  let G : Finset (Dirty.Site X) := Finset.univ.sigma t
  have hG : Reg.IsG (Dirty.setup X) G := by
    change ∀ i : Fin X.K,
      ((Finset.univ.sigma t).filter (fun p => p.1 = i)).card = X.J+1
    intro i
    simp only [Finset.filter_sigma, Finset.card_sigma, Finset.filter_const, apply_ite,
      htcard, Finset.card_empty]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp only [hbi, ite_false]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have htne (i : Fin X.K) : (t i).Nonempty := by
    apply Finset.card_pos.mp
    rw [htcard]
    omega
  choose a ha using htne
  let o : Fin X.K → Dirty.Site X := fun i => ⟨i, a i⟩
  have ho (i : Fin X.K) : o i ∈ G ∧ (o i).1 = i := by
    constructor
    · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ha i⟩
    · rfl
  let D := ∏ q ∈ G \ Finset.univ.image o, Dirty.val (X := X) q
  refine ⟨G, hG, D, ⟨o, ho, rfl⟩, ?_⟩
  apply Finset.prod_pos
  intro q _
  exact (Finset.mem_filter.mp q.2.property).2.pos

end BNonVacProof

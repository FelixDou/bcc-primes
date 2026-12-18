import DirtyDefs

/-! Generic facts for the proof of `Dirty.RawF1` (n20):
for joined states `G \ G'` and `G' \ G` meet every band once (line 661), transversals,
and facts about the sites of the paper's instance. -/

namespace Dirty
namespace R271

open Reg Count

section Gen

variable {D : Setup}

/-- If `G` meets every band in `J+1` sites and `G ∩ H` in `J`, then `G \ H` meets every band once. -/
theorem card_sdiff_band (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (i : Fin D.K) :
    ((G \ H).filter (fun p => D.band p = i)).card = 1 := by
  have hsub : (G ∩ H).filter (fun p => D.band p = i) ⊆ G.filter (fun p => D.band p = i) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : (G \ H).filter (fun p => D.band p = i) =
      G.filter (fun p => D.band p = i) \ (G ∩ H).filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, hG i, hJ i]
  omega

/-- Joined states: `G_s \ G_t` meets every band once. -/
theorem card_band_st {s t : State D} (hj : Joined D s t) (i : Fin D.K) :
    ((grp s \ grp t).filter (fun p => D.band p = i)).card = 1 :=
  card_sdiff_band (grp s) (grp t) s.2 hj i

/-- Joined states: `G_t \ G_s` meets every band once. -/
theorem card_band_ts {s t : State D} (hj : Joined D s t) (i : Fin D.K) :
    ((grp t \ grp s).filter (fun p => D.band p = i)).card = 1 :=
  card_sdiff_band (grp t) (grp s) t.2 (fun i => by rw [Finset.inter_comm]; exact hj i) i

/-- A set meeting every band once is the image of a transversal `o` with `band (o i) = i`. -/
theorem exists_transversal (A : Finset D.S)
    (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1) :
    ∃ o : Fin D.K → D.S, (∀ i, o i ∈ A ∧ D.band (o i) = i) ∧ A = Finset.univ.image o ∧
      (∀ i, A.filter (fun p => D.band p = i) = {o i}) := by
  have h : ∀ i, ∃ a, A.filter (fun p => D.band p = i) = {a} := fun i => Finset.card_eq_one.1 (hA i)
  choose o ho using h
  have hmem : ∀ i, o i ∈ A ∧ D.band (o i) = i := by
    intro i
    have : o i ∈ A.filter (fun p => D.band p = i) := by rw [ho i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 this
  refine ⟨o, hmem, ?_, ho⟩
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hq
    refine ⟨D.band q, ?_⟩
    have : q ∈ A.filter (fun p => D.band p = D.band q) := Finset.mem_filter.2 ⟨hq, rfl⟩
    rw [ho] at this
    exact (Finset.mem_singleton.1 this).symm
  · rintro ⟨i, rfl⟩
    exact (hmem i).1

/-- A transversal is injective. -/
theorem transversal_inj {o : Fin D.K → D.S} (ho : ∀ i, D.band (o i) = i) : Function.Injective o := by
  intro i j h
  rw [← ho i, ← ho j, h]

end Gen

section Paper

variable {X : Data}

/-- The prime of a site, typed on the sites of `setup X`. -/
noncomputable def vS (q : (setup X).S) : ℕ := val (X := X) q

/-- The band of a site of the paper's instance is its first component. -/
theorem band_eq (q : (setup X).S) : (setup X).band q = q.1 := rfl

/-- Two sites with the same band and the same prime are equal. -/
theorem site_ext {q1 q2 : (setup X).S} (h1 : (setup X).band q1 = (setup X).band q2)
    (h2 : vS q1 = vS q2) : q1 = q2 := by
  obtain ⟨i1, p1, hp1⟩ := q1
  obtain ⟨i2, p2, hp2⟩ := q2
  change i1 = i2 at h1
  change p1 = p2 at h2
  subst h1
  subst h2
  rfl

/-- The prime of a site of band `i` lies in `P_i`. -/
theorem vS_mem {q : (setup X).S} {i : Fin (setup X).K} (h : (setup X).band q = i) :
    vS q ∈ P X i := by
  obtain ⟨i1, p1, hp1⟩ := q
  change i1 = i at h
  subst h
  exact hp1

/-- `BandHyp` gives `p > e^{w_i}` for the prime of every site of band `i`. -/
theorem vS_gt (hB : BandHyp X) (q : (setup X).S) : Real.exp (X.w ((setup X).band q)) < vS q :=
  (hB.1 q.1 q.2.1 (Finset.mem_filter.1 q.2.2).1).2

/-- Every site is a prime. -/
theorem vS_prime (q : (setup X).S) : (vS q).Prime := (Finset.mem_filter.1 q.2.2).2

/-- Disjoint bands make the prime of a site determine the site. -/
theorem vS_injective (hB : BandHyp X) : Function.Injective (vS (X := X)) := by
  intro q1 q2 h
  apply site_ext _ h
  obtain ⟨i1, p1, hp1⟩ := q1
  obtain ⟨i2, p2, hp2⟩ := q2
  change p1 = p2 at h
  subst h
  change i1 = i2
  by_contra hne
  exact Finset.disjoint_left.1 (hB.2 i1 i2 hne) (Finset.mem_filter.1 hp1).1
    (Finset.mem_filter.1 hp2).1

/-- `n_p = p + 1` at every site. -/
theorem n_eq (q : (setup X).S) : n (setup X) q = vS q + 1 := by
  have : NeZero q.2.1 := ⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
  unfold n
  rw [show Fintype.card ((setup X).L q) = Fintype.card (Option (ZMod q.2.1)) from
    Fintype.card_congr (Equiv.refl _), Fintype.card_option, ZMod.card]
  rfl

/-- `ν(q) = (V_i (p+1))⁻¹` for a site `q` of band `i` with prime `p`. -/
theorem nu_eq (q : (setup X).S) :
    nu (setup X) q = ((setup X).V ((setup X).band q) * ((vS q : ℝ) + 1))⁻¹ := by
  unfold nu
  rw [n_eq]
  push_cast
  rfl

end Paper

end R271
end Dirty

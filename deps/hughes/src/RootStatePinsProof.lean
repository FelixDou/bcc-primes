import RootPins
namespace RootStatePinsProof
open Reg Count Dirty Engine EngineRoot

noncomputable def point : PositionSet 0 where
  points := {e1}
  primitive := by intro z hz; simp only [Finset.mem_singleton] at hz; subst z; norm_num [Primitive,e1]
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst z; subst z'
    norm_num [tau,e1]

noncomputable def fixture : Data where
  K := 1
  J := 0
  band := fun _ => {2}
  w := fun _ => 0
  ρ := 0
  Zz := point
  W := ⟨fun _ => (0,1), by
    intro z
    have hz : z.val=e1 := by simpa [point] using z.property
    simp [hz,det,e1]⟩

noncomputable def site : Site fixture := ⟨⟨0,by decide⟩,2,by change 2 ∈ ({2}:Finset ℕ).filter Nat.Prime; norm_num⟩

noncomputable def state : AState fixture (1/8) 1 :=
  ⟨(⟨(2,1),by norm_num [boxPts,Primitive]⟩,{site}),by
    constructor
    · change ∀ i : Fin fixture.K, (({site}:Finset (Site fixture)).filter (fun q => q.1=i)).card = 1
      intro i
      have hi : i=site.1 := by
        haveI : Subsingleton (Fin fixture.K) := by change Subsingleton (Fin 1); infer_instance
        exact Subsingleton.elim _ _
      have hf : (({site}:Finset (Site fixture)).filter (fun q => q.1=i)) = {site} := by
        apply Finset.filter_eq_self.mpr
        intro q hq
        have hq' : q=site := Finset.mem_singleton.mp hq
        subst q
        exact hi.symm
      exact (congrArg Finset.card hf).trans (Finset.card_singleton site)
    · intro q hq
      simp only [Finset.mem_singleton] at hq
      subst q
      change (2:ℤ) ∣ 2
      decide⟩

theorem instance_pin : ∃ (X : Data) (x : AState X (1/8) 1),
    X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2}) ∧ (∀ i, X.w i = 0) ∧ X.ρ = 0 ∧
    X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0,1)) ∧
    posA x = (2,1) ∧ (grpA x).card = 1 ∧ (∀ q ∈ grpA x, val q = 2) := by
  refine ⟨fixture,state,rfl,rfl,fun _=>rfl,fun _=>rfl,rfl,rfl,fun _=>rfl,rfl,?_,?_⟩
  · simp [grpA,state]
  · intro q hq
    have hq' : q=site := by simpa [grpA,state] using hq
    subst q
    rfl

theorem no_states (X : Data) (A B : ℝ) (h : ∃ i : Fin X.K, (P X i).card < X.J+1) :
    IsEmpty (AState X A B) := by
  classical
  refine ⟨fun x => ?_⟩
  obtain ⟨i,hi⟩ := h
  let S := (grpA x).filter (fun q => q.1=i)
  have hS : S.card = X.J+1 := x.property.1 i
  have hs : S.image (fun q=>val q) ⊆ P X i := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hqi := (Finset.mem_filter.mp hq).2
    have hqp := q.2.property
    simpa only [val,hqi] using hqp
  have hinj : Set.InjOn (fun q : Site X => val q) (S : Set (Site X)) := by
    intro q hq q' hq' he
    have hqi := (Finset.mem_filter.mp hq).2
    have hqi' := (Finset.mem_filter.mp hq').2
    rcases q with ⟨j,p⟩
    rcases q' with ⟨j',p'⟩
    dsimp at hqi hqi' he
    subst j; subst j'
    have hp : p=p' := Subtype.ext he
    subst p'
    rfl
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj,hS] at hc
  omega

theorem edgezero (X : Data) (h : ∃ i : Fin X.K, Vb X i=0) : edgeC X=0 := by
  classical
  obtain ⟨i,hi⟩ := h
  unfold edgeC
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
end RootStatePinsProof

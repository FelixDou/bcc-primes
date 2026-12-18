import SupportedPaths484
import RootGood484

namespace ModelPath484
open Classical Reg Count Dirty Engine EngineRoot Matrix RootDecomp479
set_option backward.isDefEq.respectTransparency false

variable (X : Data) (ν : ℤ) (r : ℝ) (Z : PositionSet ((ν : ℝ)*r))
  (W : CompanionChoice Z)

abbrev RX := rootData484 X ν r Z W

noncomputable def forgetState (s : State (setup (RX X ν r Z W))) : Vec × Finset (Site X) :=
  ((pos s).1, grp s)

lemma forgetState_injective : Function.Injective (forgetState X ν r Z W) := by
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst h
  · change (s.1.2 : Finset (Site X)) = t.1.2
    exact congrArg (fun a : Vec × Finset (Site X) => a.2) h

noncomputable def forgetPath (R : ℕ) (p : Fin (2*R+1) → State (setup (RX X ν r Z W))) : PathV X R :=
  fun j => forgetState X ν r Z W (p j)

lemma forgetPath_injective (R : ℕ) : Function.Injective (forgetPath X ν r Z W R) := by
  intro p q h
  funext j
  exact forgetState_injective X ν r Z W (congrFun h j)

lemma node_mem (T : ℝ) (p : Vec × Finset (Site X)) :
    p ∈ nodeSet X ν T ↔ p.1 ∈ boxT T ∧ Cnu ν p.1 ∧ IsG (setup X) p.2 := by
  simp only [nodeSet, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and, and_assoc]

lemma closed_mem (T : ℝ) (R : ℕ) (p : PathV X R) :
    p ∈ closedPaths X ν T R ↔
      (∀ j, p j ∈ nodeSet X ν T) ∧ (p 0).1 = e1 ∧
        p (Fin.last (2*R)) = p 0 ∧
        ∀ j : Fin (2*R), JoinedG X (p j.castSucc).2 (p j.succ).2 := by
  simp only [closedPaths, Finset.mem_filter, Fintype.mem_piFinset]

lemma Zset_mem484 (A B T s t0 : ℝ) (z : Vec) :
    z ∈ Zset ν A B T s t0 r ↔ z ∈ boxT T ∧ Cnu ν z ∧ InW A B (gEr ν A B s t0 r z) := by
  simp only [Zset, boxT, Finset.mem_filter, InW, and_assoc]

lemma root_state_good_iff (k : Kern) (A B T s t0 : ℝ)
    (hZ : Z.points = Zset ν A B T s t0 r)
    (st : State (setup (RX X ν r Z W))) :
    Good (RX X ν r Z W) k st ↔
      InW A B (gEr ν A B s t0 r (pos st).1) ∧
      Test1r X k (grp st) (rhoR ν r (pos st).1) ∧
      Test2r X (grp st) (rhoR ν r (pos st).1) := by
  have hm : (pos st).1 ∈ Zset ν A B T s t0 r := hZ ▸ (pos st).2
  have hw := ((Zset_mem484 ν r A B T s t0 (pos st).1).mp hm).2.2
  rw [good_wc484]
  exact (and_iff_right hw).symm

lemma site_n484 (q : Site X) : n (setup (RX X ν r Z W)) q = val q + 1 := by
  haveI : NeZero q.2.1 := ⟨(Finset.mem_filter.mp q.2.2).2.ne_zero⟩
  change Fintype.card (Option (ZMod q.2.1)) = val q + 1
  simp [val, ZMod.card]


def startState484 (G : Finset (Site X)) (hG : IsG (setup X) G) :
    State (setup (RX X ν r Z W)) := ⟨(⟨e1, Z.root_mem⟩, G), hG⟩

noncomputable def rootSupport484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (G : Finset (Site X)) : Finset (PathV X R) :=
  (closedPaths X ν T R).filter (fun p => (p 0).2 = G ∧ Coherent X R p ∧
    Vcond X k ν A B R p (s,t0,r))

lemma supported_to_root484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) (hG : IsG (setup X) G)
    (p : Fin (2*R+1) → State (setup (RX X ν r Z W)))
    (hp : p ∈ supportedPaths (setup (RX X ν r Z W)) (Good (RX X ν r Z W) k) R
      (startState484 X ν r Z W G hG)) :
    forgetPath X ν r Z W R p ∈ rootSupport484 X ν r k A B T s t0 R G := by
  rcases Finset.mem_filter.mp hp with ⟨hp,hcoh,hjoin,hgood⟩
  rcases Finset.mem_filter.mp hp with ⟨_,h0,hlast⟩
  have hm (j : Fin (2*R+1)) :
      (pos (p j)).1 ∈ boxT T ∧ Cnu ν (pos (p j)).1 ∧
        InW A B (gEr ν A B s t0 r (pos (p j)).1) := by
    apply (Zset_mem484 ν r A B T s t0 _).mp
    exact hZ ▸ (pos (p j)).2
  refine Finset.mem_filter.mpr ⟨?_,?_,?_,?_⟩
  · apply (closed_mem X ν T R _).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      apply (node_mem X ν T _).mpr
      exact ⟨(hm j).1,(hm j).2.1,(p j).2⟩
    · change (pos (p 0)).1 = e1
      exact congrArg (fun st : State (setup (RX X ν r Z W)) => (pos st).1) h0
    · change forgetState X ν r Z W (p (Fin.last (2*R))) = forgetState X ν r Z W (p 0)
      rw [hlast,h0]
    · exact hjoin
  · change (grp (p 0) : Finset (Site X)) = G
    exact congrArg (fun st : State (setup (RX X ν r Z W)) => (st.1.2 : Finset (Site X))) h0
  · exact hcoh
  · intro j
    exact (root_state_good_iff X ν r Z W k A B T s t0 hZ (p j)).mp (hgood j)


lemma root_to_supported484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) (hG : IsG (setup X) G)
    (p : PathV X R) (hp : p ∈ rootSupport484 X ν r k A B T s t0 R G) :
    ∃ q ∈ supportedPaths (setup (RX X ν r Z W)) (Good (RX X ν r Z W) k) R
      (startState484 X ν r Z W G hG), forgetPath X ν r Z W R q = p := by
  rcases Finset.mem_filter.mp hp with ⟨hp,hG0,hcoh,hV⟩
  rcases (closed_mem X ν T R p).mp hp with ⟨hnodes,h0,hlast,hjoin⟩
  have hnode (j : Fin (2*R+1)) := (node_mem X ν T (p j)).mp (hnodes j)
  have hz (j : Fin (2*R+1)) : (p j).1 ∈ Z.points := by
    rw [hZ]
    exact (Zset_mem484 ν r A B T s t0 _).mpr
      ⟨(hnode j).1,(hnode j).2.1,(hV j).1⟩
  let q : Fin (2*R+1) → State (setup (RX X ν r Z W)) :=
    fun j => ⟨(⟨(p j).1,hz j⟩,(p j).2),(hnode j).2.2⟩
  have hq : forgetPath X ν r Z W R q = p := rfl
  refine ⟨q,?_,hq⟩
  refine Finset.mem_filter.mpr ⟨?_,?_,?_,?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · apply forgetState_injective X ν r Z W
      exact Prod.ext h0 hG0
    · apply forgetState_injective X ν r Z W
      exact hlast.trans (Prod.ext h0 hG0)
  · exact hcoh
  · exact hjoin
  · intro j
    exact (root_state_good_iff X ν r Z W k A B T s t0 hZ (q j)).mpr (hV j)

lemma weight_forget484 (k : Kern) (R : ℕ)
    (p : Fin (2*R+1) → State (setup (RX X ν r Z W))) :
    altWt (rawMatrix (setup (RX X ν r Z W)) (kPsi (RX X ν r Z W) k)) (2*R) p =
      pathW X k R (forgetPath X ν r Z W R p) := by
  rfl

lemma mass_forget484 (R : ℕ)
    (p : Fin (2*R+1) → State (setup (RX X ν r Z W))) :
    (∏ q ∈ used (setup (RX X ν r Z W)) (fun j => grp (p j)),
      (n (setup (RX X ν r Z W)) q : ℂ)⁻¹) =
    ∏ q ∈ sitesOf X R (forgetPath X ν r Z W R p), ((val q : ℂ)+1)⁻¹ := by
  apply Finset.prod_congr rfl
  intro q hq
  rw [site_n484 X ν r Z W (q : Site X)]
  push_cast
  rfl


lemma sum_support_root484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    (∑ p ∈ supportedPaths (setup (RX X ν r Z W)) (Good (RX X ν r Z W) k) R
        (startState484 X ν r Z W G hG),
      altWt (rawMatrix (setup (RX X ν r Z W)) (kPsi (RX X ν r Z W) k)) (2*R) p *
        ∏ q ∈ used (setup (RX X ν r Z W)) (fun j => grp (p j)),
          (n (setup (RX X ν r Z W)) q : ℂ)⁻¹) =
    ∑ p ∈ rootSupport484 X ν r k A B T s t0 R G,
      pathW X k R p * ∏ q ∈ sitesOf X R p, ((val q : ℂ)+1)⁻¹ := by
  apply Finset.sum_bij (fun p hp => forgetPath X ν r Z W R p)
  · intro p hp
    exact supported_to_root484 X ν r Z W k A B T s t0 R hZ G hG p hp
  · intro p hp q hq hpq
    exact forgetPath_injective X ν r Z W R hpq
  · intro p hp
    obtain ⟨q,hq,he⟩ := root_to_supported484 X ν r Z W k A B T s t0 R hZ G hG p hp
    exact ⟨q,hq,he⟩
  · intro p hp
    rw [weight_forget484 X ν r Z W k R p, mass_forget484 X ν r Z W R p]

lemma rootSupport_sum484 (k : Kern) (A B T s t0 : ℝ) (R : ℕ) (G : Finset (Site X)) :
    (∑ p ∈ rootSupport484 X ν r k A B T s t0 R G,
      pathW X k R p * ∏ q ∈ sitesOf X R p, ((val q : ℂ)+1)⁻¹) =
    ∑ p ∈ (closedPaths X ν T R).filter (fun p => (p 0).2 = G ∧ Coherent X R p),
      pathW X k R p * (if Vcond X k ν A B R p (s,t0,r) then (1 : ℂ) else 0) *
        ∏ q ∈ sitesOf X R p, ((val q : ℂ)+1)⁻¹ := by
  simp only [rootSupport484, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hG : (p 0).2 = G <;> by_cases hC : Coherent X R p <;>
    by_cases hV : Vcond X k ν A B R p (s,t0,r) <;> simp [hG,hC,hV]

end ModelPath484

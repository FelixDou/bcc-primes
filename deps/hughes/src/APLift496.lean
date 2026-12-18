import APPairs496

namespace APLift496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479
open APBase496 APGood496 APWalk496 APPairs496

set_option backward.isDefEq.respectTransparency false

lemma path_lift (X : Data) (ν : ℤ) (hν : ν ≠ 0) (A B : ℝ) (hA : 0 < A)
    (R : ℕ) (a : Fin (2*R+1) → AState X A B)
    (hadj : ∀ j : Fin (2*R), ν ∣ Count.det (posA (a j.castSucc)) (posA (a j.succ))) :
    ∃ z : Fin (2*R+1) → Vec, (∀ j, Cnu ν (z j)) ∧ z 0 = e1 ∧
      ∀ j, image ν (posA (a 0)) (z j) = posA (a j) := by
  let Q := posA (a 0)
  have hp (j : Fin (2*R+1)) : Primitive (posA (a j)) := box_primitive (a j).1.1.2
  have hu : 0 < Q.1 := box_pos hA (a 0).1.1.2
  have hdiv : ∀ n (hn : n < 2*R+1), ν ∣ Count.det Q (posA (a ⟨n,hn⟩)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have he : Count.det Q (posA (a ⟨0,hn⟩)) = 0 := by dsimp [Q, Count.det]; ring
      rw [he]
      exact dvd_zero ν
    | succ n ih =>
      intro hn
      let e : Fin (2*R) := ⟨n,by omega⟩
      exact det_trans ν Q (posA (a e.castSucc)) (posA (a e.succ))
        (hp e.castSucc) (ih (by omega)) (hadj e)
  have hex (j : Fin (2*R+1)) : ∃ z : Vec, Cnu ν z ∧ image ν Q z = posA (a j) := by
    exact APGeometry496.image_onto ν Q.1 (cOf Q) Q.2 (dRoot Q)
      (canonical Q (hp 0) hu).2.2 (posA (a j)) (hp j) (hdiv j j.2)
  choose z hz he using hex
  refine ⟨z,hz,?_,he⟩
  apply image_inj ν Q hν (hp 0) hu
  rw [he 0,image_e1]

lemma lifted_tests (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B) (R : ℕ) (a : Fin (2*R+1) → AState X A B)
    (hgood : ∀ j, GoodA X k ν (posA (a j)) (grpA (a j)))
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (z : Fin (2*R+1) → Vec) (hz : ∀ j, Cnu ν (z j))
    (he : ∀ j, image ν (posA (a 0)) (z j) = posA (a j)) :
    Vcond X k ν A B R (fun j => (z j,grpA (a j)))
      (((posA (a 0)).1 : ℝ)/A, ((posA (a 0)).2 : ℝ)/B,
        (cOf (posA (a 0)) : ℝ)/(posA (a 0)).1) ∧
      LineCond X ν R (fun j => (z j,grpA (a j))) (posA (a 0)) := by
  have hQ := box_primitive (a 0).1.1.2
  have hu := box_pos hA (a 0).1.1.2
  constructor
  · intro j
    constructor
    · dsimp only
      rw [real_image ν A B (ne_of_gt hA) (ne_of_gt hB) (posA (a 0)) hQ hu (z j),he j]
      exact ((box_mem A B _).mp (a j).1.1.2).2
    · apply (good_image X k (grpA (a j)) ν (posA (a 0)) (z j) hQ hu (hz j)
        (by rw [he j]; exact box_pos hA (a j).1.1.2)).mp
      rw [he j]
      exact hgood j
  · intro j q hq
    apply (image_line X ν hband (posA (a 0)) (z j) hQ hu (hz j).1 q).mp
    rw [he j]
    exact (a j).2.2 q hq

lemma lift_entry (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (hν : ν ≠ 0)
    (hk : k.cmp = cmpM1 L A0 k.Y) (A B : ℝ) (hA : 0 < A)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (R : ℕ) (a : Fin (2*R+1) → AState X A B)
    (hgood : ∀ j, GoodA X k ν (posA (a j)) (grpA (a j)))
    (z : Fin (2*R+1) → Vec)
    (he : ∀ j, image ν (posA (a 0)) (z j) = posA (a j))
    (i j : Fin (2*R+1)) (hj : JoinedG X (grpA (a i)) (grpA (a j))) :
    AAnu X k L A0 ν A B (a i) (a j) =
      stepW X k (z i) (z j) (grpA (a i)) (grpA (a j)) := by
  rw [AAnu_entry X k L A0 ν A B _ _ ⟨hgood i,hgood j⟩ hj,← he i,← he j]
  exact kernel_image X k L A0 ν hν hk hband (posA (a 0))
    (box_primitive (a 0).1.1.2) (box_pos hA (a 0).1.1.2) _ _ _ _

lemma step_env (X : Data) (k : Kern) (z z' : Vec) (G H : Finset (Site X))
    (h : stepW X k z z' G H ≠ 0) :
    env k z z' (DprodG X G H) (aprodG X G H) (bprodG X G H) ≠ 0 := by
  intro he
  apply h
  simp [stepW, Psi, he]

end APLift496

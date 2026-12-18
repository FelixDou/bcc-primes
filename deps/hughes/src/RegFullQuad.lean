import RegFibres

set_option backward.isDefEq.respectTransparency false

namespace Reg
open Matrix
open scoped BigOperators

abbrev QSite (D : Setup) (s : State D) (p : D.S) :=
  {l : Option (D.L p) // p ∈ grp s → l = none}
abbrev FullQuadAt (D : Setup) (s : State D) := (p : D.S) → QSite D s p

abbrev fullQuad (D : Setup) (s : State D) (f : FullQuadAt D s) : Quad D :=
  ⟨(s, fun p => (f p).1), fun p hp => (f p).2 hp⟩

def fullQuadEquiv (D : Setup) : (Σ s : State D, FullQuadAt D s) ≃ Quad D where
  toFun x := fullQuad D x.1 x.2
  invFun q := ⟨q.1.1, fun p => ⟨q.1.2 p, fun hp => q.2 p hp⟩⟩
  left_inv := by rintro ⟨s,f⟩; rfl
  right_inv := by intro q; rfl

theorem sum_fullQuad (D : Setup) (F : Quad D → ℂ) :
    ∑ q, F q = ∑ s : State D, ∑ f : FullQuadAt D s, F (fullQuad D s f) := by
  rw [← (fullQuadEquiv D).sum_comp F, Fintype.sum_sigma]
  rfl

theorem sum_QSite (D : Setup) (s : State D) (p : D.S) (F : Option (D.L p) → ℂ) :
    (∑ f : QSite D s p, F f.1) = if p ∈ grp s then F none else ∑ l, F l := by
  classical
  by_cases hp : p ∈ grp s
  · rw [if_pos hp]
    let f0 : QSite D s p := ⟨none, fun _ => rfl⟩
    rw [Finset.sum_eq_single f0]
    · intro f _ hf
      exact (hf (Subtype.ext (f.2 hp))).elim
    · simp
  · rw [if_neg hp]
    let e : QSite D s p ≃ Option (D.L p) :=
      { toFun := Subtype.val
        invFun := fun l => ⟨l, fun h => (hp h).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.sum_comp F

noncomputable def localLift (D : Setup) (s : State D) (ω : Omega D)
    (p : D.S) (f : Option (D.L p)) : ℂ :=
  if p ∈ grp s then 1 else frame D p (ω p) f

theorem full_iota (D : Setup) (x : RegBasis D) (s : State D) (f : FullQuadAt D s) :
    iota D x (fullQuad D s f) =
      if x.1.1 = s then ∏ p, localLift D s x.1.2 p (f p).1 else 0 := by
  classical
  by_cases hs : x.1.1 = s
  · subst s
    simp only [iota, fullQuad, ite_true, localLift]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul]
    have he : Finset.univ.filter (fun p : D.S => p ∉ grp x.1.1) = regs x.1.1 := by
      ext p; simp [regs]
    rw [he]
    rfl
  · simp [iota, hs]

noncomputable def localMSI (D : Setup) (s t : State D) (St I : Finset (Fin D.K))
    (p : D.S) (f g : Option (D.L p)) : ℂ :=
  if p ∈ grp s then
    if p ∈ grp t then 1 else
      if D.band p ∈ I then (if g = some (D.line (pos s) p) then 1 else 0)
      else (if g = none then ov D p else 0)
  else if p ∈ grp t then
    if D.band p ∈ St then (if f = some (D.line (pos t) p) then 1 else 0)
      else (if f = none then ov D p else 0)
  else if f = g then 1 else 0

theorem prod_three {α : Type} [Fintype α] [DecidableEq α]
    (G H : Finset α) (a b c : α → ℂ) :
    (∏ p, if p ∈ G then (if p ∈ H then 1 else b p) else (if p ∈ H then c p else a p)) =
      (∏ p ∈ (G ∪ H)ᶜ, a p) * (∏ p ∈ G \ H, b p) * (∏ p ∈ H \ G, c p) := by
  classical
  rw [Finset.prod_ite (s := Finset.univ) (p := fun p => p ∈ G)]
  rw [Finset.prod_ite (s := Finset.univ.filter (fun p => p ∈ G)) (p := fun p => p ∈ H)]
  rw [Finset.prod_ite (s := Finset.univ.filter (fun p => p ∉ G)) (p := fun p => p ∈ H)]
  simp only [Finset.prod_const_one, one_mul]
  have h1 : (Finset.univ.filter (fun p => p ∈ G)).filter (fun p => p ∉ H) = G \ H := by
    ext p; simp
  have h2 : (Finset.univ.filter (fun p => p ∉ G)).filter (fun p => p ∈ H) = H \ G := by
    ext p; simp [and_comm]
  have h3 : (Finset.univ.filter (fun p => p ∉ G)).filter (fun p => p ∉ H) = (G ∪ H)ᶜ := by
    ext p; simp
  rw [h1,h2,h3]
  ring

theorem full_msi (D : Setup) (AAA : Matrix (State D) (State D) ℂ)
    (s t : State D) (St I : Finset (Fin D.K))
    (f : FullQuadAt D s) (g : FullQuadAt D t) :
    MSI D AAA St I (fullQuad D s f) (fullQuad D t g) =
      AAA s t * ∏ p, localMSI D s t St I p (f p).1 (g p).1 := by
  classical
  unfold MSI localMSI
  dsimp only [fullQuad]
  rw [prod_three]
  ring

noncomputable def localASI (D : Setup) (s t : State D) (St I : Finset (Fin D.K))
    (ω ω' : Omega D) (p : D.S) : ℂ :=
  if p ∈ grp s then
    if p ∈ grp t then 1 else
      if D.band p ∈ I then Qvac D p (D.line (pos s) p) (ω' p) else ov D p * ov D p
  else if p ∈ grp t then
    if D.band p ∈ St then Qvac D p (ω p) (D.line (pos t) p) else ov D p * ov D p
  else kd (ω p) (ω' p)

theorem local_lift_sum (D : Setup) (s t : State D) (St I : Finset (Fin D.K))
    (ω ω' : Omega D) (p : D.S) :
    (∑ f : QSite D s p, ∑ g : QSite D t p,
      localLift D s ω p f.1 * localMSI D s t St I p f.1 g.1 * localLift D t ω' p g.1) =
      localASI D s t St I ω ω' p := by
  classical
  let F : Option (D.L p) → Option (D.L p) → ℂ := fun f g =>
    localLift D s ω p f * localMSI D s t St I p f g * localLift D t ω' p g
  change (∑ f : QSite D s p, ∑ g : QSite D t p, F f.1 g.1) = _
  have hg (f : Option (D.L p)) := sum_QSite D t p (F f)
  simp_rw [hg]
  rw [sum_QSite D s p (fun f => if p ∈ grp t then F f none else ∑ g, F f g)]
  dsimp only [F]
  by_cases hs : p ∈ grp s <;> by_cases ht : p ∈ grp t
  · simp [localLift, localMSI, localASI, hs, ht]
  · by_cases hi : D.band p ∈ I <;>
      simp [localLift, localMSI, localASI, hs, ht, hi, Fintype.sum_option, Qvac_symm]
  · by_cases hst : D.band p ∈ St <;>
      simp [localLift, localMSI, localASI, hs, ht, hst, Fintype.sum_option]
  · simp only [localLift, localMSI, localASI, hs, ht, ite_false]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_ite_eq]
    simpa only [star_frame] using frame_complete D p (ω p) (ω' p)

end Reg

import Kernel268
import Choices268
import DirtyT2
namespace Dirty.P268
open Reg Count
noncomputable section
open Classical

def qstate {D : Setup} {B : ℕ} (q : QuadB D B) : State D := q.1.1.1

theorem entry_support (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (q t : Quad D)
    (h : MSI D (AAAof D good κ) St I q t ≠ 0) :
    Joined D q.1.1 t.1.1 ∧ good q.1.1 ∧ good t.1.1 ∧ κ q.1.1 t.1.1 ≠ 0 := by
  have ha : AAAof D good κ q.1.1 t.1.1 ≠ 0 := by
    intro hh
    simp [MSI, hh] at h
  classical
  unfold AAAof at ha
  split_ifs at ha with hh
  · exact ⟨hh.1, hh.2.1, hh.2.2, fun hz => ha (by rw [hz, mul_zero])⟩
  · exact (ha rfl).elim

abbrev Active (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B) :=
  {q : QuadB D B // MSI D (AAAof D good κ) St I q.1 t.1 ≠ 0}

noncomputable def dataKey (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B)
    (q : Active D good κ St I B t) : GroupChoice D (qstate t) × BandChoice D := by
  have h := (entry_support D good κ St I q.1.1 t.1 q.2).1
  exact ⟨omitChoice D (qstate q.1) (qstate t) h, arrive D (qstate q.1) (qstate t) h⟩

theorem key_diffs (D : Setup) (good : State D → Prop) (κ : State D → State D → ℂ)
    (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B)
    (a b : Active D good κ St I B t)
    (hk : dataKey D good κ St I B t a = dataKey D good κ St I B t b) :
    grp (qstate t) \ grp (qstate a.1) = grp (qstate t) \ grp (qstate b.1) ∧
    grp (qstate a.1) \ grp (qstate t) = grp (qstate b.1) \ grp (qstate t) := by
  have ha := (entry_support D good κ St I a.1.1 t.1 a.2).1
  have hb := (entry_support D good κ St I b.1.1 t.1 b.2).1
  constructor
  · rw [omitChoice_eq D (qstate a.1) (qstate t) ha, omitChoice_eq D (qstate b.1) (qstate t) hb]
    exact congrArg (fun x : GroupChoice D (qstate t) => Finset.univ.image (fun i => (x i).1))
      (congrArg Prod.fst hk)
  · rw [diff_eq D (qstate a.1) (qstate t) ha, diff_eq D (qstate b.1) (qstate t) hb]
    exact congrArg (fun x : BandChoice D => Finset.univ.image (fun i => (x i).1))
      (congrArg Prod.snd hk)

theorem key_pos_injective (hS : Dirty.DetS) (D : Setup) (good : State D → Prop)
    (κ : State D → State D → ℂ) (St I : Finset (Fin D.K)) (B : ℕ) (t : QuadB D B)
    (a b : Active D good κ St I B t)
    (hk : dataKey D good κ St I B t a = dataKey D good κ St I B t b)
    (hp : pos (qstate a.1) = pos (qstate b.1)) : a = b := by
  have hs := key_diffs D good κ St I B t a b hk
  apply Subtype.ext
  apply Subtype.ext
  exact hS D (AAAof D good κ) St I a.1.1 b.1.1 t.1 a.2 b.2 hp hs.1 hs.2

theorem fiber_card (h4 : Count.T1) (hS : Dirty.DetS) (X : Data)
    (good : State (setup X) → Prop) (κ : State (setup X) → State (setup X) → ℂ)
    (St I : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B)
    (hdet : ∀ s1 s2 : State (setup X), κ s1 (qstate t) ≠ 0 → κ s2 (qstate t) ≠ 0 →
      grp (qstate t) \ grp s1 = grp (qstate t) \ grp s2 →
      grp s1 \ grp (qstate t) = grp s2 \ grp (qstate t) →
      det (pos (qstate t)).1 (pos s1).1 = det (pos (qstate t)).1 (pos s2).1)
    (c : GroupChoice (setup X) (qstate t) × BandChoice (setup X)) :
    Fintype.card {a : Active (setup X) good κ St I B t // dataKey (setup X) good κ St I B t a = c} ≤ 16 := by
  classical
  let A := Active (setup X) good κ St I B t
  let F := {a : A // dataKey (setup X) good κ St I B t a = c}
  by_cases hn : Nonempty F
  · obtain ⟨a0⟩ := hn
    let j : ℤ := det (pos (qstate t)).1 (pos (qstate a0.1.1)).1
    let target := detFiber X.Zz (pos (qstate t)).1 j
    have hj (a : F) : (pos (qstate a.1.1)).1 ∈ target := by
      apply Finset.mem_filter.2
      refine ⟨(pos (qstate a.1.1)).2, ?_⟩
      have hk : dataKey (setup X) good κ St I B t a.1 = dataKey (setup X) good κ St I B t a0.1 :=
        a.2.trans a0.2.symm
      have hd := key_diffs (setup X) good κ St I B t a.1 a0.1 hk
      exact hdet _ _ (entry_support _ good κ St I _ _ a.1.2).2.2.2
        (entry_support _ good κ St I _ _ a0.1.2).2.2.2 hd.1 hd.2
    let f : F → {z : Vec // z ∈ target} := fun a => ⟨(pos (qstate a.1.1)).1, hj a⟩
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply key_pos_injective hS (setup X) good κ St I B t a.1 b.1
      · exact a.2.trans b.2.symm
      · have hpv : (pos (qstate a.1.1)).1 = (pos (qstate b.1.1)).1 :=
          congrArg (fun z : {z : Vec // z ∈ target} => z.1) hab
        apply Subtype.ext
        exact hpv
    have hcard := Fintype.card_le_of_injective f hinj
    have hc : Fintype.card {z : Vec // z ∈ target} = target.card := Fintype.card_coe _
    rw [hc] at hcard
    exact hcard.trans (h4.2 X.ρ X.Zz (pos (qstate t)).1 (pos (qstate t)).2 j)
  · haveI : IsEmpty F := not_nonempty_iff.1 hn
    change Fintype.card F ≤ 16
    simp
end
end Dirty.P268

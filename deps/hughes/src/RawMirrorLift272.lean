import RawMirrorCore272

/-! Swapping both masks and both states gives an exact transpose, including all lift indicators. -/

namespace Dirty.RawMirror272

open Reg Count

theorem msi_transpose (D : Setup) (A : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (q t : Quad D) :
    MSI D (fun s t => A t s) I St t q = MSI D A St I q t := by
  classical
  unfold MSI
  rw [Finset.union_comm (grp t.1.1) (grp q.1.1)]
  have h : (∏ p ∈ (grp q.1.1 ∪ grp t.1.1)ᶜ,
      if t.1.2 p = q.1.2 p then (1 : ℂ) else 0) =
      ∏ p ∈ (grp q.1.1 ∪ grp t.1.1)ᶜ,
      if q.1.2 p = t.1.2 p then (1 : ℂ) else 0 := by
    apply Finset.prod_congr rfl
    intro p _
    simp only [eq_comm]
  rw [h]
  ring

theorem aaa_transpose (D : Setup) (good : State D → Prop)
    (κ : State D → State D → ℂ) (s t : State D) :
    AAAof D good (fun s t => κ t s) t s = AAAof D good κ s t := by
  classical
  have hJ : Joined D t s ↔ Joined D s t := by
    simp only [Reg.Joined, Finset.inter_comm]
  have h : (Joined D t s ∧ good t ∧ good s) ↔ (Joined D s t ∧ good s ∧ good t) := by
    rw [hJ]
    tauto
  simp only [AAAof, h]

theorem rawAAA_transpose (X : Data) (k : Kern) (good : State (setup X) → Prop) :
    AAAof (setup X) good (kRaw X (reflect k)) =
      fun s t => AAAof (setup X) good (kRaw X k) t s := by
  have hκ : kRaw X (reflect k) = fun s t => kRaw X k t s := by
    funext s t
    exact kRaw_reflect X k t s
  rw [hκ]
  funext s t
  exact aaa_transpose (setup X) good (kRaw X k) t s

theorem rawMB_transpose (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (q t : QuadB (setup X) B) :
    MB (setup X) (AAAof (setup X) good (kRaw X (reflect k))) I St B t q =
      MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B q t := by
  rw [rawAAA_transpose]
  exact msi_transpose (setup X) (AAAof (setup X) good (kRaw X k)) St I q.1 t.1

theorem row_eq_col (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (q : QuadB (setup X) B) :
    rowW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) q =
      colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X (reflect k))) I St B) q := by
  unfold rowW colW
  apply Finset.sum_congr rfl
  intro t _
  rw [rawMB_transpose]

end Dirty.RawMirror272

import DirtyT4

namespace Dirty.CompMirror274
open Reg Count
noncomputable section
open Classical

/-- Both asymmetric factors are reversed. No parity assumption is needed. -/
def reverse (k : Kern) : Kern :=
  { k with ψ1 := fun x => k.ψ1 (-x), cmp := fun j => k.cmp (-j) }

theorem det_reverse (z z' : Vec) : det z' z = -det z z' := by
  dsimp [det]
  ring

theorem env_reverse (k : Kern) (z z' : Vec) (D a b : ℕ) :
    env (reverse k) z z' D a b = env k z' z D b a := by
  dsimp [env, reverse]
  rw [det_reverse z z']
  by_cases hd : (D : ℤ) ∣ det z z'
  · simp only [hd, dvd_neg.mpr hd, ite_true, Int.neg_ediv_of_dvd hd,
      Int.cast_neg, neg_div]
    ring
  · simp only [dvd_neg, hd, ite_false]

theorem psi_reverse (k : Kern) (z z' : Vec) (D a b : ℕ) :
    PsiComp (reverse k) z z' D a b = PsiComp k z' z D b a := by
  by_cases hd : (D : ℤ) ∣ det z z'
  · rw [PsiComp, PsiComp, env_reverse, det_reverse z z', Int.neg_ediv_of_dvd hd]
    dsimp [reverse]
    congr 2
    ring
  · have hd' : ¬ (D : ℤ) ∣ det z' z := by simpa only [det_reverse z z', dvd_neg] using hd
    simp [PsiComp, env, hd, hd']

theorem kernel_reverse (X : Data) (k : Kern) (s t : State (setup X)) :
    kComp X (reverse k) s t = kComp X k t s := by
  dsimp [kComp, Dprod, aprod, bprod]
  rw [psi_reverse, Finset.inter_comm (grp s) (grp t)]

theorem transpose_entry (D : Setup) (A : Matrix (State D) (State D) ℂ)
    (St I : Finset (Fin D.K)) (q r : Quad D) :
    MSI D (fun s t => A t s) I St r q = MSI D A St I q r := by
  unfold MSI
  have he : (∏ p ∈ (grp r.1.1 ∪ grp q.1.1)ᶜ,
      if r.1.2 p = q.1.2 p then (1 : ℂ) else 0) =
      ∏ p ∈ (grp q.1.1 ∪ grp r.1.1)ᶜ,
      if q.1.2 p = r.1.2 p then (1 : ℂ) else 0 := by
    simp only [Finset.union_comm, eq_comm]
  rw [he]
  ring

theorem reverse_A (X : Data) (k : Kern) (good : State (setup X) → Prop) :
    AAAof (setup X) good (kComp X (reverse k)) =
      fun s t => AAAof (setup X) good (kComp X k) t s := by
  funext s t
  have hj : Joined (setup X) s t ↔ Joined (setup X) t s := by
    simp only [Reg.Joined, Finset.inter_comm]
  have hc : (Joined (setup X) s t ∧ good s ∧ good t) ↔
      (Joined (setup X) t s ∧ good t ∧ good s) := by tauto
  simp only [AAAof, kernel_reverse, hc]

theorem reverse_MB (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (s t : QuadB (setup X) B) :
    MB (setup X) (AAAof (setup X) good (kComp X (reverse k))) I St B t s =
      MB (setup X) (AAAof (setup X) good (kComp X k)) St I B s t := by
  rw [reverse_A]
  exact transpose_entry (setup X) (AAAof (setup X) good (kComp X k)) St I s.1 t.1

theorem compBk0 (hF : Dirty.CompF0) : Dirty.CompBk0 := by
  intro X k L A0 Cc Ct good hY hCt hnorm hsupp I B s
  have hn : ∀ (z z' : Vec) (D a b : ℕ),
      ‖PsiComp (reverse k) z z' D a b‖ ≤ Cc * L ^ (3 * A0) / (reverse k).Y := by
    intro z z' D a b
    rw [psi_reverse]
    exact hnorm z' z D b a
  have ht : ∀ (z z' : Vec) (D a b : ℕ),
      PsiComp (reverse k) z z' D a b ≠ 0 →
        |((det z z' / D : ℤ) : ℝ)| ≤ Ct * (reverse k).Y := by
    intro z z' D a b hh
    have hd : (D : ℤ) ∣ det z z' := by
      by_contra hd
      exact hh (by simp [PsiComp, env, hd])
    rw [psi_reverse] at hh
    have h := hsupp z' z D b a hh
    simpa only [det_reverse z z', Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg, reverse] using h
  have hb := hF X (reverse k) L A0 Cc Ct good hY hCt hn ht I B s
  have he : colW (setup X)
      (MB (setup X) (AAAof (setup X) good (kComp X (reverse k))) I ∅ B) s =
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) ∅ I B) s := by
    unfold colW rowW
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun v : ℂ => ‖v‖ * (gw (setup X) t.1 / gw (setup X) s.1))
      (reverse_MB X k good ∅ I B s t)
  rw [he] at hb
  exact hb

end
end Dirty.CompMirror274

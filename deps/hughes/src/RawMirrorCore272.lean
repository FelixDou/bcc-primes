import DirtyDefs

/-! Exact raw-kernel reversal. No evenness assumption is imposed on ψ₁. -/

namespace Dirty.RawMirror272

open Reg Count

def reflect (k : Kern) : Kern := { k with ψ1 := fun x => k.ψ1 (-x) }

theorem det_swap (z z' : Vec) : det z' z = -det z z' := by
  unfold det
  ring

theorem neg_quotient {a d : ℤ} (h : d ∣ a) : -a / d = -(a / d) := by
  obtain ⟨c, rfl⟩ := h
  by_cases hd : d = 0
  · simp [hd]
  · rw [neg_mul_eq_mul_neg, Int.mul_ediv_cancel_left _ hd,
      Int.mul_ediv_cancel_left _ hd]

theorem env_reflect (k : Kern) (z z' : Vec) (D a b : ℕ) :
    env (reflect k) z' z D b a = env k z z' D a b := by
  classical
  unfold env
  rw [det_swap]
  by_cases hd : (D : ℤ) ∣ det z z'
  · rw [ite_eq_left hd, ite_eq_left (dvd_neg.mpr hd), neg_quotient hd]
    simp only [reflect, Int.cast_neg, neg_div, neg_neg]
    ac_rfl
  · rw [ite_eq_right hd, ite_eq_right (fun hn => hd (dvd_neg.mp hn))]

theorem psiRaw_reflect (k : Kern) (z z' : Vec) (D a b : ℕ) :
    PsiRaw (reflect k) z' z D b a = PsiRaw k z z' D a b := by
  classical
  unfold PsiRaw
  rw [env_reflect]
  by_cases hd : (D : ℤ) ∣ det z z'
  · rw [det_swap, neg_quotient hd]
    have hc : -(det z z' / (D : ℤ)) = (a : ℤ) - b ↔
        det z z' / (D : ℤ) = (b : ℤ) - a := by omega
    simp only [hc]
  · simp [env, hd]

theorem kRaw_reflect (X : Data) (k : Kern) (s t : State (setup X)) :
    kRaw X (reflect k) t s = kRaw X k s t := by
  unfold kRaw Dprod aprod bprod
  rw [Finset.inter_comm (grp t) (grp s)]
  exact psiRaw_reflect k (pos s).1 (pos t).1 _ _ _

theorem reflect_eta_bound (k : Kern) (m : ℝ) (h : ∀ x, |k.η x| ≤ m) :
    ∀ x, |(reflect k).η x| ≤ m := h

theorem reflect_psi_bound (k : Kern) (m : ℝ) (h : ∀ x, |k.ψ1 x| ≤ m) :
    ∀ x, |(reflect k).ψ1 x| ≤ m := fun x => h (-x)

end Dirty.RawMirror272

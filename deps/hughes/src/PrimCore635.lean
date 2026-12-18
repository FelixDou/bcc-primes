import HeadPlan602

/-!
# PrimCore (the paper line 947), proof of the frozen `EngineHeadPlan.PrimCore`

Fresh namespace `PrimCore635`; the frozen file `HeadPlan602` is imported by name and nothing it
defines is restated.

Route. `Dfull - Dprim = E * ∑ (Dterm - [P] Dterm) = E * ∑ [¬P] Dterm` with `E = η(a/Y) η(b/Y)`.
If `E = 0` both sides vanish. Otherwise `|ν(a-b)| < Z`. At a non-primitive position write
`Dterm = c * ([t = ν(a-b)] - Hnu t)`, `t = bmk - ars`, `c = α_m conj α_r β_k conj β_s`.
* `t = 0`: the raw indicator is `[0 = ν(a-b)] = 0` (`ν ≠ 0`, `a ≠ b`), so `Dterm = -(c * Hnu 0)`.
* `t ≠ 0`, `c ≠ 0`: then `β_k ≠ 0`, `β_s ≠ 0`; a prime `p` divides `gcd(m,s)` or `gcd(r,k)`, so it
 divides `s` or `k`, hence `p > Z` by sifting, and it divides `t`, so `|t| ≥ p > Z`. Then the raw
 indicator vanishes (`|ν(a-b)| < Z`) and `ψ1(-(t/Y)/ν) = 0` since `|t|/(Y|ν|) > Z/(Y|ν|) > T0`.
-/

namespace PrimCore635

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- At a non-primitive position where `β_k ≠ 0` and `β_s ≠ 0`, some prime `p > Z` divides
`t = bmk - ars`. -/
theorem exists_big_prime_dvd (β : ℤ → ℂ) (Z : ℝ)
    (hβ : ∀ s : ℤ, β s ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ s)
    (a b : ℕ) (m kk r s : ℤ) (hkk : β kk ≠ 0) (hs : β s ≠ 0)
    (hnp : ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1)) :
    ∃ p : ℕ, Z < (p : ℝ) ∧ (p : ℤ) ∣ (b : ℤ) * m * kk - (a : ℤ) * r * s := by
  rcases not_and_or.mp hnp with h | h
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpd' : (p : ℤ) ∣ ((Int.gcd m s : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hm : (p : ℤ) ∣ m := dvd_trans hpd' (Int.gcd_dvd_left m s)
    have hs' : (p : ℤ) ∣ s := dvd_trans hpd' (Int.gcd_dvd_right m s)
    refine ⟨p, ?_, ?_⟩
    · by_contra hle
      exact hβ s hs p hp (not_lt.mp hle) hs'
    · exact dvd_sub ((hm.mul_left (b : ℤ)).mul_right kk) (hs'.mul_left ((a : ℤ) * r))
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpd' : (p : ℤ) ∣ ((Int.gcd r kk : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hr : (p : ℤ) ∣ r := dvd_trans hpd' (Int.gcd_dvd_left r kk)
    have hk : (p : ℤ) ∣ kk := dvd_trans hpd' (Int.gcd_dvd_right r kk)
    refine ⟨p, ?_, ?_⟩
    · by_contra hle
      exact hβ kk hkk p hp (not_lt.mp hle) hk
    · exact dvd_sub (hk.mul_left ((b : ℤ) * m)) ((hr.mul_left (a : ℤ)).mul_right s)

/-- The core computation for one position, for an abstract coefficient `c` and shift `t`. -/
theorem core_term (k : Kern) (L A0 : ℝ) (ν : ℤ) (T0 Z : ℝ) (a b : ℕ) (c : ℂ) (t : ℤ)
    (hν : ν ≠ 0) (hY : 0 < k.Y) (hab : a ≠ b)
    (hψ : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0)
    (hT : T0 * |(ν : ℝ)| * k.Y < Z)
    (hZ : |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| < Z)
    (hp : c ≠ 0 → t ≠ 0 → ∃ p : ℕ, Z < (p : ℝ) ∧ (p : ℤ) ∣ t) :
    c * ((if t = ν * ((a : ℤ) - b) then 1 else 0) - Hnu k L A0 ν t a b) =
      (if t = 0 then -(c * Hnu k L A0 ν 0 a b) else 0) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hab' : (a : ℤ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    have hraw : ¬ ((0 : ℤ) = ν * ((a : ℤ) - b)) := fun h => mul_ne_zero hν hab' h.symm
    rw [ite_eq_right hraw, ite_eq_left rfl]
    ring
  · rw [ite_eq_right ht0]
    by_cases hc : c = 0
    · rw [hc, zero_mul]
    · obtain ⟨p, hZp, hpt⟩ := hp hc ht0
      have htabs : (p : ℝ) ≤ |(t : ℝ)| := by
        have h1 : (p : ℤ) ≤ |t| := Int.le_of_dvd (abs_pos.mpr ht0) ((dvd_abs _ _).mpr hpt)
        have h2 : ((p : ℤ) : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast h1
        rw [Int.cast_abs] at h2
        exact_mod_cast h2
      have hraw : ¬ (t = ν * ((a : ℤ) - b)) := by
        intro h
        have h3 : |(t : ℝ)| = |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| := by
          rw [h]
          push_cast
          rfl
        linarith
      have hνpos : 0 < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
      have hψ0 : k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) = 0 := by
        apply hψ
        rw [abs_neg, abs_div, abs_div, abs_of_pos hY, lt_div_iff₀ hνpos, lt_div_iff₀ hY]
        have h4 : T0 * |(ν : ℝ)| * k.Y = T0 * k.Y * |(ν : ℝ)| := by ring
        linarith
      have hHnu : Hnu k L A0 ν t a b = 0 := by
        unfold Hnu
        rw [hψ0]
        simp
      rw [ite_eq_right hraw, hHnu]
      ring

/-- One position of the box: `Dterm - [P] Dterm = [¬P ∧ t = 0] (-(c * Hnu 0))`. -/
theorem term_eq (k : Kern) (L A0 : ℝ) (ν : ℤ) (α β : ℤ → ℂ) (T0 Z : ℝ) (a b : ℕ)
    (hν : ν ≠ 0) (hY : 0 < k.Y) (hab : a ≠ b)
    (hψ : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0)
    (hβ : ∀ s : ℤ, β s ≠ 0 → ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ s)
    (hT : T0 * |(ν : ℝ)| * k.Y < Z)
    (hZ : |(ν : ℝ) * ((a : ℝ) - (b : ℝ))| < Z)
    (m kk r s : ℤ) :
    Dterm k L A0 ν α β a b m kk r s -
        (if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then Dterm k L A0 ν α β a b m kk r s else 0) =
      (if ¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧ (b : ℤ) * m * kk - (a : ℤ) * r * s = 0 then
        -(α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) * Hnu k L A0 ν 0 a b)
      else 0) := by
  by_cases hP : Int.gcd m s = 1 ∧ Int.gcd r kk = 1
  · rw [ite_eq_left hP, sub_self, ite_eq_right (fun h => h.1 hP)]
  · rw [ite_eq_right hP, sub_zero]
    have hcond : (¬ (Int.gcd m s = 1 ∧ Int.gcd r kk = 1) ∧
        (b : ℤ) * m * kk - (a : ℤ) * r * s = 0) ↔ (b : ℤ) * m * kk - (a : ℤ) * r * s = 0 :=
      ⟨fun h => h.2, fun h => ⟨hP, h⟩⟩
    rw [if_congr hcond rfl rfl]
    unfold Dterm
    apply core_term k L A0 ν T0 Z a b _ _ hν hY hab hψ hT hZ
    intro hc _
    have hkk : β kk ≠ 0 := by
      intro h0
      apply hc
      rw [h0]
      ring
    have hs : β s ≠ 0 := by
      intro h0
      apply hc
      rw [h0]
      simp
    exact exists_big_prime_dvd β Z hβ a b m kk r s hkk hs hP

/-- The frozen `EngineHeadPlan.PrimCore`. -/
theorem main : EngineHeadPlan.PrimCore := by
  intro k L A0 ν α β M N T0 Z a b hν hY hab hψ hβ hT hZ
  unfold Dfull Dprim
  by_cases hE : k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) = 0
  · rw [hE]
    simp
  · have hZ' := hZ hE
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun kk _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    exact term_eq k L A0 ν α β T0 Z a b hν hY hab hψ hβ hT hZ' m kk r s

end PrimCore635

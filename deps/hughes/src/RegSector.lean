import RegTens

/-!
# Sector facts used by Submult: `Π_B Π_b = Π_b` for `b ≤ B`, `Π_0 bu = bu`, `Π_Bᴴ = Π_B`.
-/

namespace Reg

open Matrix Finset

variable {D : Setup}

theorem IsLiftV.congr {v : RegBasis D → ℂ} {L L'} (hv : IsLiftV v L) (h : ∀ s, L s = L' s) :
    IsLiftV v L' where
  eq x := by rw [hv.eq, h]
  pin s ω hp := by rw [← h]; exact hv.pin _ _ hp

theorem PiBlk_mul (s : State D) {b B : ℕ} (h : b ≤ B) : PiBlk s B * PiBlk s b = PiBlk s b := by
  unfold PiBlk
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun E hE => Finset.sum_congr rfl (fun F hF =>
    tens_piS_mul s E F (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)))]
  simp only [Finset.sum_ite_eq]
  rw [← Finset.sum_filter]
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro h'
    exact h'.2
  · intro h'
    exact ⟨⟨h'.1, h'.2.trans h⟩, h'⟩

theorem PiB_mono {b B : ℕ} (h : b ≤ B) : PiB D B * PiB D b = PiB D b := by
  refine ((isLift_PiB b).PiB_mul B).ext ((isLift_PiB b).congr (fun s t => ?_))
  show (if s = t then PiBlk s b else 0) = PiBlk s B * (if s = t then PiBlk s b else 0)
  split_ifs with hst
  · exact (PiBlk_mul s h).symm
  · simp

/-- The coefficient of `bu` at a state. -/
noncomputable def buC (s : State D) : ℂ :=
  if pos s = D.root then (C D : ℂ) * (∏ p ∈ grp s, ov D p) * (∏ p ∈ (grp s)ᶜ, ov D p) else 0

theorem isLiftV_bu : IsLiftV (bu D) (fun s => buC s • tensV (pinV s)) where
  eq x := by
    have h1 : tensV (pinV x.1.1) x.1.2 = 1 := Finset.prod_eq_one (fun p _ => by
      by_cases hp : p ∈ grp x.1.1
      · simp [pinV, hp, x.2 p hp]
      · simp [pinV, hp])
    simp only [Pi.smul_apply, smul_eq_mul, h1, mul_one]
    rfl
  pin s ω h := by
    obtain ⟨p, hp, hne⟩ := pinned_mem h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show tensV (pinV s) ω = 0 from Finset.prod_eq_zero (Finset.mem_univ p)
      (by simp [pinV, hp, kd, hne]), mul_zero]

theorem ee_mulVec {α : Type} [Fintype α] [DecidableEq α] (a b : α) (f : α → ℂ) :
    ee a b *ᵥ f = fun u => kd u a * f b := by
  ext u
  simp only [ee, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single b]
  · simp [kd]
  · intro w _ hw
    simp [kd, hw]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem secs_zero (s : State D) : secs s 0 = {∅} := by
  ext E
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Nat.le_zero,
    Finset.card_eq_zero]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨Finset.empty_subset _, rfl⟩

theorem piS_mulVec_pinV (s : State D) (p : D.S) : piS s ∅ p *ᵥ pinV s p = pinV s p := by
  by_cases hp : p ∈ grp s
  · simp only [piS, pinV, hp, if_true]
    rw [ee_mulVec]
    simp [kd]
  · simp only [piS, pinV, hp, if_false, Finset.notMem_empty]
    exact P_mulVec_one p

theorem PiB_bu : PiB D 0 *ᵥ bu D = bu D := by
  refine ((isLift_PiB 0).mulVec isLiftV_bu).ext (isLiftV_bu.congr (fun s => ?_))
  symm
  rw [Finset.sum_eq_single s]
  · simp only [if_true, PiBlk, secs_zero, Finset.sum_singleton]
    rw [Matrix.mulVec_smul, tens_mulVec]
    congr 1
    congr 1
    funext p
    exact piS_mulVec_pinV s p
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem star_ov (p : D.S) : star (ov D p) = ov D p := by
  simp [ov]

theorem star_Pvac (p : D.S) (a b : D.L p) : star (Pvac D p a b) = Pvac D p b a := by
  simp only [Pvac, star_mul', star_ov]

theorem star_Qvac (p : D.S) (a b : D.L p) : star (Qvac D p a b) = Qvac D p b a := by
  simp only [Qvac, Matrix.sub_apply, star_sub, star_Pvac, Matrix.one_apply]
  congr 1
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

theorem star_secEnt (s : State D) (E : Finset D.S) (ω ω' : Omega D) :
    star (secEnt D s E ω ω') = secEnt D s E ω' ω := by
  unfold secEnt
  simp only [star_mul', star_prod, star_Pvac, star_Qvac]

theorem PiB_herm (B : ℕ) : (PiB D B)ᴴ = PiB D B := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold PiB
  by_cases h : x.1.1 = y.1.1
  · rw [if_pos h.symm, if_pos h, star_sum, h]
    simp only [star_secEnt]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

end Reg

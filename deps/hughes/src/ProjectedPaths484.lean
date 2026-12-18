import RootAltPath479
import LineAverage484

namespace ModelPath484
open Classical
open Reg Count Dirty Engine Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def altWt (M : Matrix ι ι ℂ) (n : ℕ) (p : Fin (n+1) → ι) : ℂ :=
  ∏ j : Fin n, if (j : ℕ) % 2 = 0 then M (p j.castSucc) (p j.succ)
    else star (M (p j.succ) (p j.castSucc))

open Classical in
noncomputable def gate (M : Matrix ι ι ℂ) (b : ι → Prop) : Matrix ι ι ℂ :=
  fun x y => if b x ∧ b y then M x y else 0

lemma altWt_gate (M : Matrix ι ι ℂ) (b : ι → Prop) (n : ℕ) (hn : 1 ≤ n)
    (p : Fin (n+1) → ι) :
    altWt (gate M b) n p = if ∀ j, b (p j) then altWt M n p else 0 := by
  have hf (j : Fin n) :
      (if (j : ℕ) % 2 = 0 then gate M b (p j.castSucc) (p j.succ)
        else star (gate M b (p j.succ) (p j.castSucc))) =
      if b (p j.castSucc) ∧ b (p j.succ) then
        (if (j : ℕ) % 2 = 0 then M (p j.castSucc) (p j.succ)
          else star (M (p j.succ) (p j.castSucc))) else 0 := by
    by_cases he : (j : ℕ) % 2 = 0 <;>
      by_cases hl : b (p j.castSucc) <;> by_cases hr : b (p j.succ) <;>
        simp [gate, he, hl, hr]
  unfold altWt
  simp_rw [hf]
  by_cases hb : ∀ j, b (p j)
  · simp [hb]
  · rw [if_neg hb]
    push_neg at hb
    obtain ⟨j, hj⟩ := hb
    by_cases hjn : (j : ℕ) < n
    · let e : Fin n := ⟨j, hjn⟩
      have he : e.castSucc = j := Fin.ext rfl
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [he, hj]
    · let e : Fin n := ⟨n-1, by omega⟩
      have he : e.succ = j := by apply Fin.ext; dsimp [e]; omega
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [he, hj]

variable (D : Setup)

def pin (ω : Omega D) (s : State D) : Prop :=
  ∀ q ∈ grp s, ω q = D.line (pos s) q

lemma Aom_gate (M : Matrix (State D) (State D) ℂ) (ω : Omega D) :
    Aom D M ω = gate M (pin D ω) := by
  ext s t
  simp only [Aom, PiOm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [gate, pin]
  split_ifs <;> simp_all
  all_goals
    symm
    apply if_neg
    aesop

lemma uomG_apply (ω : Omega D) (G : Finset D.S) (s : State D) :
    uomG D ω G s =
      if pos s = D.root ∧ grp s = G ∧ pin D ω s then (C D : ℂ) else 0 := by
  unfold uomG
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · simp only [pin]
    by_cases hs : pos s = D.root ∧ grp s = G <;>
      by_cases hp : ∀ q ∈ grp s, ω q = D.line (pos s) q <;>
        simp [← and_assoc, hs, hp, Matrix.mulVec_single_one, PiOm, Matrix.diagonal_apply,
          Pi.smul_apply, smul_eq_mul]

  · intro t ht hts
    by_cases ht' : pos t = D.root ∧ grp t = G <;>
      simp [ht', Matrix.mulVec_single_one, PiOm, Matrix.diagonal_apply,
        Pi.smul_apply, smul_eq_mul, hts, Ne.symm hts]
  · simp

lemma uomG_root (ω : Omega D) (x : State D) (hx : pos x = D.root) :
    uomG D ω (grp x) = Pi.single x (if pin D ω x then (C D : ℂ) else 0) := by
  funext s
  rw [uomG_apply]
  have he : (pos s = D.root ∧ grp s = grp x) ↔ s = x := by
    constructor
    · rintro ⟨hpos, hgrp⟩
      apply Subtype.ext
      exact Prod.ext (hpos.trans hx.symm) hgrp
    · rintro rfl; exact ⟨hx, rfl⟩
  simp only [← and_assoc, he]
  by_cases h : s = x <;> simp [h, Pi.single_apply]

lemma quad_single (M : Matrix ι ι ℂ) (x : ι) (c : ℂ) :
    star (Pi.single x c) ⬝ᵥ (M *ᵥ Pi.single x c) = star c * M x x * c := by
  simp only [dotProduct, Matrix.mulVec_single]
  rw [Finset.sum_eq_single x]
  · simp [Pi.single_apply, mul_assoc]
  · intro y hy hyx
    simp [Pi.single_apply, hyx, Ne.symm hyx]
  · simp

end ModelPath484

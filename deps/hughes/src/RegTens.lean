import RegDefs

/-!
# Site-factorised (tensor) calculus for the register matrices (helper for Raise and Submult).

A matrix on `RegBasis D` is described blockwise by matrices on `Omega D` (`IsLift`), which vanish
off the pinned rows/columns. The blocks of `PiB`, `bA` and `bu` are products over sites (`tens`,
`tensV`), and products of such matrices are computed site by site (`tens_mul`, `tens_mulVec`).
-/

namespace Reg

open Matrix Finset

variable {D : Setup}

/-- `ω` is pinned to the lines of `z_s` on `G_s`. -/
def Pinned (s : State D) (ω : Omega D) : Prop := ∀ p ∈ grp s, ω p = D.line (pos s) p

instance (s : State D) (ω : Omega D) : Decidable (Pinned s ω) := by unfold Pinned; infer_instance

/-- The product (tensor) matrix on `Ω` of site matrices. -/
def tens (m : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) : Matrix (Omega D) (Omega D) ℂ :=
  fun ω ω' => ∏ p, m p (ω p) (ω' p)

/-- The product vector on `Ω` of site vectors. -/
def tensV (f : ∀ p : D.S, D.L p → ℂ) : Omega D → ℂ := fun ω => ∏ p, f p (ω p)

theorem tens_mul (m m' : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) :
    tens m * tens m' = tens (fun p => m p * m' p) := by
  ext ω ω'
  simp only [tens, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tens_mulVec (m : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) (f : ∀ p : D.S, D.L p → ℂ) :
    tens m *ᵥ tensV f = tensV (fun p => m p *ᵥ f p) := by
  ext ω
  simp only [tens, tensV, Matrix.mulVec, dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tens_eq_zero (m : ∀ p : D.S, Matrix (D.L p) (D.L p) ℂ) (p : D.S) (hp : m p = 0) :
    tens m = 0 := by
  ext ω ω'
  simp only [tens, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hp]; rfl)

/-- Rank one site matrix `e_a e_b^T`. -/
def ee {α : Type} [DecidableEq α] (a b : α) : Matrix α α ℂ := fun u v => kd u a * kd v b

@[simp] theorem kd_self {α : Type} [DecidableEq α] (a : α) : kd a a = 1 := by simp [kd]

theorem kd_comm {α : Type} [DecidableEq α] (a b : α) : kd a b = kd b a := by
  unfold kd; by_cases h : a = b <;> simp [h, eq_comm]

theorem ee_mul_ee {α : Type} [Fintype α] [DecidableEq α] (a b c d : α) :
    ee a b * ee c d = kd b c • ee a d := by
  ext u v
  simp only [ee, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, kd]
  rw [Finset.sum_eq_single b]
  · by_cases h : b = c <;> simp [h]
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ b) h

/-! ### Single-site facts about `P` and `Q`. -/

theorem ov_mul_ov (p : D.S) : ov D p * ov D p = ((n D p : ℂ))⁻¹ := by
  unfold ov
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem n_ne_zero (p : D.S) : (n D p : ℂ) ≠ 0 := by
  unfold n
  exact_mod_cast (Fintype.card_pos (α := D.L p)).ne'

theorem sum_ov (p : D.S) : ∑ _l : D.L p, ov D p * ov D p = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ov_mul_ov]
  exact mul_inv_cancel₀ (n_ne_zero p)

theorem P_mul_P (p : D.S) : Pvac D p * Pvac D p = Pvac D p := by
  ext a b
  simp only [Pvac, Matrix.mul_apply]
  rw [← Finset.mul_sum, sum_ov, mul_one]

theorem Q_mul_P (p : D.S) : Qvac D p * Pvac D p = 0 := by
  rw [Qvac, Matrix.sub_mul, Matrix.one_mul, P_mul_P, sub_self]

theorem P_mul_Q (p : D.S) : Pvac D p * Qvac D p = 0 := by
  rw [Qvac, Matrix.mul_sub, Matrix.mul_one, P_mul_P, sub_self]

theorem Q_mul_Q (p : D.S) : Qvac D p * Qvac D p = Qvac D p := by
  rw [Qvac, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, P_mul_P, sub_self,
    sub_zero]

theorem Q_add_P (p : D.S) : Qvac D p + Pvac D p = 1 := by
  rw [Qvac, sub_add_cancel]

theorem P_mulVec_one (p : D.S) : Pvac D p *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  ext a
  simp only [Pvac, Matrix.mulVec, dotProduct, mul_one]
  exact sum_ov p

/-! ### Site factors of the blocks. -/

/-- Site factor of the sector projection at `s` for `E` (pin on `G_s`). -/
noncomputable def piS (s : State D) (E : Finset D.S) (p : D.S) : Matrix (D.L p) (D.L p) ℂ :=
  if p ∈ grp s then ee (D.line (pos s) p) (D.line (pos s) p)
  else if p ∈ E then Qvac D p else Pvac D p

/-- Site factor of the pin projection at `s`. -/
noncomputable def pinS (s : State D) (p : D.S) : Matrix (D.L p) (D.L p) ℂ :=
  if p ∈ grp s then ee (D.line (pos s) p) (D.line (pos s) p) else 1

/-- Site factor of the block `(s,t)` of `X` (pins included). -/
noncomputable def xS (s t : State D) (p : D.S) : Matrix (D.L p) (D.L p) ℂ :=
  if p ∈ grp s then
    (if p ∈ grp t then ee (D.line (pos s) p) (D.line (pos t) p)
      else ee (D.line (pos s) p) (D.line (pos s) p))
  else (if p ∈ grp t then ee (D.line (pos t) p) (D.line (pos t) p) else 1)

/-- Site vector of the pinned vacuum at `s`. -/
noncomputable def pinV (s : State D) (p : D.S) : D.L p → ℂ :=
  if p ∈ grp s then fun l => kd l (D.line (pos s) p) else fun _ => 1

/-! ### Lifts. -/

/-- Blockwise description of a matrix on `RegBasis` by matrices on `Ω`, vanishing off pins. -/
structure IsLift (M : Matrix (RegBasis D) (RegBasis D) ℂ)
    (L : State D → State D → Matrix (Omega D) (Omega D) ℂ) : Prop where
  eq : ∀ x y : RegBasis D, M x y = L x.1.1 y.1.1 x.1.2 y.1.2
  row : ∀ s t ω ω', ¬ Pinned s ω → L s t ω ω' = 0
  col : ∀ s t ω ω', ¬ Pinned t ω' → L s t ω ω' = 0

/-- Same for vectors. -/
structure IsLiftV (v : RegBasis D → ℂ) (L : State D → Omega D → ℂ) : Prop where
  eq : ∀ x : RegBasis D, v x = L x.1.1 x.1.2
  pin : ∀ s ω, ¬ Pinned s ω → L s ω = 0

theorem sum_regBasis (F : State D × Omega D → ℂ) (hF : ∀ q : State D × Omega D,
    ¬ Pinned q.1 q.2 → F q = 0) :
    ∑ w : RegBasis D, F w.1 = ∑ r : State D, ∑ ω : Omega D, F (r, ω) := by
  rw [← Fintype.sum_prod_type]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun q : State D × Omega D => Pinned q.1 q.2))
    (by intro q; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl) F]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  split_ifs with h
  · rfl
  · exact (hF q h).symm

theorem IsLift.mul {M N : Matrix (RegBasis D) (RegBasis D) ℂ} {LM LN} (hM : IsLift M LM)
    (hN : IsLift N LN) : IsLift (M * N) (fun s t => ∑ r, LM s r * LN r t) where
  eq x y := by
    rw [Matrix.mul_apply]
    simp only [hM.eq, hN.eq, Matrix.sum_apply, Matrix.mul_apply]
    exact sum_regBasis (fun q => LM x.1.1 q.1 x.1.2 q.2 * LN q.1 y.1.1 q.2 y.1.2)
      (fun q hq => by simp only [hM.col _ _ _ _ hq, zero_mul])
  row s t ω ω' h := by simp [Matrix.sum_apply, Matrix.mul_apply, hM.row _ _ _ _ h]
  col s t ω ω' h := by simp [Matrix.sum_apply, Matrix.mul_apply, hN.col _ _ _ _ h]

theorem IsLift.mulVec {M : Matrix (RegBasis D) (RegBasis D) ℂ} {v : RegBasis D → ℂ} {LM Lv}
    (hM : IsLift M LM) (hv : IsLiftV v Lv) : IsLiftV (M *ᵥ v) (fun s => ∑ r, LM s r *ᵥ Lv r) where
  eq x := by
    simp only [Matrix.mulVec, dotProduct, hM.eq, hv.eq, Finset.sum_apply]
    exact sum_regBasis (fun q => LM x.1.1 q.1 x.1.2 q.2 * Lv q.1 q.2)
      (fun q hq => by simp only [hM.col _ _ _ _ hq, zero_mul])
  pin s ω h := by simp [Finset.sum_apply, Matrix.mulVec, dotProduct, hM.row _ _ _ _ h]

theorem IsLift.congr {M : Matrix (RegBasis D) (RegBasis D) ℂ} {L L'} (hM : IsLift M L)
    (h : ∀ s t, L s t = L' s t) : IsLift M L' where
  eq x y := by rw [hM.eq, h]
  row s t ω ω' hp := by rw [← h]; exact hM.row _ _ _ _ hp
  col s t ω ω' hp := by rw [← h]; exact hM.col _ _ _ _ hp

theorem IsLift.ext {M N : Matrix (RegBasis D) (RegBasis D) ℂ} {L} (hM : IsLift M L)
    (hN : IsLift N L) : M = N := by
  ext x y; rw [hM.eq, hN.eq]

theorem IsLiftV.ext {v w : RegBasis D → ℂ} {L} (hv : IsLiftV v L) (hw : IsLiftV w L) : v = w := by
  ext x; rw [hv.eq, hw.eq]

/-! ### The lift of `PiB`. -/

/-- The sectors at `s` with at most `B` excited registers. -/
abbrev secs (s : State D) (B : ℕ) : Finset (Finset D.S) :=
  (regs s).powerset.filter (fun E => E.card ≤ B)

/-- The block of `Π_B` at `s`. -/
noncomputable def PiBlk (s : State D) (B : ℕ) : Matrix (Omega D) (Omega D) ℂ :=
  ∑ E ∈ secs s B, tens (piS s E)

theorem pinned_mem {s : State D} {ω : Omega D} (h : ¬ Pinned s ω) :
    ∃ p ∈ grp s, ω p ≠ D.line (pos s) p := by
  unfold Pinned at h; push Not at h; exact h

theorem tens_piS_row (s : State D) (E : Finset D.S) (ω ω' : Omega D) (h : ¬ Pinned s ω) :
    tens (piS s E) ω ω' = 0 := by
  obtain ⟨p, hp, hne⟩ := pinned_mem h
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [piS, hp, ee, kd, hne])

theorem tens_piS_col (s : State D) (E : Finset D.S) (ω ω' : Omega D) (h : ¬ Pinned s ω') :
    tens (piS s E) ω ω' = 0 := by
  obtain ⟨p, hp, hne⟩ := pinned_mem h
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [piS, hp, ee, kd, hne])

theorem prod_ite_sub {S : Type} [DecidableEq S] (R E : Finset S) (hE : E ⊆ R) (f g : S → ℂ) :
    ∏ p ∈ R, (if p ∈ E then f p else g p) = (∏ p ∈ E, f p) * ∏ p ∈ R \ E, g p := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff]

theorem secEnt_eq_tens (s : State D) (E : Finset D.S) (hE : E ⊆ regs s) (ω ω' : Omega D)
    (hω : Pinned s ω) (hω' : Pinned s ω') : secEnt D s E ω ω' = tens (piS s E) ω ω' := by
  unfold tens
  rw [← Finset.prod_mul_prod_compl (grp s)]
  have h1 : ∏ p ∈ grp s, piS s E p (ω p) (ω' p) = 1 := by
    refine Finset.prod_eq_one (fun p hp => ?_)
    simp [piS, hp, ee, kd, hω p hp, hω' p hp]
  have h2 : ∏ p ∈ (grp s)ᶜ, piS s E p (ω p) (ω' p) =
      ∏ p ∈ (grp s)ᶜ, (if p ∈ E then Qvac D p (ω p) (ω' p) else Pvac D p (ω p) (ω' p)) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have : p ∉ grp s := Finset.mem_compl.mp hp
    simp only [piS, this, if_false]
    split_ifs <;> rfl
  rw [h1, h2, one_mul]
  exact (prod_ite_sub (regs s) E hE _ _).symm

theorem isLift_PiB (B : ℕ) :
    IsLift (PiB D B) (fun s t => if s = t then PiBlk s B else 0) where
  eq x y := by
    unfold PiB PiBlk
    by_cases h : x.1.1 = y.1.1
    · rw [if_pos h, if_pos h, Matrix.sum_apply]
      refine Finset.sum_congr rfl (fun E hE => ?_)
      have hE' : E ⊆ regs x.1.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      exact secEnt_eq_tens _ E hE' _ _ x.2 (by rw [h]; exact y.2)
    · rw [if_neg h, if_neg h]; rfl
  row s t ω ω' hp := by
    split_ifs
    · simp only [PiBlk, Matrix.sum_apply]
      exact Finset.sum_eq_zero (fun E _ => tens_piS_row s E ω ω' hp)
    · rfl
  col s t ω ω' hp := by
    split_ifs with h
    · subst h
      simp only [PiBlk, Matrix.sum_apply]
      exact Finset.sum_eq_zero (fun E _ => tens_piS_col s E ω ω' hp)
    · rfl

/-- Left multiplication by `Π_B` acts on lifts blockwise. -/
theorem IsLift.PiB_mul {N : Matrix (RegBasis D) (RegBasis D) ℂ} {LN} (B : ℕ) (hN : IsLift N LN) :
    IsLift (PiB D B * N) (fun s t => PiBlk s B * LN s t) := by
  refine (isLift_PiB B |>.mul hN).congr (fun s t => ?_)
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Right multiplication by `Π_B` acts on lifts blockwise. -/
theorem IsLift.mul_PiB {N : Matrix (RegBasis D) (RegBasis D) ℂ} {LN} (B : ℕ) (hN : IsLift N LN) :
    IsLift (N * PiB D B) (fun s t => LN s t * PiBlk t B) := by
  refine (hN.mul (isLift_PiB B)).congr (fun s t => ?_)
  rw [Finset.sum_eq_single t]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ t) h

/-! ### The lift of `bA`. -/

theorem xS_entry (s t : State D) (p : D.S) (ω ω' : Omega D) (hω : Pinned s ω) (hω' : Pinned t ω') :
    xS s t p (ω p) (ω' p) =
      (if p ∈ (grp s ∪ grp t)ᶜ then kd (ω p) (ω' p) else 1) *
      (if p ∈ grp s \ grp t then kd (D.line (pos s) p) (ω' p) else 1) *
      (if p ∈ grp t \ grp s then kd (ω p) (D.line (pos t) p) else 1) := by
  by_cases hs : p ∈ grp s <;> by_cases ht : p ∈ grp t
  · simp [xS, hs, ht, ee, kd, hω p hs, hω' p ht]
  · simp [xS, hs, ht, ee, hω p hs, kd_comm (ω' p), kd_self]
  · simp [xS, hs, ht, ee, kd, hω' p ht]
  · simp [xS, hs, ht, Matrix.one_apply, kd]

theorem Xent_eq_tens (x y : RegBasis D) : Xent D x y = tens (xS x.1.1 y.1.1) x.1.2 y.1.2 := by
  unfold tens Xent
  rw [Finset.prod_congr rfl (fun p _ => xS_entry x.1.1 y.1.1 p x.1.2 y.1.2 x.2 y.2),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.univ_inter]

theorem isLift_bA (AAA : Matrix (State D) (State D) ℂ) :
    IsLift (bA D AAA) (fun s t => AAA s t • tens (xS s t)) where
  eq x y := by
    simp only [bA, Matrix.smul_apply, smul_eq_mul, Xent_eq_tens]
  row s t ω ω' hp := by
    obtain ⟨p, hp, hne⟩ := pinned_mem hp
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show tens (xS s t) ω ω' = 0 from
      Finset.prod_eq_zero (Finset.mem_univ p) (by
        by_cases ht : p ∈ grp t <;> simp [xS, hp, ht, ee, kd, hne]), mul_zero]
  col s t ω ω' hp := by
    obtain ⟨p, hp, hne⟩ := pinned_mem hp
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [show tens (xS s t) ω ω' = 0 from
      Finset.prod_eq_zero (Finset.mem_univ p) (by
        by_cases hs : p ∈ grp s <;> simp [xS, hp, hs, ee, kd, hne]), mul_zero]

/-! ### Completeness and orthogonality of the sectors. -/

theorem sum_tens_piS (s : State D) :
    ∑ E ∈ (regs s).powerset, tens (piS s E) = tens (pinS s) := by
  ext ω ω'
  rw [Matrix.sum_apply]
  unfold tens
  have key : ∀ E ∈ (regs s).powerset, ∏ p, piS s E p (ω p) (ω' p) =
      (∏ p ∈ grp s, pinS s p (ω p) (ω' p)) *
        ((∏ p ∈ E, Qvac D p (ω p) (ω' p)) * ∏ p ∈ regs s \ E, Pvac D p (ω p) (ω' p)) := by
    intro E hE
    rw [← Finset.prod_mul_prod_compl (grp s)]
    congr 1
    · exact Finset.prod_congr rfl (fun p hp => by simp [piS, pinS, hp])
    · rw [← prod_ite_sub (regs s) E (Finset.mem_powerset.mp hE)]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have : p ∉ grp s := Finset.mem_compl.mp hp
      simp only [piS, this, if_false]
      split_ifs <;> rfl
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum,
    ← Finset.prod_add (fun p => Qvac D p (ω p) (ω' p)) (fun p => Pvac D p (ω p) (ω' p)),
    ← Finset.prod_mul_prod_compl (grp s)]
  congr 1
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have : p ∉ grp s := Finset.mem_compl.mp hp
  simp only [pinS, this, if_false]
  rw [← Matrix.add_apply, Q_add_P]

theorem tens_piS_mul (s : State D) (E F : Finset D.S) (hE : E ⊆ regs s) (hF : F ⊆ regs s) :
    tens (piS s E) * tens (piS s F) = if E = F then tens (piS s E) else 0 := by
  rw [tens_mul]
  split_ifs with h
  · subst h
    congr 1
    funext p
    by_cases hp : p ∈ grp s
    · simp only [piS, hp, if_true]
      rw [ee_mul_ee]
      simp [kd]
    · simp only [piS, hp, if_false]
      split_ifs
      · exact Q_mul_Q p
      · exact P_mul_P p
  · have hex : (∃ p ∈ E, p ∉ F) ∨ (∃ p ∈ F, p ∉ E) := by
      by_contra hc
      push Not at hc
      exact h (Finset.Subset.antisymm (fun a ha => hc.1 a ha) (fun a ha => hc.2 a ha))
    rcases hex with ⟨p, hpE, hpF⟩ | ⟨p, hpF, hpE⟩
    · apply tens_eq_zero _ p
      have : p ∉ grp s := Finset.mem_compl.mp (hE hpE)
      simp only [piS, this, hpE, hpF, if_false, if_true]
      exact Q_mul_P p
    · apply tens_eq_zero _ p
      have : p ∉ grp s := Finset.mem_compl.mp (hF hpF)
      simp only [piS, this, hpE, hpF, if_false, if_true]
      exact P_mul_Q p

theorem pinS_mul_xS (s t : State D) (p : D.S) : pinS s p * xS s t p = xS s t p := by
  by_cases hs : p ∈ grp s
  · by_cases ht : p ∈ grp t <;> simp [pinS, xS, hs, ht, ee_mul_ee, kd]
  · simp [pinS, xS, hs]

end Reg

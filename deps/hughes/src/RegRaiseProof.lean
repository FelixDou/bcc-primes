import RegChain
import RegTens

/-!
# Proof of `Reg.Raise` (n20, the paper line 713).

Blockwise (`IsLift`), the block `(s,t)` of `Π_{B+K} bA Π_B` is
`∑_{E ≤ B+K} ∑_{E' ≤ B} AAA(s,t) tens(piS s E · xS s t · piS t E')`. For joined `s,t`, a sector `E`
at `s` with `|E| > B + K` and a sector `E'` at `t` with `|E'| ≤ B` leave a site `p ∈ E` outside
`G_s ∪ G_t ∪ E'` (`exists_low`, since `|G_t \ G_s| = K`), where the site factor is `Q · 1 · P = 0`.
Adding these zero terms, completeness `∑_{E ⊆ regs s} Π_{s,E} = pin_s` and `pin_s X = X` give the
block of `bA Π_B`. The adjoint case is the same statement for `AAAᴴ`, since `bAᴴ = bA (AAAᴴ)`
(`Xent` is symmetric and real) and `JoinedSupport` passes to `AAAᴴ`.
-/

namespace Reg

open Matrix Finset

variable {D : Setup}

theorem card_sdiff_one (G G' : Finset D.S) (i : Fin D.K)
    (hG : (G.filter (fun p => D.band p = i)).card = D.J + 1)
    (hI : ((G ∩ G').filter (fun p => D.band p = i)).card = D.J) :
    ((G \ G').filter (fun p => D.band p = i)).card = 1 := by
  have e : (G \ G').filter (fun p => D.band p = i) =
      G.filter (fun p => D.band p = i) \ (G ∩ G').filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have e2 : (G ∩ G').filter (fun p => D.band p = i) ∩ G.filter (fun p => D.band p = i) =
      (G ∩ G').filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [e, Finset.card_sdiff, e2, hG, hI]
  omega

/-- For joined `s, t`, `|G_t \ G_s| = K`. -/
theorem card_arrive (s t : State D) (hj : Joined D s t) : (grp t \ grp s).card = D.K := by
  rw [Finset.card_eq_sum_card_fiberwise (f := D.band) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  rw [Finset.sum_congr rfl (fun i _ => card_sdiff_one (grp t) (grp s) i (t.2 i)
    (by rw [Finset.inter_comm]; exact hj i))]
  simp

theorem exists_low (s t : State D) (hj : Joined D s t) (B : ℕ) (E E' : Finset D.S)
    (hE : E ⊆ regs s) (hEc : ¬ E.card ≤ B + D.K) (hE'c : E'.card ≤ B) :
    ∃ p ∈ E, p ∉ grp t ∧ p ∉ E' := by
  have hK := card_arrive s t hj
  by_contra hc
  push Not at hc
  have hsub : E ⊆ E' ∪ (grp t \ grp s) := by
    intro p hp
    by_cases ht : p ∈ grp t
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht, Finset.mem_compl.mp (hE hp)⟩)
    · exact Finset.mem_union_left _ (hc p hp ht)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem block_low (s t : State D) (hj : Joined D s t) (B : ℕ) (E' : Finset D.S)
    (hE' : E' ∈ secs t B) :
    PiBlk s (B + D.K) * tens (xS s t) * tens (piS t E') = tens (xS s t) * tens (piS t E') := by
  have hE'c : E'.card ≤ B := (Finset.mem_filter.mp hE').2
  unfold PiBlk
  rw [Finset.sum_mul, Finset.sum_mul]
  have hz : ∑ E ∈ (regs s).powerset.filter (fun E => ¬ E.card ≤ B + D.K),
      tens (piS s E) * tens (xS s t) * tens (piS t E') = 0 := by
    refine Finset.sum_eq_zero (fun E hE => ?_)
    obtain ⟨hEs, hEc⟩ := Finset.mem_filter.mp hE
    have hEs' : E ⊆ regs s := Finset.mem_powerset.mp hEs
    obtain ⟨p, hpE, hpt, hpE'⟩ := exists_low s t hj B E E' hEs' hEc hE'c
    have hps : p ∉ grp s := Finset.mem_compl.mp (hEs' hpE)
    rw [tens_mul, tens_mul]
    apply tens_eq_zero _ p
    simp only [piS, xS, hps, hpt, hpE, hpE', if_false, if_true, Matrix.mul_one]
    exact Q_mul_P p
  rw [← add_zero (∑ E ∈ secs s (B + D.K), _), ← hz, Finset.sum_filter_add_sum_filter_not,
    ← Finset.sum_mul, ← Finset.sum_mul, sum_tens_piS, tens_mul (pinS s), funext (pinS_mul_xS s t)]

theorem raise_main (AAA : Matrix (State D) (State D) ℂ) (hJ : JoinedSupport D AAA) (B : ℕ) :
    PiB D (B + D.K) * bA D AAA * PiB D B = bA D AAA * PiB D B := by
  have h1 := ((isLift_bA AAA).PiB_mul (B + D.K)).mul_PiB B
  have h2 := (isLift_bA AAA).mul_PiB B
  refine h1.ext (h2.congr (fun s t => ?_))
  by_cases h0 : AAA s t = 0
  · simp [h0]
  have hj := hJ s t h0
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  congr 1
  unfold PiBlk
  rw [Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun E' hE' => ?_)
  exact (block_low s t hj B E' hE').symm

theorem star_kd {α : Type} [DecidableEq α] (a b : α) : star (kd a b) = kd a b := by
  unfold kd
  split_ifs <;> simp

theorem star_Xent (x y : RegBasis D) : star (Xent D x y) = Xent D x y := by
  unfold Xent
  simp only [star_mul', star_prod, star_kd]

theorem Xent_symm (x y : RegBasis D) : Xent D y x = Xent D x y := by
  unfold Xent
  have e1 : ∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (y.1.2 p) (x.1.2 p) =
      ∏ p ∈ (grp x.1.1 ∪ grp y.1.1)ᶜ, kd (x.1.2 p) (y.1.2 p) :=
    Finset.prod_congr rfl (fun p _ => kd_comm _ _)
  have e2 : ∏ p ∈ grp y.1.1 \ grp x.1.1, kd (D.line (pos y.1.1) p) (x.1.2 p) =
      ∏ p ∈ grp y.1.1 \ grp x.1.1, kd (x.1.2 p) (D.line (pos y.1.1) p) :=
    Finset.prod_congr rfl (fun p _ => kd_comm _ _)
  have e3 : ∏ p ∈ grp x.1.1 \ grp y.1.1, kd (y.1.2 p) (D.line (pos x.1.1) p) =
      ∏ p ∈ grp x.1.1 \ grp y.1.1, kd (D.line (pos x.1.1) p) (y.1.2 p) :=
    Finset.prod_congr rfl (fun p _ => kd_comm _ _)
  rw [Finset.union_comm (grp y.1.1), e1, e2, e3]
  ring

theorem bA_conjTranspose (AAA : Matrix (State D) (State D) ℂ) : (bA D AAA)ᴴ = bA D AAAᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold bA
  rw [star_mul', star_Xent, Xent_symm, Matrix.conjTranspose_apply]

theorem joinedSupport_conjTranspose (AAA : Matrix (State D) (State D) ℂ)
    (hJ : JoinedSupport D AAA) : JoinedSupport D AAAᴴ := by
  intro s t h i
  have h' : AAA t s ≠ 0 := by
    intro h0
    apply h
    simp [Matrix.conjTranspose_apply, h0]
  rw [Finset.inter_comm]
  exact hJ t s h' i

theorem raise_proof : Raise := by
  intro D AAA hJ B
  refine ⟨raise_main AAA hJ B, ?_⟩
  rw [bA_conjTranspose]
  exact raise_main _ (joinedSupport_conjTranspose AAA hJ) B

end Reg

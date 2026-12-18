import EngAsmDefs
import TypeIDefs

/-!
Consistency checks of the targets of TypeI.

1. `av_eq`: `TypeI.av` is `EngineEnd.aval` by `rfl` (so `Fb` sums over the tuples of `EngSum`).
2. `bands_of`: the band hypotheses of the frozen `EngineAsm.EngineBody` give `TypeI.Bands` with `f = L^{C_♭}`.
3. `vb_of`: `EngineAsm.VIn` gives the bound `Vb ≤ v1` asked by `ApBody` and `TypeIBody`.
-/

open Dirty EngineEnd

namespace TypeICheck

theorem av_eq {X : Data} (a : Tup X) : TypeI.av a = aval a := rfl

theorem chain (c : ℝ) (hc : 2 ≤ c) (X : Data) (hw : ∀ i : Fin X.K, 0 < X.w i)
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) :
    ∀ (n : ℕ) (i j : Fin X.K), (j : ℕ) = (i : ℕ) + 1 + n → c * X.w i ≤ X.w j := by
  intro n
  induction n with
  | zero =>
    intro i j h
    have := hsp i j (by omega)
    nlinarith [hw i]
  | succ n ih =>
    intro i j h
    have hj : (j : ℕ) - 1 < X.K := by omega
    have h1 := ih i ⟨(j : ℕ) - 1, hj⟩ (by simp only; omega)
    have h2 := hsp ⟨(j : ℕ) - 1, hj⟩ j (by simp only; omega)
    nlinarith [hw ⟨(j : ℕ) - 1, hj⟩]

theorem bands_of (c θ Cflat x : ℝ) (hc : 2 ≤ c) (hC : 0 < Cflat) (hL : 1 < Real.log x) (X : Data)
    (hband : ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)))
    (hsp : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hflat : ∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i)
    (hθ : ∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) :
    TypeI.Bands X x θ (Real.log x ^ Cflat) := by
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL
  have hw : ∀ i : Fin X.K, 0 < X.w i := fun i => lt_of_lt_of_le (mul_pos hC hLL) (hflat i)
  have hmem : ∀ (i : Fin X.K) (p : ℕ), p ∈ P X i →
      Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i p hp
    have hp' : p ∈ X.band i := (Finset.mem_filter.1 hp).1
    rw [hband i, Finset.mem_filter, Finset.mem_range] at hp'
    refine ⟨hp'.2.2, ?_⟩
    have h1 : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
    exact le_trans (Nat.cast_le.2 h1) (Nat.floor_le (Real.exp_pos _).le)
  have hlt : ∀ i j : Fin X.K, (i : ℕ) < (j : ℕ) → Disjoint (P X i) (P X j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := chain c hc X hw hsp ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
    have h2 := (hmem i p hpi).2
    have h3 := (hmem j p hpj).1
    have h4 : Real.exp (c * X.w i) ≤ Real.exp (X.w j) := Real.exp_le_exp.2 h1
    linarith
  refine ⟨Real.one_le_rpow hL.le hC.le, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  · intro i p hp
    obtain ⟨h1, h2⟩ := hmem i p hp
    constructor
    · have : Real.log x ^ Cflat = Real.exp (Cflat * Real.log (Real.log x)) := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      rw [this]
      exact lt_of_le_of_lt (Real.exp_le_exp.2 (hflat i)) h1
    · exact le_trans h2 (Real.exp_le_exp.2 (hθ i))

theorem vb_of (hV : EngineAsm.VIn) (c : ℝ) (hc : 2 ≤ c) :
    ∃ v1 W0 : ℝ, ∀ (X : Data),
      (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
      (∀ i : Fin X.K, W0 ≤ X.w i) → ∀ i : Fin X.K, Vb X i ≤ v1 := by
  obtain ⟨v0, v1, W0, _, h⟩ := hV c hc
  exact ⟨v1, W0, fun X hb hw i => (h X i (hb i) (hw i)).2⟩

end TypeICheck

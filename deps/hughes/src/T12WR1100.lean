import Cof2T12

/-!
# unit: Lean proof of `Cof2T12.T12Wrap` (n88)

Fresh module `T12WR1100`, fresh namespace `Cof2T12W1100`; imports the frozen `Cof2T12` by name and restates
none of its definitions. Follows steps 1-3 and 12 of the written proof n86:
`TypeIBody` at `k = 3` gives ONE `C2` before every stage parameter; with `f = L^{C_♭}` the four band
hypotheses give `TypeI.Bands` (disjointness from the spacing `w_{i+1} ≥ 8c w_i`), `VIn` gives `Vb ≤ v1`
once `C_♭ log L ≥ W0`, and `10 B1 ≤ C_♭` gives `1 ≤ R0 = L^{B1} ≤ f^{1/10}`; `cA = 2𝔞 + 1`.
Constants: `Ct = max C 0`, `x0 = max x1 (max e (exp (exp (W0 / C_♭))))`.
-/

namespace Cof2T12W1100

open Dirty EngineEnd Finset Cof2Plan Cof2T12

/-- The spacing `8 c w_i ≤ w_j` for every `i < j`. -/
theorem spacing (X : Data) (c : ℝ) (hc : 2 ≤ c)
    (hadj : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j)
    (hpos : ∀ i : Fin X.K, 0 ≤ X.w i) :
    ∀ d : ℕ, ∀ i j : Fin X.K, (j : ℕ) = (i : ℕ) + 1 + d → 8 * c * X.w i ≤ X.w j := by
  intro d
  induction d with
  | zero => intro i j h; exact hadj i j (by omega)
  | succ d ih =>
    intro i j h
    have hj1 : (j : ℕ) - 1 < X.K := by omega
    have h1 := ih i ⟨(j : ℕ) - 1, hj1⟩ (by simp only; omega)
    have h2 := hadj ⟨(j : ℕ) - 1, hj1⟩ j (by simp only; omega)
    have h3 : X.w ⟨(j : ℕ) - 1, hj1⟩ ≤ 8 * c * X.w ⟨(j : ℕ) - 1, hj1⟩ := by
      have := hpos ⟨(j : ℕ) - 1, hj1⟩
      nlinarith
    linarith

/-- The four band hypotheses give `TypeI.Bands` with `f = L^{C_♭}`, once `L ≥ 1`. -/
theorem bands_of (c θ Cflat x : ℝ) (X : Data) (hc : 2 ≤ c) (hCflat : 0 < Cflat)
    (hL : 1 ≤ Real.log x) (hB : BandHyp c θ Cflat x X) :
    TypeI.Bands X x θ (Real.log x ^ Cflat) := by
  obtain ⟨hband, hadj, hlow, hup⟩ := hB
  have hLL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  have hpos : ∀ i, 0 ≤ X.w i := fun i => le_trans (mul_nonneg hCflat.le hLL) (hlow i)
  have hsp := spacing X c hc hadj hpos
  have hmem : ∀ i p, p ∈ P X i → Real.exp (X.w i) < p ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i p hp
    unfold P at hp
    rw [Finset.mem_filter, hband i, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hr, _, hlt⟩, _⟩ := hp
    refine ⟨hlt, ?_⟩
    have h1 : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
    calc (p : ℝ) ≤ (⌊Real.exp (c * X.w i)⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ Real.exp (c * X.w i) := Nat.floor_le (Real.exp_pos _).le
  have hsep : ∀ i j : Fin X.K, (i : ℕ) < (j : ℕ) → Real.exp (c * X.w i) ≤ Real.exp (X.w j) := by
    intro i j h
    have h1 := hsp ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
    have h2 := hpos i
    have h3 : c * X.w i ≤ X.w j := by nlinarith
    exact Real.exp_le_exp.mpr h3
  refine ⟨Real.one_le_rpow hL hCflat.le, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := hmem i p hpi
    have hj := hmem j p hpj
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i : ℕ) < (j : ℕ) := h
      have := hsep i j h'
      linarith [hi.2, hj.1]
    · have h' : (j : ℕ) < (i : ℕ) := h
      have := hsep j i h'
      linarith [hj.2, hi.1]
  · intro i p hp
    have hi := hmem i p hp
    constructor
    · have hf : Real.log x ^ Cflat = Real.exp (Real.log (Real.log x) * Cflat) :=
        Real.rpow_def_of_pos (by linarith) _
      rw [hf]
      calc Real.exp (Real.log (Real.log x) * Cflat) ≤ Real.exp (X.w i) := by
            apply Real.exp_le_exp.mpr
            have := hlow i
            linarith
        _ < p := hi.1
    · calc (p : ℝ) ≤ Real.exp (c * X.w i) := hi.2
        _ ≤ Real.exp (Real.log x ^ θ) := Real.exp_le_exp.mpr (hup i)

/-- n88: `Cof2T12.T12Wrap`. -/
theorem t12Wrap : Cof2T12.T12Wrap := by
  intro hTI hV
  obtain ⟨C2, hC2⟩ := hTI 3 (by norm_num)
  refine ⟨C2, ?_⟩
  intro c κ θ fa K0 B1 hc hκ hθ hθκ hfa hK0 hB1 Cflat hCflat h10 ν hν
  have hθ1 : θ < 1 := by linarith
  obtain ⟨v0, v1, W0, hv0, hV'⟩ := hV c hc
  have hcA : (0 : ℝ) < 2 * (fa : ℝ) + 1 := by positivity
  obtain ⟨C, x1, hC⟩ := hC2 K0 θ (2 * (fa : ℝ) + 1) v1 ν hK0 hθ hθ1 hcA hν
  refine ⟨max C 0, max x1 (max (Real.exp 1) (Real.exp (Real.exp (W0 / Cflat)))), le_max_right _ _, ?_⟩
  intro x hx X hXK hB
  have hx1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxee : Real.exp (Real.exp (W0 / Cflat)) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLL : W0 / Cflat ≤ Real.log (Real.log x) := by
    have h1 : Real.exp (W0 / Cflat) ≤ Real.log x := by
      rw [← Real.log_exp (Real.exp (W0 / Cflat))]
      exact Real.log_le_log (Real.exp_pos _) hxee
    rw [← Real.log_exp (W0 / Cflat)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hW0 : W0 ≤ Cflat * Real.log (Real.log x) := by
    have := (div_le_iff₀ hCflat).mp hLL
    linarith
  have hBands := bands_of c θ Cflat x X hc hCflat hL hB
  have hVb : ∀ i : Fin X.K, Vb X i ≤ v1 := fun i =>
    (hV' X i (hB.1 i) (le_trans hW0 (hB.2.2.1 i))).2
  have hR1 : 1 ≤ Real.log x ^ B1 := Real.one_le_rpow hL hB1
  have hRf : Real.log x ^ B1 ≤ (Real.log x ^ Cflat) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_mul hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  intro ξ' γ' W' lo hi hadm
  obtain ⟨hξ', hγ', hlo, hhi, hW'c, hW'b⟩ := hadm
  have hW'b3 : ∀ y : ℕ, ‖W' y‖ ≤ (TypeI.tau 3 y : ℝ) * Real.log x ^ ((3 : ℕ) : ℝ) := by
    intro y
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
    exact hW'b y
  have hmain := hC x hx1 X hXK (Real.log x ^ Cflat) (Real.log x ^ B1) ξ' γ' W' lo hi hBands hVb hR1 hRf
    hξ' hγ' hlo hhi hW'c hW'b3
  have h1 : 0 ≤ x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg (mul_nonneg hxpos.le (Real.rpow_nonneg hLpos.le _))
      (Real.rpow_nonneg (Real.rpow_nonneg hLpos.le _) _)
  have h2 : C ≤ max C 0 := le_max_left _ _
  calc _ ≤ C * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := hmain
    _ = C * (x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) := by ring
    _ ≤ max C 0 * (x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 h1
    _ = max C 0 * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := by ring

end Cof2T12W1100

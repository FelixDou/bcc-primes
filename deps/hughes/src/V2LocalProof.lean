import MertensV2
open Filter
open scoped Topology
namespace MertensV2Proof

theorem power_gap (a b : ℝ) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, 2 * L ^ a < L ^ b := by
  have hg : ∀ᶠ L : ℝ in atTop, 2 < L ^ (b - a) :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_gt_atTop 2
  filter_upwards [hg, eventually_ge_atTop (1 : ℝ)] with L hgap hL
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp : 0 < L ^ a := Real.rpow_pos_of_pos hpos a
  have he : b = a + (b - a) := by ring
  rw [he, Real.rpow_add hpos]
  nlinarith

theorem arithmetic (K : ℕ) (a : Fin K → ℝ) (ha : StrictMono a)
    (hb : ∀ i, (1 / 10 : ℝ) ≤ a i ∧ a i < (1 / 5 : ℝ)) :
    ∃ L4 : ℝ, ∀ L : ℝ, L4 ≤ L →
      (∀ i, Real.log (Real.exp (L ^ (1 / 10 : ℝ))) ≤ L ^ (a i)) ∧
      (∀ i j, i < j → 2 * L ^ (a i) < L ^ (a j)) ∧
      (∀ i, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ)) := by
  have hsep : ∀ᶠ L : ℝ in atTop,
      ∀ i j : Fin K, i < j → 2 * L ^ (a i) < L ^ (a j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i < j
    · filter_upwards [power_gap (a i) (a j) (ha hij)] with L hL
      exact fun _ => hL
    · exact Filter.Eventually.of_forall (fun L h => (hij h).elim)
  have hupper : ∀ᶠ L : ℝ in atTop,
      ∀ i : Fin K, 2 * L ^ (a i) ≤ L ^ (1 / 5 : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [power_gap (a i) (1 / 5 : ℝ) (hb i).2] with L hL
    exact hL.le
  apply Filter.eventually_atTop.mp
  filter_upwards [hsep, hupper, eventually_ge_atTop (1 : ℝ)] with L hs hu hL
  refine ⟨?_, hs, hu⟩
  intro i
  rw [Real.log_exp]
  exact Real.rpow_le_rpow_of_exponent_le hL (hb i).1

theorem nonvac (K : ℕ) :
    ∃ a : Fin K → ℝ, StrictMono a ∧
      ∀ i, (1 / 10 : ℝ) < a i ∧ a i < (1 / 5 : ℝ) := by
  let a : Fin K → ℝ := fun i => 1 / 10 + ((i : ℕ) + 1 : ℝ) / (10 * (K + 1))
  have hden : (0 : ℝ) < 10 * (K + 1 : ℝ) := by positivity
  refine ⟨a, ?_, ?_⟩
  · intro i j hij
    dsimp [a]
    have hnum : ((i : ℕ) + 1 : ℝ) < ((j : ℕ) + 1 : ℝ) := by
      exact_mod_cast (show (i : ℕ) + 1 < (j : ℕ) + 1 by omega)
    have hfrac := (div_lt_div_iff_of_pos_right hden).mpr hnum
    linarith
  · intro i
    dsimp [a]
    constructor
    · have hpos : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) / (10 * (K + 1)) := by positivity
      linarith
    · have hi : ((i : ℕ) : ℝ) < K := by exact_mod_cast i.isLt
      have hfrac : (((i : ℕ) + 1 : ℝ) / (10 * (K + 1))) < 1 / 10 := by
        apply (div_lt_iff₀ hden).mpr
        nlinarith
      linarith


theorem conventions : (Real.log (0 : ℝ) = 0 ∧
    (∀ x : ℝ, x / 0 = 0) ∧
    (0 : ℝ) ^ (0 : ℝ) = 1 ∧
    (∀ x : ℝ, x ≠ 0 → (0 : ℝ) ^ x = 0) ∧
    (∀ x : ℝ, (1 : ℝ) ^ x = 1) ∧
    (∀ L x : ℝ, L < 0 →
      L ^ x = Real.exp (Real.log L * x) * Real.cos (x * Real.pi)) ∧
    (∀ L x : ℝ, 0 < L → L ^ x = Real.exp (Real.log L * x)) ∧
    (∀ x : ℝ, Real.log (Real.exp x) = x)) := by
  refine ⟨by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x hx
    exact Real.zero_rpow hx
  · intro x
    exact Real.one_rpow x
  · intro L x hL
    exact Real.rpow_def_of_neg hL x
  · intro L x hL
    exact Real.rpow_def_of_pos hL x
  · intro x
    exact Real.log_exp x

theorem arith_of_pins (hPins : Band.VsumPins) : MertensV2.V2arith := by
  refine ⟨hPins, conventions, ?_⟩
  intro K _hK a ha hb
  exact arithmetic K a ha (fun i => ⟨(hb i).1.le, (hb i).2⟩)

theorem nonvac_of_pins (hPins : Band.VsumPins) : MertensV2.V2NonVac := by
  refine ⟨hPins, conventions, ?_⟩
  intro K _hK
  exact nonvac K

end MertensV2Proof

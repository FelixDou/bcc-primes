import EngineBParts

/-!
Proof of the frozen helper `EngineBParts.Test1Bound` (node n61) from the frozen helpers
`EngineBParts.OneFrequency` (n55) and `EngineBParts.OmissionCount` (n57), taken as hypotheses
in that order. Union bound of the paper line 949: the bad set lies in the union, over the
omission values `Dd ∈ omissions X G` and the naturals `ℓ ∈ [1, ⌊Y^0.2⌋₊]`, of the sublevel sets
`{r ∈ [0,1) : dZ ((ℓ Dd) r) ≤ Y^(-0.7)}`; each has measure at most `2 Y^(-0.7)` by OneFrequency
(frequency `ℓ Dd ≥ 1` by positivity of omissions); there are at most `(J+1)^K ⌊Y^0.2⌋₊` of them
(OmissionCount under IsG), and `⌊Y^0.2⌋₊ Y^(-0.7) ≤ Y^0.2 Y^(-0.7) = Y^(-1/2)` since `Y ≥ 1 > 0`.
The window `d0 ≤ Dd < 2 d0` is dropped (it only shrinks the set), so `d0 ≤ 0` needs no case.
-/

namespace EngineBProof414

open scoped BigOperators
open MeasureTheory Dirty Engine EngineBParts

/-- The sublevel set of one frequency `ℓ * Dd`, indexed by the pair `(Dd, ℓ)`. -/
def piece (Y : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ r < 1 ∧ dZ ((((p.2 * p.1 : ℕ) : ℤ) : ℝ) * r) ≤ Y ^ (-0.7 : ℝ)}

/-- The bad set of the first test lies in the union of the pieces over omission values and `ℓ`. -/
theorem bad_subset (hOC : OmissionCount) (X : Data) (k : Kern) (G : Finset (Site X)) :
    {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r} ⊆
      ⋃ p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊), piece k.Y p := by
  intro r hr
  obtain ⟨h0, h1, hnot⟩ := hr
  unfold Test1r at hnot
  push Not at hnot
  obtain ⟨Dd, hDd, _, _, ℓ, hℓ1, hℓY, hdz⟩ := hnot
  refine Set.mem_iUnion₂.2 ⟨(Dd, ℓ), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_Icc]
    exact ⟨((hOC.1 X G).1 Dd).2 hDd, hℓ1, Nat.le_floor hℓY⟩
  · have hcast : ((((ℓ * Dd : ℕ) : ℤ) : ℝ) * r) = (ℓ : ℝ) * Dd * r := by
      push_cast; ring
    show 0 ≤ r ∧ r < 1 ∧ dZ ((((ℓ * Dd : ℕ) : ℤ) : ℝ) * r) ≤ k.Y ^ (-0.7 : ℝ)
    rw [hcast]
    exact ⟨h0, h1, hdz⟩

/-- Each piece with `Dd` an omission value and `1 ≤ ℓ` has measure at most `2 Y^(-0.7)`. -/
theorem piece_le (hOF : OneFrequency) (hOC : OmissionCount) (X : Data) (k : Kern)
    (G : Finset (Site X)) (p : ℕ × ℕ)
    (hp : p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)) :
    volume (piece k.Y p) ≤ ENNReal.ofReal (2 * k.Y ^ (-0.7 : ℝ)) := by
  rw [Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨hp1, hp2, _⟩ := hp
  have hd : 0 < p.1 := (hOC.1 X G).2.1 p.1 hp1
  have hn : (((p.2 * p.1 : ℕ) : ℤ)) ≠ 0 := by
    have : 0 < p.2 * p.1 := Nat.mul_pos (by omega) hd
    exact_mod_cast this.ne'
  calc volume (piece k.Y p)
      ≤ ENNReal.ofReal (min 1 (2 * k.Y ^ (-0.7 : ℝ))) := (hOF _ hn _).1
    _ ≤ ENNReal.ofReal (2 * k.Y ^ (-0.7 : ℝ)) := ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- `⌊Y^0.2⌋₊`-many `ℓ` times at most `(J+1)^K` omission values. -/
theorem card_le (hOC : OmissionCount) (X : Data) (k : Kern) (G : Finset (Site X))
    (hG : Reg.IsG (setup X) G) (hY0 : 0 < k.Y) :
    (((omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)).card : ℝ) ≤
      ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (0.2 : ℝ) := by
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
  have h1 : ((omissions X G).card : ℝ) ≤ ((X.J + 1 : ℕ) : ℝ) ^ X.K := by
    exact_mod_cast (hOC.1 X G).2.2 hG
  have h2 : ((⌊k.Y ^ (0.2 : ℝ)⌋₊ : ℕ) : ℝ) ≤ k.Y ^ (0.2 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hY0.le _)
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

/-- `Y^0.2 Y^(-0.7) = Y^(-1/2)` for `Y > 0`. -/
theorem rpow_combine (Y : ℝ) (hY0 : 0 < Y) :
    Y ^ (0.2 : ℝ) * Y ^ (-0.7 : ℝ) = Y ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_add hY0]
  congr 1
  norm_num

/-- n61: `Test1Bound` from n55 `OneFrequency` and n57 `OmissionCount`. -/
theorem test1Bound (hOF : OneFrequency) (hOC : OmissionCount) : Test1Bound := by
  intro X k G hG hY
  classical
  have hY0 : 0 < k.Y := lt_of_lt_of_le one_pos hY
  have hδ0 : 0 ≤ k.Y ^ (-0.7 : ℝ) := Real.rpow_nonneg hY0.le _
  calc volume {r : ℝ | 0 ≤ r ∧ r < 1 ∧ ¬ Test1r X k G r}
      ≤ volume (⋃ p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊), piece k.Y p) :=
        measure_mono (bad_subset hOC X k G)
    _ ≤ ∑ p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊), volume (piece k.Y p) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊),
          ENNReal.ofReal (2 * k.Y ^ (-0.7 : ℝ)) :=
        Finset.sum_le_sum (fun p hp => piece_le hOF hOC X k G p hp)
    _ = ENNReal.ofReal
          ((((omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)).card : ℝ) *
            (2 * k.Y ^ (-0.7 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        calc (((omissions X G) ×ˢ (Finset.Icc 1 ⌊k.Y ^ (0.2 : ℝ)⌋₊)).card : ℝ) *
              (2 * k.Y ^ (-0.7 : ℝ))
            ≤ (((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (0.2 : ℝ)) * (2 * k.Y ^ (-0.7 : ℝ)) :=
              mul_le_mul_of_nonneg_right (card_le hOC X k G hG hY0) (by positivity)
          _ = 2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * (k.Y ^ (0.2 : ℝ) * k.Y ^ (-0.7 : ℝ)) := by ring
          _ = 2 * ((X.J + 1 : ℕ) : ℝ) ^ X.K * k.Y ^ (-(1 / 2 : ℝ)) := by
              rw [rpow_combine k.Y hY0]

end EngineBProof414

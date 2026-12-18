import BPrimeSelection
import BDataConstruction

namespace BNonVacProof

/-- The only assumed graph statement is the already closed zero control. -/
theorem main (control : Engine.BZeroControl) : Engine.BNonVac := by
  classical
  refine ⟨control, ?_⟩
  intro K hK c κ Cflat cY hc hκ hflat hcY Lstar
  let L : ℝ := max Lstar 1
  let J : ℕ := ⌊L ^ κ⌋₊
  let m : ℕ := J+1
  let W : ℝ := max (Cflat * Real.log L) ((m : ℝ)*Real.log 2)
  let w : Fin K → ℝ := fun i => (8*c)^(i : ℕ)*W
  have hL : 1 ≤ L := le_max_right _ _
  have hW0 : 0 ≤ W := by
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (le_max_right _ _)
  have hbase : 1 ≤ 8*c := by linarith
  have hwi (i : Fin K) : W ≤ w i := by
    dsimp [w]
    have hp : 1 ≤ (8*c)^(i : ℕ) := one_le_pow₀ hbase
    nlinarith
  have hwm (i : Fin K) : (m : ℝ)*Real.log 2 ≤ w i :=
    (le_max_right _ _).trans (hwi i)
  have hprimes (i : Fin K) := primes_in_band m c (w i) hc (hwm i)
  choose s hsc hsp using hprimes
  let X : Dirty.Data := bandData K J c w
  have hX : X.K = K := rfl
  have hsub (i : Fin X.K) : s i ⊆ Dirty.P X i := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hsp i p hp
    apply Finset.mem_filter.mpr
    exact ⟨in_exactBand c (w i) p hpp hlo hhi, hpp⟩
  have hcard (i : Fin X.K) : (s i).card = X.J+1 := hsc i
  obtain ⟨G, hG, D, hD, hDpos⟩ := group_omission X s hsub hcard
  let f : ℝ := Engine.BFirst K hK X hX
  let k : Dirty.Kern := ⟨max 1 (f/cY), (D : ℝ), fun _ => 0, fun _ => 0, fun _ => 0⟩
  have hY : 1 ≤ k.Y := le_max_left _ _
  have hfY : f ≤ cY*k.Y := by
    have := le_max_right (1 : ℝ) (f/cY)
    have hh : f ≤ max 1 (f/cY) * cY := (div_le_iff₀ hcY).mp this
    simpa only [k, mul_comm] using hh
  have hwindow : ∃ Dd : ℕ, Dirty.IsOmission X G Dd ∧
      k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2*k.d0 := by
    refine ⟨D, hD, le_rfl, ?_⟩
    change (D : ℝ) < 2*(D : ℝ)
    exact_mod_cast (by omega : D < 2*D)
  refine ⟨L, X, hX, k, G, le_max_left _ _, rfl, hG, ?_, hwindow,
    control X k G hY hwindow⟩
  refine ⟨?_, ?_, ?_, ?_, hY, hfY⟩
  · intro i
    rfl
  · intro i j hij
    change 8*c*((8*c)^(i : ℕ)*W) ≤ (8*c)^(j : ℕ)*W
    apply le_of_eq
    rw [← hij, pow_succ]
    ring
  · intro i
    exact (le_max_left _ _).trans (hwi i)
  · exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)

end BNonVacProof

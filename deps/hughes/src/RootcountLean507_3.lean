import RootcountLean507_2
import RCDFTBoxIdentity
import RCIntervalDFTBound
import RCHarmonicGCD
import RCWeightedCyclicCounting
import RCLogAbsorption
import RCRuBridge
import RCCanonicalRu
import RootcountN
import RootcountDefs
import RCFullRuBounds
import RCFiberEstimate
open scoped BigOperators

section CopiedN59Proof450

namespace RootcountJoins450
open RootcountCPlan
open scoped BigOperators

private noncomputable def harmonicSum (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, 1/(r : ℝ)

private theorem harmonicSum_nonneg (R : ℕ) : 0 ≤ harmonicSum R := by
  unfold harmonicSum
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem harmonicSum_bound (n : ℕ) (hn : 1 ≤ n) :
    harmonicSum (n/2) + 1 ≤ 2 + Real.log n := by
  have he : harmonicSum (n/2) = (harmonic (n/2) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [harmonicSum, one_div]
  rw [he]
  by_cases h : n/2 = 0
  · simp only [h, harmonic_zero, Rat.cast_zero, zero_add]
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith
  · have hpos : (0 : ℝ) < (n/2 : ℕ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
    have hl := Real.log_le_log hpos (show ((n/2 : ℕ) : ℝ) ≤ n by exact_mod_cast (Nat.div_le_self n 2))
    have hb := harmonic_le_one_add_log (n/2)
    linarith

private theorem interval_zero_norm (hI : IntervalDFTBound) (n : ℕ) [NeZero n]
    (a : ZMod n) (L : ℕ) (hL : L ≤ n) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) 0‖ ≤ 1 := by
  rw [(hI n a L hL).1, norm_div]
  simp only [Complex.norm_natCast]
  exact (div_le_one (by exact_mod_cast (NeZero.pos n))).2 (by exact_mod_cast hL)

private theorem interval_weight_sum (hI : IntervalDFTBound) (n : ℕ) [NeZero n]
    (a : ZMod n) (L : ℕ) (hL : L ≤ n) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r) :
    (∑ x ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖ * w x.valMinAbs.natAbs) ≤
      ∑ r ∈ Finset.Icc 1 (n/2), w r / (r : ℝ) := by
  classical
  let F := normalizedDFT (cycIndicator (cycInterval a L))
  let s : Finset (ZMod n) := Finset.univ.erase 0
  have maps : ∀ x ∈ s, x.valMinAbs.natAbs ∈ Finset.Icc 1 (n/2) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hz : x.valMinAbs ≠ 0 := by simpa using hx0
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by simpa using hz), ZMod.natAbs_valMinAbs_le x⟩
  change (∑ x ∈ s, ‖F x‖ * w x.valMinAbs.natAbs) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_le_sum
  intro r hr
  let t := s.filter (fun x => x.valMinAbs.natAbs = r)
  have hcard : t.card ≤ 2 := by
    have hsub : t ⊆ {(r : ZMod n), -(r : ZMod n)} := by
      intro x hx
      have he := (Finset.mem_filter.mp hx).2
      have he' : x.valMinAbs.natAbs = (r : ℤ).natAbs := by simpa using he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq_natAbs_iff.mp he' with hp | hm
      · have hc := congrArg (fun z : ℤ => (z : ZMod n)) hp
        exact Or.inl (by simpa using hc)
      · have hc := congrArg (fun z : ℤ => (z : ZMod n)) hm
        exact Or.inr (by simpa using hc)
    exact (Finset.card_le_card hsub).trans (by
      simpa using Finset.card_insert_le (r : ZMod n) {-(r : ZMod n)})
  calc
    _ ≤ ∑ _x ∈ t, (1/(2*(r : ℝ))) * w r := by
      apply Finset.sum_le_sum
      intro x hx
      have ht := Finset.mem_filter.mp hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp ht.1).1
      have hb := ((hI n a L hL).2 x hx0).trans (min_le_right _ _)
      change ‖F x‖ ≤ _ at hb
      rw [ht.2] at hb ⊢
      exact mul_le_mul_of_nonneg_right hb (hw r)
    _ = (t.card : ℝ) * ((1/(2*(r : ℝ))) * w r) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((1/(2*(r : ℝ))) * w r) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) (hw r))
    _ = w r / (r : ℝ) := by ring

private theorem interval_norm_sum (hI : IntervalDFTBound) (n : ℕ) [NeZero n]
    (a : ZMod n) (L : ℕ) (hL : L ≤ n) :
    (∑ x : ZMod n, ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖) ≤
      1 + harmonicSum (n/2) := by
  classical
  have hw := interval_weight_sum hI n a L hL (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at hw
  have hz := interval_zero_norm hI n a L hL
  have he := Finset.sum_erase_add (Finset.univ : Finset (ZMod n))
    (fun x => ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖) (Finset.mem_univ 0)
  change _ ≤ 1 + ∑ r ∈ Finset.Icc 1 (n/2), 1/(r : ℝ)
  linarith

private theorem gcd_quarter_le (r v : ℕ) (hv : 1 ≤ v) :
    (Nat.gcd r v : ℝ)^(1/4 : ℝ) ≤ Nat.gcd r v := by
  have hge : (1 : ℝ) ≤ Nat.gcd r v := by exact_mod_cast (Nat.gcd_pos_of_pos_right r hv)
  calc
    _ ≤ (Nat.gcd r v : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    _ = _ := Real.rpow_one _

private theorem interval_gcd_sum (hI : IntervalDFTBound) (hH : HarmonicGCD)
    (n : ℕ) [NeZero n] (a : ZMod n) (L : ℕ) (hL : L ≤ n)
    (v : ℕ) (hv : 1 ≤ v) :
    (∑ x ∈ (Finset.univ : Finset (ZMod n)).erase 0,
      ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖ *
        (Nat.gcd x.valMinAbs.natAbs v : ℝ)^(1/4 : ℝ)) ≤
      (v.divisors.card : ℝ)*harmonicSum (n/2) := by
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 (n/2), (Nat.gcd r v : ℝ)^(1/4 : ℝ)/(r : ℝ) :=
      interval_weight_sum hI n a L hL _ (fun _ => by positivity)
    _ ≤ ∑ r ∈ Finset.Icc 1 (n/2), (Nat.gcd r v : ℝ)/(r : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      exact div_le_div_of_nonneg_right (gcd_quarter_le r v hv) (by positivity)
    _ ≤ _ := hH v (n/2) hv

private theorem divisors_le_tau3 (m : ℕ) (hm : m ≠ 0) : m.divisors.card ≤ tau3 m := by
  have he : (1 : ℕ) ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm⟩
  have hh := Finset.single_le_sum (f := fun d => (m/d).divisors.card)
    (s := m.divisors) (fun _ _ => Nat.zero_le _) he
  simpa only [Nat.div_one, tau3] using hh

private theorem frequency_upper (n : ℕ) [NeZero n] (x : ZMod n) :
    |x.valMinAbs| ≤ ((n/2 : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast ZMod.natAbs_valMinAbs_le x

private theorem frequency_nonzero (n : ℕ) [NeZero n] (x y : ZMod n)
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < max |x.valMinAbs| |y.valMinAbs| := by
  rcases hxy with hx | hy
  · exact lt_of_lt_of_le (abs_pos.mpr (by simpa using hx)) (le_max_left _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr (by simpa using hy)) (le_max_right _ _)

theorem weightedFromGeneric : (RootcountCPlan.DFTBoxIdentity → RootcountCPlan.IntervalDFTBound → RootcountCPlan.HarmonicGCD → RootcountCPlan.WeightedCyclicCounting) := by
  classical
  intro hD hI hH
  refine ⟨1, zero_lt_one, ?_⟩
  intro u S _ hu hS M p K hK hfreq a b L1 L2 hL1 hL2
  let n := u*S
  let s := Nat.gcd u S
  let t := u*s
  let H := harmonicSum (n/2)
  let T : ℝ := tau3 t
  let Q : ℝ := (s : ℝ)^(1/4 : ℝ)
  let F := normalizedDFT (cycIndicator (cycInterval a L1))
  let G := normalizedDFT (cycIndicator (cycInterval b L2))
  let e : Finset (ZMod (u*S)) := Finset.univ.erase 0
  let A := ∑ h : ZMod (u*S), ‖F h‖
  let U := ∑ h ∈ e, ‖F h‖ * (Nat.gcd h.valMinAbs.natAbs u : ℝ)^(1/4 : ℝ)
  let V := ∑ k ∈ e, ‖G k‖ * (Nat.gcd k.valMinAbs.natAbs t : ℝ)^(1/4 : ℝ)
  have hs : 1 ≤ s := Nat.gcd_pos_of_pos_left S hu
  have ht : 1 ≤ t := Nat.mul_pos hu hs
  have hn : 1 ≤ n := Nat.mul_pos hu hS
  have hH0 : 0 ≤ H := harmonicSum_nonneg _
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 1 ≤ Q := Real.one_le_rpow (by exact_mod_cast hs) (by norm_num)
  have hQ0 : 0 ≤ Q := le_trans zero_le_one hQ
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun _ _ => by positivity)
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun _ _ => by positivity)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have htu : (u.divisors.card : ℝ) ≤ T := by
    dsimp only [T]
    exact_mod_cast (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega : t ≠ 0)
      (show u ∣ t from dvd_mul_right u s))).trans (divisors_le_tau3 t (by omega))
  have htt : (t.divisors.card : ℝ) ≤ T := by
    dsimp only [T]
    exact_mod_cast divisors_le_tau3 t (by omega)
  have hUb : U ≤ T*H :=
    (interval_gcd_sum hI hH (u*S) a L1 hL1 u hu).trans (mul_le_mul_of_nonneg_right htu hH0)
  have hVb : V ≤ T*H :=
    (interval_gcd_sum hI hH (u*S) b L2 hL2 t ht).trans (mul_le_mul_of_nonneg_right htt hH0)
  have hAb : A ≤ 1+H := interval_norm_sum hI (u*S) a L1 hL1
  have hG0 : ‖G 0‖ ≤ 1 := interval_zero_norm hI (u*S) b L2 hL2
  have haxis : ∀ h ∈ e, ‖cycExp p h 0‖ ≤
      K*(Q*(Nat.gcd h.valMinAbs.natAbs u : ℝ)^(1/4 : ℝ)) := by
    intro h hh
    have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
    have hf := hfreq h.valMinAbs 0
      (by simpa using frequency_nonzero (u*S) h 0 (Or.inl hh0))
      (by simpa using max_le (frequency_upper (u*S) h) (frequency_upper (u*S) 0))
    simp only [Int.cast_zero, ZMod.coe_valMinAbs, ite_true, Nat.cast_mul] at hf
    rw [Real.mul_rpow (Nat.cast_nonneg (Nat.gcd u S)) (Nat.cast_nonneg (Nat.gcd h.valMinAbs.natAbs u))] at hf
    exact hf
  have hother : ∀ h : ZMod (u*S), ∀ k ∈ e, ‖cycExp p h k‖ ≤
      K*(Nat.gcd k.valMinAbs.natAbs t : ℝ)^(1/4 : ℝ) := by
    intro h k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkz : k.valMinAbs ≠ 0 := by simpa using hk0
    have hf := hfreq h.valMinAbs k.valMinAbs
      (frequency_nonzero (u*S) h k (Or.inr hk0))
      (max_le (frequency_upper (u*S) h) (frequency_upper (u*S) k))
    simpa only [ZMod.coe_valMinAbs, ite_eq_right hkz] using hf
  let f := fun h k => F h * G k * cycExp p h k
  have hsplit : (cycCount p (cycInterval a L1) (cycInterval b L2) : ℂ) -
      (M : ℂ)*((L1 : ℂ)/(u*S : ℕ))*((L2 : ℂ)/(u*S : ℕ)) =
      (∑ h ∈ e, f h 0) + ∑ h : ZMod (u*S), ∑ k ∈ e, f h k := by
    have hz : f 0 0 = (M : ℂ)*((L1 : ℂ)/(u*S : ℕ))*((L2 : ℂ)/(u*S : ℕ)) := by
      dsimp [f, F, G]
      rw [(hI (u*S) a L1 hL1).1, (hI (u*S) b L2 hL2).1]
      simp only [cycExp, zero_mul, zero_add, AddChar.map_zero_eq_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    have hi := hD (u*S) M p (cycInterval a L1) (cycInterval b L2)
    change (cycCount p _ _ : ℂ) = ∑ h, ∑ k, f h k at hi
    have he (h : ZMod (u*S)) : (∑ k : ZMod (u*S), f h k) = (∑ k ∈ e, f h k)+f h 0 :=
      (Finset.sum_erase_add Finset.univ (f h) (Finset.mem_univ 0)).symm
    rw [hi]
    simp_rw [he]
    rw [Finset.sum_add_distrib,
      ← Finset.sum_erase_add Finset.univ (fun h => f h 0) (Finset.mem_univ 0), hz]
    dsimp only [e]
    ring
  have hdisc : |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
      (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      (∑ h ∈ e, ‖F h‖*‖G 0‖*‖cycExp p h 0‖) +
        ∑ h : ZMod (u*S), ∑ k ∈ e, ‖F h‖*‖G k‖*‖cycExp p h k‖ := by
    have hr : |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| =
        ‖(cycCount p (cycInterval a L1) (cycInterval b L2) : ℂ) -
        (M : ℂ)*((L1 : ℂ)/(u*S : ℕ))*((L2 : ℂ)/(u*S : ℕ))‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    rw [hr, hsplit]
    calc
      _ ≤ ‖∑ h ∈ e, f h 0‖ + ‖∑ h : ZMod (u*S), ∑ k ∈ e, f h k‖ := norm_add_le _ _
      _ ≤ (∑ h ∈ e, ‖f h 0‖) + ∑ h : ZMod (u*S), ∑ k ∈ e, ‖f h k‖ := by
        apply add_le_add (norm_sum_le _ _)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ = _ := by simp only [f, norm_mul]
  have hweighted : |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
      (M : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      K*(‖G 0‖*Q*U+A*V) := by
    refine hdisc.trans ?_
    calc
      _ ≤ (∑ h ∈ e, ‖F h‖*‖G 0‖*(K*(Q*(Nat.gcd h.valMinAbs.natAbs u : ℝ)^(1/4 : ℝ)))) +
          ∑ h : ZMod (u*S), ∑ k ∈ e, ‖F h‖*‖G k‖*(K*(Nat.gcd k.valMinAbs.natAbs t : ℝ)^(1/4 : ℝ)) := by
        apply add_le_add
        · exact Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (haxis h hh) (by positivity))
        · apply Finset.sum_le_sum
          intro h _
          exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hother h k hk) (by positivity))
      _ = _ := by
        dsimp only [A, U, V]
        simp_rw [mul_add, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intro h _
          ring
        · rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro h _
          ring
  have hlog := harmonicSum_bound n hn
  have hlog0 : 0 ≤ 2+Real.log (n : ℝ) := le_trans (by linarith) hlog
  have hpoly : Q*(T*H)+(1+H)*(T*H) ≤ T*Q*(H+1)^2 := by
    have hx : (1+H)*(T*H) ≤ Q*((1+H)*(T*H)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ (1+H)*(T*H))
    nlinarith [mul_nonneg hT0 hQ0]
  calc
    _ ≤ K*(‖G 0‖*Q*U+A*V) := hweighted
    _ ≤ K*(1*Q*(T*H)+(1+H)*(T*H)) := by gcongr
    _ = K*(Q*(T*H)+(1+H)*(T*H)) := by ring
    _ ≤ K*(T*Q*(H+1)^2) := mul_le_mul_of_nonneg_left hpoly hK
    _ ≤ K*(T*Q*(2+Real.log (n : ℝ))^2) := by gcongr
    _ = _ := by dsimp [T, Q, n, t, s]; ring

end RootcountJoins450

end CopiedN59Proof450

section CopiedRCAssembleWeightedCyclicCounting
namespace RootcountCAssembly
open RootcountCPlan
theorem weighted_of (h1 : DFTBoxIdentity) (h2 : IntervalDFTBound)
    (h3 : HarmonicGCD) (h4 : (RootcountCPlan.DFTBoxIdentity → RootcountCPlan.IntervalDFTBound → RootcountCPlan.HarmonicGCD → RootcountCPlan.WeightedCyclicCounting)) : WeightedCyclicCounting := h4 h1 h2 h3
end RootcountCAssembly

end CopiedRCAssembleWeightedCyclicCounting

section CopiedLogAbsorptionProof446

namespace RootcountCPlan

theorem logAbsorption_proof : LogAbsorption := by
  refine ⟨2704, by norm_num, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hy : 1 ≤ x ^ (1 / 50 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog : Real.log x ≤ 50 * x ^ (1 / 50 : ℝ) := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 50)
    convert h using 1
    ring
  calc
    (2 + Real.log x) ^ 2 ≤ (52 * x ^ (1 / 50 : ℝ)) ^ 2 := by
      gcongr
      nlinarith
    _ = 2704 * (x ^ (1 / 50 : ℝ)) ^ 2 := by ring
    _ = 2704 * x ^ (1 / 25 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx0]
      norm_num

end RootcountCPlan

end CopiedLogAbsorptionProof446

section CopiedN72Proof441

-- Complete proof developed.
-- The following sections are kept in the order of the local development.

-- FiberCyclic441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

noncomputable def ruPoints (u S : ℕ) (c0 v0 d0 : ℤ) :
    Fin (ruModPairs u S c0 v0 d0).card → ZMod (u*S) × ZMod (u*S) :=
  fun i => ((ruModPairs u S c0 v0 d0).equivFin.symm i).val

theorem cycExp_ruPoints (hc : CanonicalRu) (u S : ℕ) [NeZero (u*S)]
    (hu : 1 ≤ u) (hS : 1 ≤ S) (c0 v0 d0 h k : ℤ) :
    cycExp (ruPoints u S c0 v0 d0) (h : ZMod (u*S)) (k : ZMod (u*S)) =
      ruExp u S c0 v0 d0 h k := by
  rw [(hc u S hu hS c0 v0 d0).2.2]
  unfold cycExp ruPoints
  rw [← Finset.sum_coe_sort (ruModPairs u S c0 v0 d0)]
  exact Equiv.sum_comp (ruModPairs u S c0 v0 d0).equivFin.symm
    (fun q : ↥(ruModPairs u S c0 v0 d0) =>
      ZMod.stdAddChar ((h : ZMod (u*S))*q.val.1+(k : ZMod (u*S))*q.val.2))

theorem raw_cyclic_discrepancy (hc : CanonicalRu) (hf : FullRuBounds)
    (hw : WeightedCyclicCounting) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u S : ℕ) [NeZero (u*S)],
    1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
    Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
    ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2) : ℝ) -
      ((ruModPairs u S c0 v0 d0).card : ℝ) *
        ((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C * ((u*Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ) *
        (tau3 (u*Nat.gcd u S) : ℝ) * (Nat.gcd u S : ℝ)^(1/4 : ℝ) *
        (2+Real.log ((u*S : ℕ) : ℝ))^2 := by
  obtain ⟨CK, hCK, hfull⟩ := hf
  obtain ⟨CW, hCW, hweighted⟩ := hw
  refine ⟨CW*CK, mul_nonneg hCW.le hCK, ?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  let K : ℝ := CK * ((u*Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)
  have hK : 0 ≤ K := mul_nonneg hCK (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfreq : ∀ h k : ℤ, 0 < max |h| |k| →
      max |h| |k| ≤ ((u*S/2 : ℕ) : ℤ) →
      ‖cycExp (ruPoints u S c0 v0 d0) (h : ZMod (u*S)) (k : ZMod (u*S))‖ ≤
      K * (if k = 0 then ((Nat.gcd u S * Nat.gcd h.natAbs u : ℕ) : ℝ)^(1/4 : ℝ)
        else (Nat.gcd k.natAbs (u*Nat.gcd u S) : ℝ)^(1/4 : ℝ)) := by
    intro h k hne _
    rw [cycExp_ruPoints hc u S hu hS1]
    by_cases hk : k = 0
    · subst k
      have hh : h ≠ 0 := by intro hh; subst h; norm_num at hne
      simpa only [K, ite_true] using (hfull u S hu hS c0 v0 d0 hdet).2 h hh
    · simpa only [K, if_neg hk] using (hfull u S hu hS c0 v0 d0 hdet).1 h k hk
  have h := hweighted u S hu hS1 (ruModPairs u S c0 v0 d0).card
    (ruPoints u S c0 v0 d0) K hK hfreq a b L1 L2 hL1 hL2
  simpa only [K, mul_assoc] using h

/-- Kept symbolic: the natural constant is large, but no huge numeral is
 evaluated in the proof. -/
theorem tau_eighth (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ m : ℕ, m ≠ 0 → (tau3 m : ℝ) ≤ C * (m : ℝ)^(1/8 : ℝ) := by
  let c : ℕ := ((2*8)^(2*8))^(2^(2*8))
  refine ⟨(c : ℝ)^(1/8 : ℝ), Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  intro m hm
  have hn : tau3 m ^ 8 ≤ c*m := ht 8 (by decide) m hm
  have hr : (tau3 m : ℝ)^8 ≤ (c : ℝ)*(m : ℝ) := by exact_mod_cast hn
  have hroot := Real.rpow_le_rpow (show 0 ≤ (tau3 m : ℝ)^8 by positivity)
    hr (show 0 ≤ (1/8 : ℝ) by norm_num)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) 8 (1/8 : ℝ),
    Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg m)] at hroot
  norm_num only [Nat.cast_ofNat, mul_one, show (8 : ℝ)*(1/8) = 1 by norm_num,
    Real.rpow_one] at hroot
  exact hroot

theorem analytic_envelope (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (hl : LogAbsorption) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u S : ℕ, 1 ≤ u → 1 ≤ S →
      ((u*Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ) *
        (tau3 (u*Nat.gcd u S) : ℝ) * (Nat.gcd u S : ℝ)^(1/4 : ℝ) *
        (2+Real.log ((u*S : ℕ) : ℝ))^2 ≤
      C * (u : ℝ)^(391/400 : ℝ) * (S : ℝ)^(491/400 : ℝ) := by
  obtain ⟨CT, hCT, htau⟩ := tau_eighth ht
  obtain ⟨CL, hCL, hlog⟩ := hl
  refine ⟨CT*CL, mul_nonneg hCT hCL.le, ?_⟩
  intro u S hu hS
  have hu0 : 0 < u := lt_of_lt_of_le (by decide) hu
  have hS0 : 0 < S := lt_of_lt_of_le (by decide) hS
  have hg0 : 0 < Nat.gcd u S := Nat.gcd_pos_of_pos_left S hu0
  have hm0 : u*Nat.gcd u S ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hu0 hg0)
  have hn0 : 0 < ((u*S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hu0 hS0
  have hn1 : 1 ≤ ((u*S : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hu hS
  have hmn : ((u*Nat.gcd u S : ℕ) : ℝ) ≤ ((u*S : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left u (Nat.gcd_le_right u hS0)
  have hgr : (Nat.gcd u S : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast Nat.gcd_le_right u hS0
  have ha := Real.rpow_le_rpow (show 0 ≤ ((u*Nat.gcd u S : ℕ) : ℝ) by positivity)
    hmn (show 0 ≤ (13/16 : ℝ) by norm_num)
  have ht' := (htau _ hm0).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hmn (show 0 ≤ (1/8 : ℝ) by norm_num)) hCT)
  have hg := Real.rpow_le_rpow (Nat.cast_nonneg _) hgr (show 0 ≤ (1/4 : ℝ) by norm_num)
  have hl' := hlog _ hn1
  calc
    _ ≤ ((u*S : ℕ) : ℝ)^(13/16 : ℝ) *
        (CT*((u*S : ℕ) : ℝ)^(1/8 : ℝ)) * (S : ℝ)^(1/4 : ℝ) *
        (CL*((u*S : ℕ) : ℝ)^(1/25 : ℝ)) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul ha ht' (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          hg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        hl' (sq_nonneg _) (by positivity)
    _ = (CT*CL) * (u : ℝ)^(391/400 : ℝ) * (S : ℝ)^(491/400 : ℝ) := by
      simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg S)]
      have huR : 0 < (u : ℝ) := by exact_mod_cast hu0
      have hSR : 0 < (S : ℝ) := by exact_mod_cast hS0
      have huEq : (u : ℝ)^(391/400 : ℝ) =
          (u : ℝ)^(13/16 : ℝ) * (u : ℝ)^(1/8 : ℝ) * (u : ℝ)^(1/25 : ℝ) := by
        rw [← Real.rpow_add huR, ← Real.rpow_add huR]; norm_num
      have hSEq : (S : ℝ)^(491/400 : ℝ) =
          (S : ℝ)^(13/16 : ℝ) * (S : ℝ)^(1/8 : ℝ) * (S : ℝ)^(1/4 : ℝ) *
          (S : ℝ)^(1/25 : ℝ) := by
        rw [← Real.rpow_add hSR, ← Real.rpow_add hSR, ← Real.rpow_add hSR]; norm_num
      rw [huEq, hSEq]
      ring

theorem cyclic_discrepancy (hc : CanonicalRu) (hf : FullRuBounds)
    (hw : WeightedCyclicCounting) (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (hl : LogAbsorption) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u S : ℕ) [NeZero (u*S)],
    1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
    Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
    ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2) : ℝ) -
      ((ruModPairs u S c0 v0 d0).card : ℝ) *
        ((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C * (u : ℝ)^(391/400 : ℝ) * (S : ℝ)^(491/400 : ℝ) := by
  obtain ⟨CR, hCR, hraw⟩ := raw_cyclic_discrepancy hc hf hw
  obtain ⟨CE, hCE, henv⟩ := analytic_envelope ht hl
  refine ⟨CR*CE, mul_nonneg hCR hCE, ?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have h := hraw u S hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have he := mul_le_mul_of_nonneg_left
    (henv u S hu (Nat.one_le_iff_ne_zero.mpr hS.ne_zero)) hCR
  exact h.trans (by simpa only [mul_assoc] using he)

theorem cyclic_discrepancy_relaxed (hc : CanonicalRu) (hf : FullRuBounds)
    (hw : WeightedCyclicCounting) (ht : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (hl : LogAbsorption) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u S : ℕ) [NeZero (u*S)],
    1 ≤ u → Squarefree S → ∀ c0 v0 d0 : ℤ,
    Int.ModEq S ((u : ℤ)*d0-c0*v0) 1 →
    ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2) : ℝ) -
      ((ruModPairs u S c0 v0 d0).card : ℝ) *
        ((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤
      C * (u : ℝ)^(99/100 : ℝ) * (S : ℝ)^2 := by
  obtain ⟨C, hC, hcyc⟩ := cyclic_discrepancy hc hf hw ht hl
  refine ⟨C, hC, ?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  apply (hcyc u S hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2).trans
  have huR : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hSR : 1 ≤ (S : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  have hU := Real.rpow_le_rpow_of_exponent_le huR
    (show (391/400 : ℝ) ≤ 99/100 by norm_num)
  have hS' := Real.rpow_le_rpow_of_exponent_le hSR
    (show (491/400 : ℝ) ≤ 2 by norm_num)
  rw [Real.rpow_two] at hS'
  exact mul_le_mul (mul_le_mul_of_nonneg_left hU hC) hS'
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

end RootcountFiber441

-- PeriodCount441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

/-- Number of integers in a consecutive list whose image modulo m is x. -/
noncomputable def coordCount {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) : ℕ := by
  classical
  exact ((Finset.range L).filter (fun j : ℕ => a+(j : ZMod m)=x)).card

/-- Count in a rectangle, allowing either coordinate to cross many periods. -/
noncomputable def gridCount {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (a b : ZMod m) (L1 L2 : ℕ) : ℕ :=
  ∑ i, coordCount a (p i).1 L1 * coordCount b (p i).2 L2

theorem mem_cycInterval {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) :
    x ∈ cycInterval a L ↔ ∃ j : ℕ, j < L ∧ a+(j : ZMod m)=x := by
  classical
  simp [cycInterval]
  constructor
  · rintro ⟨j, hj, he⟩
    refine ⟨j, hj, ?_⟩
    rw [he]
    abel
  · rintro ⟨j, hj, he⟩
    refine ⟨j, hj, ?_⟩
    calc
      (j : ZMod m) = -a+(a+(j : ZMod m)) := by abel
      _ = -a+x := by rw [he]

theorem coordCount_zero {m : ℕ} [NeZero m] (a x : ZMod m) :
    coordCount a x 0 = 0 := by simp [coordCount]

theorem coordCount_add {m : ℕ} [NeZero m] (a x : ZMod m) (L1 L2 : ℕ) :
    coordCount a x (L1+L2) = coordCount a x L1 + coordCount (a+(L1 : ZMod m)) x L2 := by
  classical
  simp only [coordCount, Finset.card_filter, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add, add_assoc]

theorem coordCount_short {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) (hL : L ≤ m) :
    coordCount a x L = if x ∈ cycInterval a L then 1 else 0 := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => a+(j : ZMod m)) (Finset.range L) := by
    intro i hi j hj hij
    have hi' : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hL
    have hj' : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hL
    have heq : (i : ZMod m) = (j : ZMod m) := add_left_cancel hij
    have hval := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hval
  have hcard : (((Finset.range L).filter (fun j : ℕ => a+(j : ZMod m)=x)).image
      (fun j : ℕ => a+(j : ZMod m))).card = coordCount a x L := by
    exact Finset.card_image_of_injOn (hinj.mono (by intro j hj; exact (Finset.mem_filter.mp hj).1))
  by_cases hx : x ∈ cycInterval a L
  · rw [if_pos hx]
    have himg : ((Finset.range L).filter (fun j : ℕ => a+(j : ZMod m)=x)).image
        (fun j : ℕ => a+(j : ZMod m)) = {x} := by
      ext y
      constructor
      · intro hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2
      · intro hy
        have hyx : y = x := Finset.mem_singleton.mp hy
        subst y
        obtain ⟨j, hj, hjx⟩ := (mem_cycInterval a x L).mp hx
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hjx⟩, hjx⟩
    rw [← hcard, himg, Finset.card_singleton]
  · rw [if_neg hx]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hx ((mem_cycInterval a x L).mpr ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)

theorem coordCount_period {m : ℕ} [NeZero m] (a x : ZMod m) :
    coordCount a x m = 1 := by
  rw [coordCount_short a x m le_rfl, if_pos]
  apply (mem_cycInterval a x m).mpr
  refine ⟨(x-a).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val]
  abel

theorem coordCount_mul {m : ℕ} [NeZero m] (a x : ZMod m) (q : ℕ) :
    coordCount a x (q*m) = q := by
  induction q with
  | zero => simp [coordCount_zero]
  | succ q ih =>
    rw [Nat.succ_mul, coordCount_add, ih]
    simp [coordCount_period]

theorem coordCount_divmod {m : ℕ} [NeZero m] (a x : ZMod m) (L : ℕ) :
    coordCount a x L = L/m + if x ∈ cycInterval a (L%m) then 1 else 0 := by
  have heq : L = (L/m)*m + L%m := by simpa [Nat.mul_comm] using (Nat.div_add_mod L m).symm
  conv_lhs => rw [heq]
  rw [coordCount_add, coordCount_mul]
  simp only [Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  rw [coordCount_short a x (L%m) (Nat.mod_lt L (NeZero.pos m)).le]

theorem cycInterval_full {m : ℕ} [NeZero m] (a : ZMod m) :
    cycInterval a m = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  apply (mem_cycInterval a x m).mpr
  refine ⟨(x-a).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val]
  abel

theorem cycCount_eq_sum {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (s t : Finset (ZMod m)) :
    cycCount p s t = ∑ i, (if (p i).1 ∈ s then 1 else 0) *
      (if (p i).2 ∈ t then 1 else 0) := by
  classical
  unfold cycCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp_all

theorem gridCount_short {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (a b : ZMod m) (L1 L2 : ℕ)
    (h1 : L1 ≤ m) (h2 : L2 ≤ m) :
    gridCount p a b L1 L2 = cycCount p (cycInterval a L1) (cycInterval b L2) := by
  classical
  simp only [gridCount, coordCount_short _ _ _ h1, coordCount_short _ _ _ h2,
    cycCount_eq_sum]

theorem gridCount_decompose {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (a b : ZMod m) (L1 L2 : ℕ) :
    gridCount p a b L1 L2 = (L1/m)*(L2/m)*M +
      (L1/m)*cycCount p (cycInterval a m) (cycInterval b (L2%m)) +
      (L2/m)*cycCount p (cycInterval a (L1%m)) (cycInterval b m) +
      cycCount p (cycInterval a (L1%m)) (cycInterval b (L2%m)) := by
  classical
  simp only [gridCount, coordCount_divmod, cycCount_eq_sum, cycInterval_full,
    Finset.mem_univ, ite_true, one_mul, mul_one]
  simp only [Nat.add_mul, Nat.mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

example : coordCount (0 : ZMod 2) 0 5 = 3 := by rw [coordCount_divmod]; norm_num [cycInterval]
example : coordCount (0 : ZMod 2) 1 5 = 2 := by rw [coordCount_divmod]; norm_num [cycInterval]

end RootcountFiber441

-- GridDiscrepancy441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem length_divmod_real (m L : ℕ) (hm : 0 < m) :
    (L : ℝ)/(m : ℝ) = ((L/m : ℕ) : ℝ) + ((L%m : ℕ) : ℝ)/(m : ℝ) := by
  have h : (L : ℝ) = (m : ℝ)*((L/m : ℕ) : ℝ) + ((L%m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod L m).symm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  apply (div_eq_iff hmR).mpr
  rw [h]
  field_simp

theorem grid_discrepancy {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (E : ℝ)
    (hE : ∀ a b : ZMod m, ∀ L1 L2 : ℕ, L1 ≤ m → L2 ≤ m →
      |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤ E)
    (a b : ZMod m) (L1 L2 : ℕ) :
    |(gridCount p a b L1 L2 : ℝ) -
      (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤
      (((L1/m : ℕ) : ℝ)+((L2/m : ℕ) : ℝ)+1)*E := by
  have hr1 : L1%m ≤ m := (Nat.mod_lt L1 (NeZero.pos m)).le
  have hr2 : L2%m ≤ m := (Nat.mod_lt L2 (NeZero.pos m)).le
  let D1 : ℝ := (cycCount p (cycInterval a m) (cycInterval b (L2%m)) : ℝ) -
    (M : ℝ)*((m : ℝ)/m)*(((L2%m : ℕ) : ℝ)/m)
  let D2 : ℝ := (cycCount p (cycInterval a (L1%m)) (cycInterval b m) : ℝ) -
    (M : ℝ)*(((L1%m : ℕ) : ℝ)/m)*((m : ℝ)/m)
  let D3 : ℝ := (cycCount p (cycInterval a (L1%m)) (cycInterval b (L2%m)) : ℝ) -
    (M : ℝ)*(((L1%m : ℕ) : ℝ)/m)*(((L2%m : ℕ) : ℝ)/m)
  have h1 : |D1| ≤ E := hE a b m (L2%m) le_rfl hr2
  have h2 : |D2| ≤ E := hE a b (L1%m) m hr1 le_rfl
  have h3 : |D3| ≤ E := hE a b (L1%m) (L2%m) hr1 hr2
  have heq : (gridCount p a b L1 L2 : ℝ) -
      (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m) =
      ((L1/m : ℕ) : ℝ)*D1 + ((L2/m : ℕ) : ℝ)*D2 + D3 := by
    rw [gridCount_decompose]
    push_cast
    rw [length_divmod_real m L1 (NeZero.pos m), length_divmod_real m L2 (NeZero.pos m)]
    dsimp [D1, D2, D3]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    rw [div_self hmR]
    ring
  rw [heq]
  calc
    _ ≤ |((L1/m : ℕ) : ℝ)*D1| + |((L2/m : ℕ) : ℝ)*D2| + |D3| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = ((L1/m : ℕ) : ℝ)*|D1| + ((L2/m : ℕ) : ℝ)*|D2| + |D3| := by
      simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((L1/m : ℕ) : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0 : ℝ) ≤ ((L2/m : ℕ) : ℝ) from Nat.cast_nonneg _)]
    _ ≤ ((L1/m : ℕ) : ℝ)*E + ((L2/m : ℕ) : ℝ)*E + E := by
      gcongr
    _ = _ := by ring

end RootcountFiber441

-- IntegerBox441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

noncomputable def enumResidues {m : ℕ} (R : Finset (ZMod m × ZMod m)) :
    Fin R.card → ZMod m × ZMod m := fun i => (R.equivFin.symm i).val

theorem enum_sum_indicator {m : ℕ} (R : Finset (ZMod m × ZMod m))
    (q : ZMod m × ZMod m) :
    (∑ i : Fin R.card, if enumResidues R i = q then 1 else 0) =
      if q ∈ R then 1 else 0 := by
  classical
  calc
    _ = ∑ r : ↥R, if r.val = q then 1 else 0 :=
      Equiv.sum_comp R.equivFin.symm (fun r : ↥R => if r.val=q then (1 : ℕ) else 0)
    _ = ∑ r ∈ R, if r = q then 1 else 0 := Finset.sum_coe_sort R (fun r => if r=q then (1 : ℕ) else 0)
    _ = _ := by simp

theorem gridCount_enum {m : ℕ} [NeZero m]
    (R : Finset (ZMod m × ZMod m)) (a b : ZMod m) (L1 L2 : ℕ) :
    gridCount (enumResidues R) a b L1 L2 =
      (((Finset.range L1) ×ˢ (Finset.range L2)).filter
        (fun jk : ℕ × ℕ => (a+(jk.1 : ZMod m),b+(jk.2 : ZMod m)) ∈ R)).card := by
  classical
  simp only [gridCount, coordCount, Finset.card_filter, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_product]
  conv_lhs =>
    arg 2
    intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← enum_sum_indicator R (a+(j : ZMod m),b+(k : ZMod m))]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h1 : a+(j : ZMod m)=(enumResidues R i).1
  · by_cases h2 : b+(k : ZMod m)=(enumResidues R i).2
    · have he : enumResidues R i = (a+(j : ZMod m),b+(k : ZMod m)) := Prod.ext h1.symm h2.symm
      simp only [if_pos h1,if_pos h2,if_pos he,one_mul]
    · have he : enumResidues R i ≠ (a+(j : ZMod m),b+(k : ZMod m)) :=
        fun h => h2 (congrArg Prod.snd h).symm
      simp only [if_pos h1,if_neg h2,if_neg he,mul_zero]
  · have he : enumResidues R i ≠ (a+(j : ZMod m),b+(k : ZMod m)) :=
      fun h => h1 (congrArg Prod.fst h).symm
    simp only [if_neg h1,if_neg he,zero_mul]

noncomputable def integerBox (x y : ℤ) (L1 L2 : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range L1) ×ˢ (Finset.range L2)).image
    (fun jk : ℕ × ℕ => (x+(jk.1 : ℤ), y+(jk.2 : ℤ)))

theorem mem_integerBox (x y : ℤ) (L1 L2 : ℕ) (q : ℤ × ℤ) :
    q ∈ integerBox x y L1 L2 ↔
      x ≤ q.1 ∧ q.1 < x+(L1 : ℤ) ∧ y ≤ q.2 ∧ q.2 < y+(L2 : ℤ) := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j,k⟩, hjk, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_range] at hjk
    dsimp
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    apply Finset.mem_image.mpr
    refine ⟨((q.1-x).toNat,(q.2-y).toNat), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · apply Prod.ext <;> dsimp <;> omega

noncomputable def residueBox {m : ℕ} (R : Finset (ZMod m × ZMod m))
    (x y : ℤ) (L1 L2 : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (integerBox x y L1 L2).filter (fun q => ((q.1 : ZMod m),(q.2 : ZMod m)) ∈ R)

theorem residueBox_card {m : ℕ} [NeZero m]
    (R : Finset (ZMod m × ZMod m)) (x y : ℤ) (L1 L2 : ℕ) :
    (residueBox R x y L1 L2).card =
      gridCount (enumResidues R) (x : ZMod m) (y : ZMod m) L1 L2 := by
  classical
  rw [gridCount_enum]
  symm
  apply Finset.card_nbij (fun jk : ℕ × ℕ => (x+(jk.1 : ℤ),y+(jk.2 : ℤ)))
  · intro jk hjk
    obtain ⟨hrange,hR⟩ := Finset.mem_filter.mp hjk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨jk,hrange,rfl⟩, ?_⟩
    simpa only [Int.cast_add, Int.cast_natCast] using hR
  · intro jk1 h1 jk2 h2 he
    apply Prod.ext
    · have h := congrArg Prod.fst he
      dsimp at h
      exact_mod_cast add_left_cancel h
    · have h := congrArg Prod.snd he
      dsimp at h
      exact_mod_cast add_left_cancel h
  · intro q hq
    obtain ⟨hbox,hR⟩ := Finset.mem_filter.mp hq
    obtain ⟨jk,hjk,rfl⟩ := Finset.mem_image.mp hbox
    refine ⟨jk, Finset.mem_filter.mpr ⟨hjk, ?_⟩, rfl⟩
    simpa only [Int.cast_add, Int.cast_natCast] using hR

end RootcountFiber441

-- FiberResidues441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem mem_ruModPairs_iff (hb : RuBridge) (u S : ℕ) [NeZero (u*S)]
    (c0 v0 d0 c v : ℤ) :
    ((c : ZMod (u*S)),(v : ZMod (u*S))) ∈ ruModPairs u S c0 v0 d0 ↔
      Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧
        Int.ModEq (u*S) (c*v) ((u : ℤ)*d0-1) := by
  classical
  have hdiv : (S : ℤ) ∣ ((u*S : ℕ) : ℤ) := by
    refine ⟨(u : ℤ), ?_⟩
    push_cast
    ring
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    have hR : q ∈ Rootcount.Ru u S c0 v0 d0 := by
      rw [← hb u S c0 v0 d0]
      exact hq
    have hc : Int.ModEq (u*S) c q.1 :=
      (ZMod.intCast_eq_intCast_iff c q.1 (u*S)).mp (congrArg Prod.fst he).symm
    have hv : Int.ModEq (u*S) v q.2 :=
      (ZMod.intCast_eq_intCast_iff v q.2 (u*S)).mp (congrArg Prod.snd he).symm
    exact ⟨(Int.ModEq.of_dvd hdiv hc).trans hR.2.2.2.2.1,
      (Int.ModEq.of_dvd hdiv hv).trans hR.2.2.2.2.2.1,
      (hc.mul hv).trans hR.2.2.2.2.2.2⟩
  · rintro ⟨hc,hv,hcv⟩
    let m : ℤ := ((u*S : ℕ) : ℤ)
    have hm : 0 < m := by
      dsimp [m]
      exact_mod_cast NeZero.pos (u*S)
    have hcm : Int.ModEq m (c%m) c := Int.mod_modEq c m
    have hvm : Int.ModEq m (v%m) v := Int.mod_modEq v m
    have hR : (c%m,v%m) ∈ Rootcount.Ru u S c0 v0 d0 :=
      ⟨Int.emod_nonneg c (ne_of_gt hm), Int.emod_lt_of_pos c hm,
       Int.emod_nonneg v (ne_of_gt hm), Int.emod_lt_of_pos v hm,
       (Int.ModEq.of_dvd hdiv hcm).trans hc,
       (Int.ModEq.of_dvd hdiv hvm).trans hv,
       (hcm.mul hvm).trans hcv⟩
    apply Finset.mem_image.mpr
    refine ⟨(c%m,v%m), ?_, ?_⟩
    · rw [← hb u S c0 v0 d0] at hR
      exact hR
    · apply Prod.ext
      · exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcm
      · exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hvm

noncomputable def cLift {S : ℕ} [NeZero S] (g0 : SL S) : ℤ := (g0 0 1).val
noncomputable def vLift {S : ℕ} [NeZero S] (g0 : SL S) : ℤ := (g0 1 0).val
noncomputable def dLift {S : ℕ} [NeZero S] (g0 : SL S) : ℤ := (g0 1 1).val

theorem lifted_compatibility {S : ℕ} [NeZero S] (u : ℕ) (g0 : SL S)
    (hu : (u : ZMod S)=g0 0 0) :
    Int.ModEq S ((u : ℤ)*dLift g0-cLift g0*vLift g0) 1 := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  simp only [cLift,vLift,dLift,Int.cast_natCast,ZMod.natCast_zmod_val,hu]
  simpa only [Matrix.det_fin_two] using g0.det_coe

/-- Exact pair description; completion is still kept as a separate integer. -/
theorem fiber_iff_residue (hb : RuBridge) (hn : Rootcount.Na)
    (B : ℝ) (u S : ℕ) [NeZero S] [NeZero (u*S)]
    (hu : 1 ≤ u) (hS : Squarefree S) (g0 : SL S) (hres : (u : ZMod S)=g0 0 0)
    (I2 I3 : Set ℝ) (c v d : ℤ) :
    (c,v,d) ∈ fiber B u S g0 I2 I3 ↔
      0 ≤ c ∧ c < (u : ℤ) ∧ 1 ≤ v ∧ (v : ℝ)/B ∈ I2 ∧ (c : ℝ)/(u : ℝ) ∈ I3 ∧
      ((c : ZMod (u*S)),(v : ZMod (u*S))) ∈
        ruModPairs u S (cLift g0) (vLift g0) (dLift g0) ∧
      d = (1+c*v)/(u : ℤ) := by
  classical
  rw [mem_ruModPairs_iff hb]
  have hc : (c : ZMod S)=g0 0 1 ↔ Int.ModEq S c (cLift g0) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [cLift]
  have hv : (v : ZMod S)=g0 1 0 ↔ Int.ModEq S v (vLift g0) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [vLift]
  have hd : (d : ZMod S)=g0 1 1 ↔ Int.ModEq S d (dLift g0) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [dLift]
  have heq := hn.2 u S hu hS (cLift g0) (vLift g0) (dLift g0) c v
  constructor
  · intro h
    simp only [fiber, RootSet, Set.mem_setOf_eq, Int.cast_natCast] at h
    have hud : (u : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le (by decide) hu)
    have hdval : d = (1+c*v)/(u : ℤ) := by
      have hmul : 1+c*v=(u : ℤ)*d := by linarith [h.2.2.2.2.1]
      rw [hmul, Int.mul_ediv_cancel_left _ hud]
    have hcomplete : (u : ℤ)*((1+c*v)/(u : ℤ))-c*v=1 ∧
      Int.ModEq S c (cLift g0) ∧ Int.ModEq S v (vLift g0) ∧
      Int.ModEq S ((1+c*v)/(u : ℤ)) (dLift g0) := by
      rw [← hdval]
      exact ⟨h.2.2.2.2.1, hc.mp h.2.2.2.2.2.2.2.2.2.1,
        hv.mp h.2.2.2.2.2.2.2.2.2.2.1, hd.mp h.2.2.2.2.2.2.2.2.2.2.2⟩
    exact ⟨h.2.2.1,h.2.2.2.1,h.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
      heq.mpr hcomplete,hdval⟩
  · rintro ⟨hc0,hcu,hv1,hI2,hI3,hcong,rfl⟩
    have hdall := heq.mp hcong
    simp only [fiber, RootSet, Set.mem_setOf_eq, Int.cast_natCast]
    exact ⟨by exact_mod_cast hu,hv1,hc0,hcu,hdall.1,Set.mem_univ _,hI2,hI3,hres,
      hc.mpr hdall.2.1,hv.mpr hdall.2.2.1,(by simpa [dLift] using
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hdall.2.2.2)⟩

end RootcountFiber441

-- IntervalEndpoints441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

noncomputable def closedLo (a : ℝ) : ℤ := ⌈a⌉
noncomputable def closedLen (a b : ℝ) : ℕ := (⌊b⌋+1-⌈a⌉).toNat
noncomputable def openLo (a : ℝ) : ℤ := ⌊a⌋+1
noncomputable def openLen (a b : ℝ) : ℕ := (⌈b⌉-(⌊a⌋+1)).toNat

theorem length_estimate (l h : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (hl : t-1 ≤ (h : ℝ)-(l : ℝ)) (hh : (h : ℝ)-(l : ℝ) ≤ t+1) :
    |(((h-l).toNat : ℕ) : ℝ)-t| ≤ 1 := by
  by_cases hdelta : 0 ≤ h-l
  · have hcast : (((h-l).toNat : ℕ) : ℝ) = (h : ℝ)-(l : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdelta
    rw [hcast, abs_le]
    constructor <;> linarith
  · have hz : (h-l).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_lt (lt_of_not_ge hdelta))
    have hneg : (h : ℝ)-(l : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hdelta
    rw [hz, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg ht]
    linarith

theorem closedLen_estimate (a b : ℝ) (hab : a ≤ b) :
    |(closedLen a b : ℝ)-(b-a)| ≤ 1 := by
  apply length_estimate ⌈a⌉ (⌊b⌋+1) (b-a) (sub_nonneg.mpr hab)
  · push_cast
    linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
  · push_cast
    linarith [Int.floor_le b, Int.le_ceil a]

theorem openLen_estimate (a b : ℝ) (hab : a ≤ b) :
    |(openLen a b : ℝ)-(b-a)| ≤ 1 := by
  apply length_estimate (⌊a⌋+1) ⌈b⌉ (b-a) (sub_nonneg.mpr hab)
  · push_cast
    linarith [Int.floor_le a, Int.le_ceil b]
  · push_cast
    linarith [Int.lt_floor_add_one a, Int.ceil_lt_add_one b]

theorem mem_integerBox_endpoints (x h y k : ℤ) (q : ℤ × ℤ) :
    q ∈ integerBox x y (h-x).toNat (k-y).toNat ↔
      x ≤ q.1 ∧ q.1 < h ∧ y ≤ q.2 ∧ q.2 < k := by
  rw [mem_integerBox]
  omega

theorem mem_closedBox (a b c d : ℝ) (q : ℤ × ℤ) :
    q ∈ integerBox (closedLo a) (closedLo c) (closedLen a b) (closedLen c d) ↔
      a ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ b ∧ c ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ d := by
  unfold closedLo closedLen
  rw [mem_integerBox_endpoints]
  have h1 : ⌈a⌉ ≤ q.1 ↔ a ≤ (q.1 : ℝ) := Int.ceil_le
  have h2 : q.1 < ⌊b⌋+1 ↔ (q.1 : ℝ) ≤ b := by
    have hi : q.1 < ⌊b⌋+1 ↔ q.1 ≤ ⌊b⌋ := by omega
    exact hi.trans Int.le_floor
  have h3 : ⌈c⌉ ≤ q.2 ↔ c ≤ (q.2 : ℝ) := Int.ceil_le
  have h4 : q.2 < ⌊d⌋+1 ↔ (q.2 : ℝ) ≤ d := by
    have hi : q.2 < ⌊d⌋+1 ↔ q.2 ≤ ⌊d⌋ := by omega
    exact hi.trans Int.le_floor
  rw [h1,h2,h3,h4]

theorem mem_openBox (a b c d : ℝ) (q : ℤ × ℤ) :
    q ∈ integerBox (openLo a) (openLo c) (openLen a b) (openLen c d) ↔
      a < (q.1 : ℝ) ∧ (q.1 : ℝ) < b ∧ c < (q.2 : ℝ) ∧ (q.2 : ℝ) < d := by
  unfold openLo openLen
  rw [mem_integerBox_endpoints]
  have h1 : ⌊a⌋+1 ≤ q.1 ↔ a < (q.1 : ℝ) := by
    have hi : ⌊a⌋+1 ≤ q.1 ↔ ⌊a⌋ < q.1 := by omega
    exact hi.trans Int.floor_lt
  have h2 : q.1 < ⌈b⌉ ↔ (q.1 : ℝ) < b := Int.lt_ceil
  have h3 : ⌊c⌋+1 ≤ q.2 ↔ c < (q.2 : ℝ) := by
    have hi : ⌊c⌋+1 ≤ q.2 ↔ ⌊c⌋ < q.2 := by omega
    exact hi.trans Int.floor_lt
  have h4 : q.2 < ⌈d⌉ ↔ (q.2 : ℝ) < d := Int.lt_ceil
  rw [h1,h2,h3,h4]

end RootcountFiber441

-- FiberSandwich441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

def pairFiber (B : ℝ) (u S : ℕ) [NeZero S] (g0 : SL S) (I2 I3 : Set ℝ) : Set (ℤ × ℤ) :=
  {q | 0 ≤ q.1 ∧ q.1 < (u : ℤ) ∧ 1 ≤ q.2 ∧ (q.2 : ℝ)/B ∈ I2 ∧
    (q.1 : ℝ)/(u : ℝ) ∈ I3 ∧ ((q.1 : ZMod (u*S)),(q.2 : ZMod (u*S))) ∈
      ruModPairs u S (cLift g0) (vLift g0) (dLift g0)}

noncomputable def fiberPairEquiv (hb : RuBridge) (hn : Rootcount.Na)
    (B : ℝ) (u S : ℕ) [NeZero S] [NeZero (u*S)]
    (hu : 1 ≤ u) (hS : Squarefree S) (g0 : SL S) (hres : (u : ZMod S)=g0 0 0)
    (I2 I3 : Set ℝ) : fiber B u S g0 I2 I3 ≃ pairFiber B u S g0 I2 I3 where
  toFun q := ⟨(q.val.1,q.val.2.1), by
    have h := (fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 q.val.1 q.val.2.1 q.val.2.2).mp q.property
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩⟩
  invFun q := by
    refine ⟨(q.val.1,q.val.2,(1+q.val.1*q.val.2)/(u : ℤ)), ?_⟩
    apply (fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 _ _ _).mpr
    exact ⟨q.property.1,q.property.2.1,q.property.2.2.1,q.property.2.2.2.1,
      q.property.2.2.2.2.1,q.property.2.2.2.2.2,rfl⟩
  left_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    exact ((fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 _ _ _).mp q.property).2.2.2.2.2.2.symm
  right_inv q := by apply Subtype.ext; rfl

theorem pairFiber_sandwich
    (B : ℝ) (hB : 2 ≤ B) (u S : ℕ) [NeZero S] (hu : 1 ≤ u) (g0 : SL S)
    (a2 b2 a3 b3 : ℝ) (ha2 : 1 ≤ a2) (hb2 : b2 ≤ 16)
    (ha3 : 0 ≤ a3) (hb3 : b3 ≤ 1) (I2 I3 : Set ℝ)
    (hI2 : Between a2 b2 I2) (hI3 : Between a3 b3 I3) :
    let R := ruModPairs u S (cLift g0) (vLift g0) (dLift g0)
    (residueBox R (openLo ((u : ℝ)*a3)) (openLo (B*a2))
      (openLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (openLen (B*a2) (B*b2)) : Set (ℤ × ℤ)) ⊆
      pairFiber B u S g0 I2 I3 ∧
    pairFiber B u S g0 I2 I3 ⊆
      (residueBox R (closedLo ((u : ℝ)*a3)) (closedLo (B*a2))
        (closedLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (closedLen (B*a2) (B*b2)) : Set (ℤ × ℤ)) := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hu
  have hBR : 0 < B := by linarith
  constructor
  · intro q hq
    obtain ⟨hbox,hR⟩ := Finset.mem_filter.mp hq
    obtain ⟨hc1,hc2,hv1,hv2⟩ := (mem_openBox _ _ _ _ q).mp hbox
    have hI3' : (q.1 : ℝ)/(u : ℝ) ∈ Set.Ioo a3 b3 :=
      ⟨(lt_div_iff₀ huR).mpr (by nlinarith), (div_lt_iff₀ huR).mpr (by nlinarith)⟩
    have hI2' : (q.2 : ℝ)/B ∈ Set.Ioo a2 b2 :=
      ⟨(lt_div_iff₀ hBR).mpr (by nlinarith), (div_lt_iff₀ hBR).mpr (by nlinarith)⟩
    have hc0 : 0 ≤ q.1 := by
      have : 0 ≤ (q.1 : ℝ) := by nlinarith
      exact_mod_cast this
    have hcu : q.1 < (u : ℤ) := by
      have : (q.1 : ℝ) < (u : ℝ) := by nlinarith
      exact_mod_cast this
    have hv0 : 1 ≤ q.2 := by
      have : (1 : ℝ) ≤ (q.2 : ℝ) := by nlinarith
      exact_mod_cast this
    exact ⟨hc0,hcu,hv0,hI2.1 hI2',hI3.1 hI3',hR⟩
  · intro q hq
    obtain ⟨hc0,hcu,hv1,h2,h3,hR⟩ := hq
    have hc := hI3.2 h3
    have hv := hI2.2 h2
    apply Finset.mem_filter.mpr
    refine ⟨(mem_closedBox _ _ _ _ q).mpr ?_,hR⟩
    refine ⟨?_,?_,?_,?_⟩
    · have h := (le_div_iff₀ huR).mp hc.1
      nlinarith
    · have h := (div_le_iff₀ huR).mp hc.2
      nlinarith
    · have h := (le_div_iff₀ hBR).mp hv.1
      nlinarith
    · have h := (div_le_iff₀ hBR).mp hv.2
      nlinarith

theorem natCard_sandwich {α : Type*} (L U : Finset α) (F : Set α)
    (hl : (L : Set α) ⊆ F) (hu : F ⊆ (U : Set α)) :
    F.Finite ∧ L.card ≤ Nat.card F ∧ Nat.card F ≤ U.card := by
  have hF : F.Finite := U.finite_toSet.subset hu
  refine ⟨hF, ?_, ?_⟩
  · simpa using Nat.card_mono hF hl
  · simpa using Nat.card_mono U.finite_toSet hu

theorem primeWeight_le_one (u S : ℕ) : Rootcount.primeWeight u S ≤ 1 := by
  classical
  unfold Rootcount.primeWeight
  apply Finset.prod_le_one₀
  · intro p hp
    have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt.le
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpR)
  · intro p hp
    exact sub_le_self _ (by positivity)

end RootcountFiber441

-- NumericAbsorption441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem grid_discrepancy_real {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ a b : ZMod m, ∀ L1 L2 : ℕ, L1 ≤ m → L2 ≤ m →
      |(cycCount p (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤ E)
    (a b : ZMod m) (L1 L2 : ℕ) :
    |(gridCount p a b L1 L2 : ℝ) -
      (M : ℝ)*((L1 : ℝ)/m)*((L2 : ℝ)/m)| ≤
      ((L1 : ℝ)/m+(L2 : ℝ)/m+1)*E := by
  apply (grid_discrepancy p E hE a b L1 L2).trans
  apply mul_le_mul_of_nonneg_right _ hE0
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have h1 : ((L1/m : ℕ) : ℝ) ≤ (L1 : ℝ)/m := by
    apply (le_div_iff₀ hm).mpr
    exact_mod_cast Nat.div_mul_le_self L1 m
  have h2 : ((L2/m : ℕ) : ℝ) ≤ (L2 : ℝ)/m := by
    apply (le_div_iff₀ hm).mpr
    exact_mod_cast Nat.div_mul_le_self L2 m
  linarith

theorem absorb_rectangle (B u S C M N x y l1 l2 : ℝ)
    (hB : 2 ≤ B) (hu : 1 ≤ u) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hMu : M ≤ u)
    (hx0 : 0 ≤ x) (hxu : x ≤ u) (hy0 : 0 ≤ y) (hyB : y ≤ 15*B)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hL1 : |l1-x| ≤ 1) (hL2 : |l2-y| ≤ 1)
    (hN : |N-M*(l1/(u*S))*(l2/(u*S))| ≤
      (l1/(u*S)+l2/(u*S)+1)*(C*u^(99/100 : ℝ)*S^2)) :
    |N-M*(x/(u*S))*(y/(u*S))| ≤
      (16*(C+1))*(B/u+1)*u^(99/100 : ℝ)*S^2 := by
  have hu0 : 0 < u := by linarith
  have hS0 : 0 < S := by linarith
  have hm0 : 0 < u*S := mul_pos hu0 hS0
  have hmu : u ≤ u*S := by nlinarith
  have hBT : 0 ≤ B/u := by positivity
  have hl1u : l1 ≤ u+1 := by linarith [(abs_le.mp hL1).2]
  have hl2B : l2 ≤ 15*B+1 := by linarith [(abs_le.mp hL2).2]
  have hq1 : l1/(u*S) ≤ 2 := (div_le_iff₀ hm0).mpr (by nlinarith)
  have hq2 : l2/(u*S) ≤ 15*B/u+1 := by
    apply (div_le_iff₀ hm0).mpr
    have ht0 : 0 ≤ 15*B/u+1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hmu ht0
    have heq : (15*B/u+1)*u = 15*B+u := by field_simp <;> ring
    rw [heq] at hm
    linarith
  have hperiod : l1/(u*S)+l2/(u*S)+1 ≤ 16*(B/u+1) := by
    have heq : 15*B/u = 15*(B/u) := by ring
    rw [heq] at hq2
    linarith
  have hcoeff0 : 0 ≤ M/(u*S)^2 := by positivity
  have hcoeff : M/(u*S)^2 ≤ 1/u := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hm0) hu0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hMu) hu0.le,
      mul_nonneg (sub_nonneg.mpr hmu) (by positivity : (0 : ℝ) ≤ u*S+u)]
  have hprod : |l1*l2-x*y| ≤ u+15*B+1 := by
    calc
      _ = |l1*(l2-y)+y*(l1-x)| := by congr 1; ring
      _ ≤ |l1*(l2-y)|+|y*(l1-x)| := abs_add_le _ _
      _ = l1*|l2-y|+y*|l1-x| := by
        simp only [abs_mul, abs_of_nonneg hl1, abs_of_nonneg hy0]
      _ ≤ l1*1+y*1 := add_le_add
        (mul_le_mul_of_nonneg_left hL2 hl1) (mul_le_mul_of_nonneg_left hL1 hy0)
      _ ≤ u+15*B+1 := by linarith
  have hboundary : |M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S))| ≤
      16*(B/u+1) := by
    have heq : M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S)) =
        (M/(u*S)^2)*(l1*l2-x*y) := by ring
    rw [heq,abs_mul,abs_of_nonneg hcoeff0]
    calc
      _ ≤ (1/u)*(u+15*B+1) := mul_le_mul hcoeff hprod (abs_nonneg _) (by positivity)
      _ = (u+15*B+1)/u := by ring
      _ ≤ (16*B+16*u)/u := (div_le_div_iff_of_pos_right hu0).mpr (by linarith)
      _ = 16*(B/u+1) := by field_simp <;> ring
  have hD : 1 ≤ u^(99/100 : ℝ)*S^2 := by
    have hr := Real.rpow_le_rpow_of_exponent_le hu (show (0 : ℝ) ≤ 99/100 by norm_num)
    rw [Real.rpow_zero] at hr
    have hS2 : 1 ≤ S^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hS2)]
  calc
    _ = |(N-M*(l1/(u*S))*(l2/(u*S)))+
        (M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S)))| := by congr 1; ring
    _ ≤ |N-M*(l1/(u*S))*(l2/(u*S))|+
        |M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S))| := abs_add_le _ _
    _ ≤ (16*(B/u+1))*(C*u^(99/100 : ℝ)*S^2)+16*(B/u+1) :=
      add_le_add (hN.trans (mul_le_mul_of_nonneg_right hperiod (by positivity))) hboundary
    _ ≤ (16*(B/u+1))*(C*u^(99/100 : ℝ)*S^2)+16*(B/u+1)*(u^(99/100 : ℝ)*S^2) :=
      add_le_add le_rfl (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hD
          (show 0 ≤ 16*(B/u+1) by positivity))
    _ = _ := by ring

end RootcountFiber441

-- DirectFiberProof441.lean

namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators

theorem directFiberFromCounting : (RootcountCPlan.RuBridge → RootcountCPlan.CanonicalRu → Rootcount.Na → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.FullRuBounds → RootcountCPlan.WeightedCyclicCounting → RootcountCPlan.LogAbsorption → RootcountCPlan.FiberEstimate) := by
  intro hb hc hn ht hf hw hl
  obtain ⟨C,hC,hcyc⟩ := cyclic_discrepancy_relaxed hc hf hw ht hl
  refine ⟨16*(C+1),by positivity,?_⟩
  intro B hB u S hu hS g0 hres a2 b2 a3 b3 ha2 hab2 hb2 ha3 hab3 hb3 I2 I3 hI2 hI3 hI3unit
  letI : NeZero S := ⟨hS.ne_zero⟩
  letI : NeZero (u*S) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hu)) hS.ne_zero⟩
  have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  have huR : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have hSR : 1 ≤ (S : ℝ) := by exact_mod_cast hS1
  have hu0 : 0 < (u : ℝ) := by linarith
  have hS0 : 0 < (S : ℝ) := by linarith
  have hB0 : 0 < B := by linarith
  let R := ruModPairs u S (cLift g0) (vLift g0) (dLift g0)
  let P := pairFiber B u S g0 I2 I3
  let x : ℝ := (u : ℝ)*(b3-a3)
  let y : ℝ := B*(b2-a2)
  let E : ℝ := C*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2
  let T : ℝ := B*(b2-a2)*(b3-a3)/(S : ℝ)^2*Rootcount.primeWeight u S
  let Z : ℝ := (16*(C+1))*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2
  have hdet := lifted_compatibility u g0 hres
  have hcard : (R.card : ℝ) = (u : ℝ)*Rootcount.primeWeight u S := by
    change ((ruModPairs u S (cLift g0) (vLift g0) (dLift g0)).card : ℝ) = _
    rw [(hc u S hu hS1 (cLift g0) (vLift g0) (dLift g0)).2.1,
      (hc u S hu hS1 (cLift g0) (vLift g0) (dLift g0)).1]
    exact (hn.1 u S hu hS (u : ℤ) (cLift g0) (vLift g0) (dLift g0)
      (Int.ModEq.refl _) hdet).2
  have hMu : (R.card : ℝ) ≤ (u : ℝ) := by
    rw [hcard]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (primeWeight_le_one u S) hu0.le
  have htarget : (R.card : ℝ)*(x/((u : ℝ)*(S : ℝ)))*(y/((u : ℝ)*(S : ℝ))) = T := by
    rw [hcard]
    dsimp [x,y,T]
    field_simp
    <;> ring
  have hx0 : 0 ≤ x := mul_nonneg hu0.le (sub_nonneg.mpr hab3)
  have hxu : x ≤ (u : ℝ) := by dsimp [x]; nlinarith
  have hy0 : 0 ≤ y := mul_nonneg hB0.le (sub_nonneg.mpr hab2)
  have hyB : y ≤ 15*B := by dsimp [y]; nlinarith
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hshort : ∀ a b : ZMod (u*S), ∀ L1 L2 : ℕ, L1 ≤ u*S → L2 ≤ u*S →
      |(cycCount (enumResidues R) (cycInterval a L1) (cycInterval b L2) : ℝ) -
        (R.card : ℝ)*((L1 : ℝ)/(u*S : ℕ))*((L2 : ℝ)/(u*S : ℕ))| ≤ E := by
    intro a b L1 L2 hL1 hL2
    exact hcyc u S hu hS (cLift g0) (vLift g0) (dLift g0) hdet a b L1 L2 hL1 hL2
  have hrect : ∀ (z w : ℤ) (L1 L2 : ℕ), |(L1 : ℝ)-x| ≤ 1 → |(L2 : ℝ)-y| ≤ 1 →
      |((residueBox R z w L1 L2).card : ℝ)-T| ≤ Z := by
    intro z w L1 L2 hL1 hL2
    have hgrid := grid_discrepancy_real (enumResidues R) E hE0 hshort
      (z : ZMod (u*S)) (w : ZMod (u*S)) L1 L2
    have hgrid' : |((residueBox R z w L1 L2).card : ℝ) -
        (R.card : ℝ)*((L1 : ℝ)/((u : ℝ)*(S : ℝ)))*((L2 : ℝ)/((u : ℝ)*(S : ℝ)))| ≤
        ((L1 : ℝ)/((u : ℝ)*(S : ℝ))+(L2 : ℝ)/((u : ℝ)*(S : ℝ))+1)*
          (C*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) := by
      rw [residueBox_card]
      simpa only [Nat.cast_mul, E] using hgrid
    have h := absorb_rectangle B (u : ℝ) (S : ℝ) C (R.card : ℝ)
      ((residueBox R z w L1 L2).card : ℝ) x y (L1 : ℝ) (L2 : ℝ)
      hB huR hSR hC (Nat.cast_nonneg _) hMu hx0 hxu hy0 hyB
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL1 hL2 hgrid'
    rw [htarget] at h
    exact h
  let L := residueBox R (openLo ((u : ℝ)*a3)) (openLo (B*a2))
    (openLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (openLen (B*a2) (B*b2))
  let U := residueBox R (closedLo ((u : ℝ)*a3)) (closedLo (B*a2))
    (closedLen ((u : ℝ)*a3) ((u : ℝ)*b3)) (closedLen (B*a2) (B*b2))
  have hUL := pairFiber_sandwich B hB u S hu g0 a2 b2 a3 b3 ha2 hb2 ha3 hb3 I2 I3 hI2 hI3
  obtain ⟨hP,hPL,hPU⟩ := natCard_sandwich L U P hUL.1 hUL.2
  have hscale3 : (u : ℝ)*a3 ≤ (u : ℝ)*b3 := mul_le_mul_of_nonneg_left hab3 hu0.le
  have hscale2 : B*a2 ≤ B*b2 := mul_le_mul_of_nonneg_left hab2 hB0.le
  have hLo : |(L.card : ℝ)-T| ≤ Z := by
    apply hrect
    · simpa only [x,mul_sub] using openLen_estimate ((u : ℝ)*a3) ((u : ℝ)*b3) hscale3
    · simpa only [y,mul_sub] using openLen_estimate (B*a2) (B*b2) hscale2
  have hHi : |(U.card : ℝ)-T| ≤ Z := by
    apply hrect
    · simpa only [x,mul_sub] using closedLen_estimate ((u : ℝ)*a3) ((u : ℝ)*b3) hscale3
    · simpa only [y,mul_sub] using closedLen_estimate (B*a2) (B*b2) hscale2
  let e := fiberPairEquiv hb hn B u S hu hS g0 hres I2 I3
  have hfin : (fiber B u S g0 I2 I3).Finite := by
    letI := hP.fintype
    letI : Fintype (fiber B u S g0 I2 I3) := Fintype.ofEquiv P e.symm
    exact Set.toFinite _
  refine ⟨hfin,?_⟩
  have hnat : Nat.card (fiber B u S g0 I2 I3) = Nat.card P := Nat.card_congr e
  change |(Nat.card (fiber B u S g0 I2 I3) : ℝ)-T| ≤ Z
  rw [hnat]
  have hPLR : (L.card : ℝ) ≤ (Nat.card P : ℝ) := by exact_mod_cast hPL
  have hPUR : (Nat.card P : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hPU
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp hLo).1]
  · linarith [(abs_le.mp hHi).2]

end RootcountFiber441

end CopiedN72Proof441

section CopiedRCAssembleFiberEstimate
namespace RootcountCAssembly
open RootcountCPlan
theorem fiber_of (h1 : RuBridge) (h2 : CanonicalRu) (h3 : Rootcount.Na)
    (h4 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (h5 : FullRuBounds) (h6 : WeightedCyclicCounting)
    (h7 : LogAbsorption) (h8 : (RootcountCPlan.RuBridge → RootcountCPlan.CanonicalRu → Rootcount.Na → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.FullRuBounds → RootcountCPlan.WeightedCyclicCounting → RootcountCPlan.LogAbsorption → RootcountCPlan.FiberEstimate)) : FiberEstimate :=
  h8 h1 h2 h3 h4 h5 h6 h7
end RootcountCAssembly

end CopiedRCAssembleFiberEstimate

section CopiedSumFiberErrorsProof454

/-! unit : proof of n74 `(∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2)`.
For u ∈ T we have 2 ≤ A ≤ u ≤ 16A ≤ 16B, so u > 0 and
 (B/u + 1) * u^(99/100) = (B + u) * (u^(99/100) / u) ≤ 17B * (A^(99/100) / A),
because u^(99/100) * A ≤ A^(99/100) * u (write u = (u/A)*A and use (u/A)^(99/100) ≤ u/A
for u/A ≥ 1). T ⊆ Icc ⌈A⌉₊ ⌊16A⌋₊ gives #T ≤ 15A + 1. Hence the sum is at most
 (15A + 1) * 17 * C*B*A^(99/100)*S^2 / A = 17*(15 + 1/A) * C*B*A^(99/100)*S^2,
and 17*(15 + 1/A) ≤ 263.5 ≤ 300 for A ≥ 2. -/

namespace RootcountCPlan

open scoped BigOperators

/-- For `0 < A ≤ u`: `u^(99/100) * A ≤ A^(99/100) * u`. -/
theorem rpow99_mul_le (A u : ℝ) (hA : 0 < A) (hAu : A ≤ u) :
    u ^ (99/100 : ℝ) * A ≤ A ^ (99/100 : ℝ) * u := by
  have hr : 1 ≤ u / A := by rw [le_div_iff₀ hA]; linarith
  have h1 : (u / A) ^ (99/100 : ℝ) ≤ u / A := by
    calc (u / A) ^ (99/100 : ℝ) ≤ (u / A) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      _ = u / A := Real.rpow_one _
  have h2 : u ^ (99/100 : ℝ) = (u / A) ^ (99/100 : ℝ) * A ^ (99/100 : ℝ) := by
    rw [← Real.mul_rpow (by linarith) hA.le, div_mul_cancel₀ u hA.ne']
  have hApos : 0 < A ^ (99/100 : ℝ) := Real.rpow_pos_of_pos hA _
  rw [h2]
  calc (u / A) ^ (99/100 : ℝ) * A ^ (99/100 : ℝ) * A
      ≤ (u / A) * A ^ (99/100 : ℝ) * A := by
        apply mul_le_mul_of_nonneg_right _ hA.le
        exact mul_le_mul_of_nonneg_right h1 hApos.le
    _ = A ^ (99/100 : ℝ) * u := by field_simp

theorem sumFiberErrors_proof : (∀ A B C : ℝ, 2 ≤ A → A ≤ B → 0 ≤ C → ∀ S : ℕ, ∀ T : Finset ℕ, (∀ u ∈ T, A ≤ (u : ℝ) ∧ (u : ℝ) ≤ 16*A) → (∑ u ∈ T, C*(B/(u : ℝ)+1)*(u : ℝ)^(99/100 : ℝ)*(S : ℝ)^2) ≤ 300*C*B*A^(99/100 : ℝ)*(S : ℝ)^2) := by
  intro A B C hA hAB hC S T hT
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have ha0 : 0 < A ^ (99/100 : ℝ) := Real.rpow_pos_of_pos hA0 _
  have hS2 : 0 ≤ (S : ℝ) ^ 2 := by positivity
  -- the per-term bound
  have hterm : ∀ u ∈ T, C * (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) * (S : ℝ) ^ 2 ≤
      17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := by
    intro u hu
    obtain ⟨h1, h2⟩ := hT u hu
    have hu0 : (0 : ℝ) < u := by linarith
    have key := rpow99_mul_le A u hA0 h1
    have e1 : (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) =
        (B + u) * ((u : ℝ) ^ (99/100 : ℝ) / u) := by
      field_simp
    have e2 : (u : ℝ) ^ (99/100 : ℝ) / u ≤ A ^ (99/100 : ℝ) / A := by
      rw [div_le_div_iff₀ hu0 hA0]; linarith [key]
    have e3 : B + u ≤ 17 * B := by linarith
    have e4 : 0 ≤ (u : ℝ) ^ (99/100 : ℝ) / u := by positivity
    have e5 : (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) ≤ 17 * B * (A ^ (99/100 : ℝ) / A) := by
      rw [e1]
      exact mul_le_mul e3 e2 e4 (by linarith)
    calc C * (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) * (S : ℝ) ^ 2
        = C * ((B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ)) * (S : ℝ) ^ 2 := by ring
      _ ≤ C * (17 * B * (A ^ (99/100 : ℝ) / A)) * (S : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hS2
        exact mul_le_mul_of_nonneg_left e5 hC
      _ = 17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := by ring
  -- the cardinality bound #T ≤ 15A + 1
  have hcard : (T.card : ℝ) ≤ 15 * A + 1 := by
    have hsub : T ⊆ Finset.Icc ⌈A⌉₊ ⌊16 * A⌋₊ := by
      intro u hu
      obtain ⟨h1, h2⟩ := hT u hu
      rw [Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have hm : ((⌊16 * A⌋₊ : ℕ) : ℝ) ≤ 16 * A := Nat.floor_le (by linarith)
    have hk : A ≤ ((⌈A⌉₊ : ℕ) : ℝ) := Nat.le_ceil A
    have h2 : T.card + ⌈A⌉₊ ≤ ⌊16 * A⌋₊ + 1 ∨ T.card = 0 := by omega
    rcases h2 with h2 | h2
    · have h3 : ((T.card + ⌈A⌉₊ : ℕ) : ℝ) ≤ ((⌊16 * A⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    · rw [h2]; push_cast; linarith
  -- assemble
  have hM : 0 ≤ 17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := by
    have : 0 ≤ A ^ (99/100 : ℝ) / A := div_nonneg ha0.le hA0.le
    have hCB : 0 ≤ C * B := mul_nonneg hC hB0.le
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 17) hCB) this) hS2
    simpa [mul_assoc] using this
  have hK : 0 ≤ C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hB0.le) ha0.le) hS2
  calc (∑ u ∈ T, C * (B / (u : ℝ) + 1) * (u : ℝ) ^ (99/100 : ℝ) * (S : ℝ) ^ 2)
      ≤ ∑ u ∈ T, 17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (T.card : ℝ) * (17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (15 * A + 1) * (17 * C * B * (A ^ (99/100 : ℝ) / A) * (S : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard hM
    _ = (17 * (15 * A + 1) / A) * (C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2) := by
        field_simp
    _ ≤ 300 * (C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hK
        rw [div_le_iff₀ hA0]; linarith
    _ = 300 * C * B * A ^ (99/100 : ℝ) * (S : ℝ) ^ 2 := by ring

end RootcountCPlan

end CopiedSumFiberErrorsProof454

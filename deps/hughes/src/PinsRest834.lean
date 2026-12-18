import PinsEasy828

/-!
# Proof of the pins n16 (`ArcsFold.MajFoldPins.Pins`, MajFoldPins.lean, sha256 79eb5a3d...), unit

Items 1, 2, 3, 4, 7 are n18's `PinsEasy828.lean` (namespace `ArcsFold.MajFoldPinsProbe828`), imported unchanged.
This file proves the other nine items in a fresh namespace and assembles `Pins`:
items 10, 11, 12 (`M1nuNu`, `M1nuFull`, `M1nuMeas`), 8, 9 (`QMajValue`, `QMajFixture`), 6 (`CharExp5`) and
5, 13, 14 (`S0Values`, `S0More`, `S0Unique20`).
-/

namespace ArcsFold.MajFoldPinsProof834

section M1
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.MajFoldPins

theorem dZ_sub_int (x : ℝ) (h : ℤ) : dZ (x - h) = dZ x := by
  unfold dZ
  rw [round_sub_intCast]
  congr 1
  push_cast
  ring

theorem mem_M1_one_zero (Y θ : ℝ) : θ ∈ M1 1 0 Y ↔ 0 ≤ θ ∧ θ < 1 ∧ dZ θ ≤ 2 / Y := by
  simp only [M1, Set.mem_ofPred_eq, Real.rpow_zero, mul_one]
  constructor
  · rintro ⟨h0, h1, kk, h, hk1, hk2, _, hd⟩
    have hkk : kk = 1 := by
      have h' : kk ≤ 1 := by exact_mod_cast hk2
      omega
    subst hkk
    refine ⟨h0, h1, ?_⟩
    simpa only [Nat.cast_one, div_one, dZ_sub_int] using hd
  · rintro ⟨h0, h1, hd⟩
    refine ⟨h0, h1, 1, 0, le_refl 1, by simp, by decide, ?_⟩
    simpa using hd

theorem dZ_neg_small (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : dZ (-θ) = θ := by
  unfold dZ
  have hr : round (-θ) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hr]
  simp [abs_of_nonneg h0]

theorem dZ_neg_big (θ : ℝ) (h0 : 1 / 2 < θ) (h1 : θ < 1) : dZ (-θ) = 1 - θ := by
  unfold dZ
  have hr : round (-θ) = -1 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [hr]
  push_cast
  rw [abs_of_nonneg (by linarith)]
  ring

theorem m1nuNu : M1nuNu := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hm⟩
    rw [mem_M1_one_zero] at hm
    obtain ⟨_, _, hd⟩ := hm
    have hf : Int.fract (-((1 : ℤ) : ℝ) * (1 / 2 : ℝ)) = 1 / 2 := by
      rw [Int.fract_eq_iff]
      exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
    rw [hf] at hd
    have hr : round (1 / 2 : ℝ) = 1 := by
      rw [round_eq]
      norm_num
    unfold dZ at hd
    rw [hr] at hd
    norm_num [abs_of_neg] at hd
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hf : Int.fract (-((2 : ℤ) : ℝ) * (1 / 2 : ℝ)) = 0 := by
      rw [Int.fract_eq_iff]
      exact ⟨le_refl 0, by norm_num, -1, by norm_num⟩
    rw [hf, mem_M1_one_zero]
    refine ⟨le_refl 0, by norm_num, ?_⟩
    simp only [dZ, round_zero, Int.cast_zero, sub_zero, abs_zero]
    norm_num

theorem m1nu_full (ν : ℤ) : M1nu 1 0 1 ν = Set.Ico (0 : ℝ) 1 := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, Set.mem_Ico, mem_M1_one_zero]
  constructor
  · rintro ⟨h0, h1, _⟩
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, h1, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
    calc dZ (Int.fract (-(ν : ℝ) * θ)) ≤ 1 / 2 := abs_sub_round _
      _ ≤ 2 / 1 := by norm_num

theorem cmpNu_full (ν n : ℤ) : cmpNu 1 0 1 ν n = if n = 0 then 1 else 0 := by
  unfold cmpNu
  rw [m1nu_full, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hn
  · subst hn
    simp
  · have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
    have he : ∀ θ : ℝ, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * θ) := by
      intro θ
      congr 1
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * ↑Real.pi * Complex.I * ↑n * ((1 : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast
        ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h1]
    simp

theorem m1nuFull : M1nuFull := by
  intro ν
  refine ⟨m1nu_full ν, ?_, cmpNu_full ν⟩
  rw [m1nu_full, Real.volume_real_Ico_of_le zero_le_one]
  norm_num

theorem m1nu_meas_set : M1nu 1 0 100 1 = Set.Icc (0 : ℝ) (1 / 50) ∪ Set.Ico (49 / 50 : ℝ) 1 := by
  ext θ
  simp only [M1nu, Set.mem_ofPred_eq, mem_M1_one_zero, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
  have hfr : dZ (Int.fract (-((1 : ℤ) : ℝ) * θ)) = dZ (-θ) := by
    rw [← Int.self_sub_floor, dZ_sub_int]
    congr 1
    push_cast
    ring
  rw [hfr]
  constructor
  · rintro ⟨h0, h1, _, _, hd⟩
    by_cases hθ : θ ≤ 1 / 2
    · rw [dZ_neg_small θ h0 hθ] at hd
      left
      constructor <;> linarith
    · rw [not_le] at hθ
      rw [dZ_neg_big θ hθ h1] at hd
      right
      constructor <;> linarith
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨h0, by linarith, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
      rw [dZ_neg_small θ h0 (by linarith)]
      linarith
    · refine ⟨by linarith, h1, Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
      rw [dZ_neg_big θ (by linarith) h1]
      linarith

theorem m1nuMeas : M1nuMeas := by
  refine ⟨m1nu_meas_set, ?_⟩
  have hd : Disjoint (Set.Icc (0 : ℝ) (1 / 50)) (Set.Ico (49 / 50 : ℝ) 1) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hy, _⟩
    linarith
  rw [m1nu_meas_set, MeasureTheory.measureReal_union hd measurableSet_Ico
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),
    Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Ico_of_le (by norm_num)]
  norm_num

end M1

section Q
open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.EngineHead
  ArcsFold.MajFoldPins

theorem qMajFixture : QMajFixture := by
  refine ⟨?_, ?_⟩
  · let Zz : PositionSet (0 : ℝ) :=
      { points := {_root_.Count.e1}
        primitive := by
          intro z hz
          rw [Finset.mem_singleton] at hz
          subst hz
          show Int.gcd 1 0 = 1
          rfl
        root_mem := Finset.mem_singleton_self _
        ratio_bounds := by
          intro z hz z' hz'
          rw [Finset.mem_singleton] at hz hz'
          subst hz hz'
          norm_num [_root_.Count.tau, _root_.Count.e1] }
    let W : CompanionChoice Zz :=
      { w := fun _ => (0, 1)
        det_one := by
          rintro ⟨z, hz⟩
          change z ∈ ({_root_.Count.e1} : Finset Vec) at hz
          rw [Finset.mem_singleton] at hz
          subst hz
          show (1 : ℤ) * 1 - 0 * 0 = 1
          rfl }
    exact ⟨⟨1, 0, fun _ => {3, 5}, fun _ => 0, 0, Zz, W⟩, rfl, fun _ => rfl⟩
  · exact ⟨⟨1, 0, fun y => y, fun u => if u = 2 then 1 else 0, fun _ => 0⟩, rfl, rfl, rfl⟩

theorem qMajValue : QMajValue := by
  intro X k hK hband hY hη hψ
  obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
  obtain ⟨Y, d0, η, ψ1, cmp⟩ := k
  dsimp only at hK hband hY hη hψ
  subst hK hY hη hψ
  have hb : band = fun _ => {3, 5} := funext hband
  subst hb
  set X : Data := ⟨1, J, fun _ => {3, 5}, w, ρ, Zz, W⟩ with hX
  set kk : Kern := ⟨1, d0, fun y => y, fun u => if u = 2 then 1 else 0, cmp⟩ with hkk
  have hP : ∀ i, P X i = {3, 5} := by
    intro i
    simp [P, X, Finset.filter_insert, Finset.filter_singleton, Nat.prime_three, Nat.prime_five]
  have h3 : (3 : ℕ) ∈ P X 0 := by rw [hP]; simp
  have h5 : (5 : ℕ) ∈ P X 0 := by rw [hP]; simp
  let a3 : Tup X := fun _ => ⟨3, h3⟩
  let a5 : Tup X := fun _ => ⟨5, h5⟩
  have huniv : (Finset.univ : Finset (Tup X)) = {a3, a5} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have key : ∀ p : ℕ, p ∈ P X 0 → p = 3 ∨ p = 5 := by
      intro p hp
      rw [hP] at hp
      simpa using hp
    rcases key _ (a 0).2 with ha | ha
    · left
      funext i
      fin_cases i
      exact Subtype.ext ha
    · right
      funext i
      fin_cases i
      exact Subtype.ext ha
  have hne : a3 ≠ a5 := by
    intro h
    have := congrArg (fun a : Tup X => (a 0).1) h
    simp [a3, a5] at this
  have hav3 : aval a3 = 3 := by simp [aval, a3]
  have hav5 : aval a5 = 5 := by simp [aval, a5]
  have hVb : (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) = 64 / 225 := by
    show (∏ i : Fin 1, Vb X i ^ 2 : ℝ) = 64 / 225
    rw [Fin.prod_univ_one]
    simp only [Vb, hP]
    rw [Finset.sum_pair (by norm_num)]
    norm_num
  have hH : ∀ (t : ℤ) (a b : ℕ), Hnu kk 1 0 1 t a b = if t = -2 ∧ t = (a : ℤ) - b then 1 else 0 := by
    intro t a b
    simp only [Hnu, kk, cmpNu_full]
    simp only [div_one, Int.cast_one]
    by_cases h1 : t = -2
    · have c1 : -((t : ℝ)) = 2 := by rw [h1]; norm_num
      rw [if_pos c1]
      by_cases h2 : t = (a : ℤ) - b
      · have c2 : t - 1 * ((a : ℤ) - b) = 0 := by rw [← h2]; ring
        rw [if_pos c2, if_pos ⟨h1, h2⟩]
        simp
      · have c2 : ¬ (t - 1 * ((a : ℤ) - b) = 0) := by
          intro h
          apply h2
          linarith
        rw [if_neg c2, if_neg (fun h => h2 h.2)]
        simp
    · have c1 : ¬ (-((t : ℝ)) = 2) := by
        intro h
        apply h1
        exact_mod_cast (by linarith : (t : ℝ) = -2)
      rw [if_neg c1, if_neg (show ¬ (t = -2 ∧ t = (a : ℤ) - b) from fun h => h1 h.1)]
      simp
  have hfl4 : ⌊(2 : ℝ) * 2⌋ = 4 := by norm_num
  have hfl1 : ⌊(2 : ℝ) * (1 / 2)⌋ = 1 := by norm_num
  have hIcc4 : Finset.Icc (1 : ℤ) 4 = {1, 2, 3, 4} := by decide
  have hsig3 : sig (fun p : ℕ => if p = 3 then Complex.I else 1) 3 = Complex.I := by
    simp [sig, Nat.prime_three.primeFactors]
  have hsig5 : sig (fun p : ℕ => if p = 3 then Complex.I else 1) 5 = 1 := by
    simp [sig, Nat.prime_five.primeFactors]
  unfold QMaj
  rw [hVb, huniv, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [hav3, hav5, hsig3, hsig5, hH, hfl4, hfl1, hIcc4, Finset.Icc_self]
  simp only [kk]
  norm_num
  linear_combination (-3375 / 64 : ℂ) * Complex.I_sq

end Q

section Char
open ArcsFold.MajFoldPins

theorem totient5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)

theorem sum_units_exp :
    ∑ v : (ZMod 5)ˣ, Complex.exp (2 * Real.pi * Complex.I * (((v : ZMod 5).val : ℂ) / 5)) = -1 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 5) with hζ
  have hprim : IsPrimitiveRoot ζ 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hgeom : ∑ i ∈ Finset.range 5, ζ ^ i = 0 := hprim.geom_sum_eq_zero (by norm_num)
  have hpow : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) / 5)) = ζ ^ n := by
    intro n
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have himg : (Finset.univ : Finset (ZMod 5)ˣ).image (fun v : (ZMod 5)ˣ => ((v : ZMod 5).val)) = {1, 2, 3, 4} := by
    decide
  rw [← Finset.sum_image (f := fun n => ζ ^ n) (g := fun v : (ZMod 5)ˣ => ((v : ZMod 5).val))]
  · rw [himg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hgeom
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    linear_combination hgeom
  · intro x _ y _ h
    exact Units.ext (ZMod.val_injective 5 h)

theorem orth (u v : (ZMod 5)ˣ) :
    ∑ χ : DirichletCharacter ℂ 5, (starRingEnd ℂ) (χ (v : ZMod 5)) * χ (u : ZMod 5) =
      if v = u then 4 else 0 := by
  have h : ∀ χ : DirichletCharacter ℂ 5,
      (starRingEnd ℂ) (χ (v : ZMod 5)) * χ (u : ZMod 5) = χ ((v⁻¹ * u : (ZMod 5)ˣ) : ZMod 5) := by
    intro χ
    rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ← map_mul,
      Units.val_mul]
  simp_rw [h]
  rw [DirichletCharacter.sum_characters_eq]
  simp [Units.val_eq_one, inv_mul_eq_one, totient5, Units.val_inj]

theorem charExp5 : CharExp5 := by
  unfold CharExp5
  intro f c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 5,
      totient5]
  · intro u
    have : ∀ χ : DirichletCharacter ℂ 5, c χ * χ (u : ZMod 5) =
        (1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) *
          ((starRingEnd ℂ) (χ (v : ZMod 5)) * χ (u : ZMod 5)) := by
      intro χ
      simp only [c, mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun χ _ => this χ), ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orth u]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · intro χ
    have hf : ∀ v : (ZMod 5)ˣ, ‖f (v : ZMod 5)‖ = 1 := by
      intro v
      show ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((v : ZMod 5).val : ℂ) / 5))‖ = 1
      have harg : (2 * ↑Real.pi * Complex.I * (((v : ZMod 5).val : ℂ) / 5)) =
          ((2 * Real.pi * ((v : ZMod 5).val : ℝ) / 5 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖∑ v : (ZMod 5)ˣ, f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))‖ ≤ 4 := by
      calc _ ≤ ∑ v : (ZMod 5)ˣ, ‖f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))‖ := norm_sum_le _ _
        _ ≤ ∑ v : (ZMod 5)ˣ, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          rw [norm_mul, Complex.norm_conj, hf v, one_mul]
          exact DirichletCharacter.norm_le_one χ _
        _ = 4 := by simp [ZMod.card_units_eq_totient, totient5]
    show ‖(1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) * (starRingEnd ℂ) (χ (v : ZMod 5))‖ ≤ 1
    rw [norm_mul]
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [h4]
    linarith
  · show (1 / 4 : ℂ) * ∑ v : (ZMod 5)ˣ, f (v : ZMod 5) *
        (starRingEnd ℂ) ((1 : DirichletCharacter ℂ 5) (v : ZMod 5)) = -1 / 4
    simp only [MulChar.one_apply_coe, map_one, mul_one]
    rw [show (∑ v : (ZMod 5)ˣ, f (v : ZMod 5)) = -1 from sum_units_exp]
    norm_num

end Char

section S0
open ArcsFold.ArcsMJ ArcsFold.MajFoldPins

theorem pfl20 : Nat.primeFactorsList 20 = [2, 2, 5] := by simp
theorem pfl35 : Nat.primeFactorsList 35 = [5, 7] := by simp
theorem pfl72 : Nat.primeFactorsList 72 = [2, 2, 2, 3, 3] := by simp

theorem pf20 : Nat.primeFactors 20 = {2, 5} := by
  rw [← Nat.toFinset_factors, pfl20]
  decide

theorem pf35 : Nat.primeFactors 35 = {5, 7} := by
  rw [← Nat.toFinset_factors, pfl35]
  decide

theorem pf72 : Nat.primeFactors 72 = {2, 3} := by
  rw [← Nat.toFinset_factors, pfl72]
  decide

theorem fac20_2 : Nat.factorization 20 2 = 2 := by
  rw [← Nat.primeFactorsList_count_eq, pfl20]
  decide

theorem fac72_2 : Nat.factorization 72 2 = 3 := by
  rw [← Nat.primeFactorsList_count_eq, pfl72]
  decide

theorem fac72_3 : Nat.factorization 72 3 = 2 := by
  rw [← Nat.primeFactorsList_count_eq, pfl72]
  decide

theorem s0Values : S0Values := by
  refine ⟨?_, ?_⟩
  · unfold s0Part
    rw [pf20, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton, fac20_2]
    norm_num
  · unfold s0Part
    rw [pf35, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

theorem s0More : S0More := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold s0Part
    rw [pf72, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton, fac72_2,
      fac72_3]
    norm_num
  · unfold s0Part
    simp
  · unfold s0Part
    simp
  · unfold s0Part
    rw [pf20, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  · unfold s0Part
    rw [pf20, Finset.prod_filter, Finset.prod_insert (by decide), Finset.prod_singleton, fac20_2]
    norm_num

theorem s0Unique20 : S0Unique20 := by
  refine ⟨?_, by decide, by decide⟩
  intro s
  constructor
  · rintro ⟨hdvd, hpf, hcop⟩
    have hs : s ∈ Nat.divisors 20 := Nat.mem_divisors.2 ⟨hdvd, by norm_num⟩
    have hd : Nat.divisors 20 = {1, 2, 4, 5, 10, 20} := by decide
    rw [hd] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have h5 : ∀ n : ℕ, 5 ∣ n → n ≠ 0 → 5 ∈ n.primeFactors := fun n h hn =>
      Nat.mem_primeFactors.2 ⟨Nat.prime_five, h, hn⟩
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · rfl
    · exact absurd (hpf 5 (h5 5 (by norm_num) (by norm_num))) (by norm_num)
    · exact absurd (hpf 5 (h5 10 (by norm_num) (by norm_num))) (by norm_num)
    · exact absurd (hpf 5 (h5 20 (by norm_num) (by norm_num))) (by norm_num)
  · rintro rfl
    refine ⟨by norm_num, ?_, by decide⟩
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    have h4 : p ∣ 2 ^ 2 := hp'.2.1
    have h2 : p ∣ 2 := hp'.1.dvd_of_dvd_pow h4
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp'.1 Nat.prime_two).1 h2
    subst hp2
    norm_num

end S0

open ArcsFold.MajFoldPins in
/-- The pins of step 1, all fourteen conjuncts, in the order of `Pins`. -/
theorem pins : Pins := by
  unfold Pins
  exact ⟨ArcsFold.MajFoldPinsProbe828.zeroMem, ArcsFold.MajFoldPinsProbe828.subIco,
    ArcsFold.MajFoldPinsProbe828.hnuDiag, ArcsFold.MajFoldPinsProbe828.qMajZero, s0Values, charExp5,
    ArcsFold.MajFoldPinsProbe828.malPlain, qMajValue, qMajFixture, m1nuNu, m1nuFull, m1nuMeas, s0More,
    s0Unique20⟩

end ArcsFold.MajFoldPinsProof834

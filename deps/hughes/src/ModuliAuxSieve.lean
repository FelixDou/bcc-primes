import ModuliDefs

/-! Local helper lemmas for the sieve step. No frozen plan statement is proved.
The only imported stage definitions are the unchanged ModuliDefs closure. -/

namespace ModuliAuxSieve

open Finset

/-- No squarefree hypothesis is needed. The representative is reduced, even at d=1. -/
theorem exists_residue (a h d : ℕ) (ν : ℤ) (hd : 0 < d)
    (hc : Nat.Coprime d (a * h)) (hν : Int.gcd (d : ℤ) ν = 1) :
    ∃ r : ℕ, r < d ∧ Nat.Coprime r d ∧ ∀ p : ℕ,
      (d : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν ↔ p % d = r % d := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime (a * h) hc.symm
  let v : (ZMod d)ˣ := ZMod.unitOfIsCoprime ν
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hν))
  let t : (ZMod d)ˣ := u⁻¹ * v
  refine ⟨(t : ZMod d).val, ZMod.val_lt _, ZMod.val_coe_unit_coprime t, ?_⟩
  intro p
  have htv : (u : ZMod d) * (t : ZMod d) = (v : ZMod d) := by
    dsimp [t]
    simp [← mul_assoc]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, sub_eq_zero]
  rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  change (a : ZMod d) * p * h = (ν : ZMod d) ↔ (p : ZMod d) = (t : ZMod d)
  have hu : (u : ZMod d) = (a : ZMod d) * h := by simp [u]
  have hv : (v : ZMod d) = (ν : ZMod d) := by simp [v]
  rw [← hv, ← htv]
  constructor
  · intro he
    apply u.isUnit.mul_left_cancel
    simpa [hu, mul_assoc, mul_comm, mul_left_comm] using he
  · intro he
    simp [he, hu, mul_assoc, mul_comm, mul_left_comm]

/-- A divisor of h, other than 1, cannot divide the shifted value. -/
theorem not_dvd_shift_of_dvd_h (a h p q : ℕ) (ν : ℤ)
    (hcop : Nat.Coprime h ν.natAbs) (hqh : q ∣ h) (hq : q ≠ 1) :
    ¬ (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν := by
  intro he
  have ht : (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hqh _)
  have hn : (q : ℤ) ∣ ν := by
    have := dvd_sub ht he
    simpa only [sub_sub_cancel] using this
  have hqone : q ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hqh (Int.natCast_dvd.mp hn)
  exact hq (Nat.dvd_one.mp hqone)

/-- At a prime dividing nu, the two nondivisibility assumptions are essential. -/
theorem not_dvd_shift_of_dvd_nu (a h p q : ℕ) (ν : ℤ) (hq : q.Prime)
    (hqn : (q : ℤ) ∣ ν) (hqh : ¬ q ∣ h) (hqp : ¬ q ∣ a * p) :
    ¬ (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν := by
  intro he
  have ht : (q : ℤ) ∣ ((a * p * h : ℕ) : ℤ) := by
    have := dvd_add he hqn
    simpa only [sub_add_cancel] using this
  exact (hq.dvd_mul.mp (Int.natCast_dvd_natCast.mp ht)).elim hqp hqh

/-- Nonnegative support suffices; strict positivity is unnecessary. -/
theorem shifted_toNat_injOn (P : Finset ℕ) (a h : ℕ) (ν : ℤ)
    (hah : 0 < a * h)
    (hpos : ∀ p ∈ P, 0 ≤ ((a * p * h : ℕ) : ℤ) - ν) :
    Set.InjOn (fun p : ℕ => (((a * p * h : ℕ) : ℤ) - ν).toNat) (↑P : Set ℕ) := by
  intro p hp q hq he
  have hz := congrArg (fun n : ℕ => (n : ℤ)) he
  rw [Int.toNat_of_nonneg (hpos p hp), Int.toNat_of_nonneg (hpos q hq)] at hz
  have heq : ((a * p * h : ℕ) : ℤ) = ((a * q * h : ℕ) : ℤ) := by omega
  have hn : a * p * h = a * q * h := by exact_mod_cast heq
  apply Nat.eq_of_mul_eq_mul_left hah
  simpa [mul_assoc, mul_comm, mul_left_comm] using hn

theorem dvd_toNat_iff (d : ℕ) (m : ℤ) (hm : 0 ≤ m) :
    d ∣ m.toNat ↔ (d : ℤ) ∣ m := by
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hm]

/-- The weight on an image is the sum of the weights of its preimages.
This identity does not need injectivity. -/
theorem Ad_image_fiber (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (d : ℕ) :
    FundLemma.Ad (P.image f) (fun n => ∑ p ∈ P, if f p = n then w p else 0) d =
      ∑ p ∈ P.filter (fun p => d ∣ f p), w p := by
  classical
  unfold FundLemma.Ad
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · exact fun hp => ⟨hp.1, Finset.mem_image_of_mem f hp.1, hp.2⟩
  · intros; rfl

theorem S_image_fiber (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) (z : ℝ) :
    FundLemma.S (P.image f) (fun n => ∑ p ∈ P, if f p = n then w p else 0) z =
      ∑ p ∈ P.filter (fun p => ∀ q ∈ FundLemma.primesLT z, ¬ q ∣ f p), w p := by
  classical
  unfold FundLemma.S
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · exact fun hp => ⟨hp.1, Finset.mem_image_of_mem f hp.1, hp.2⟩
  · intros; rfl

theorem Ad_one_image_fiber (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ) :
    FundLemma.Ad (P.image f) (fun n => ∑ p ∈ P, if f p = n then w p else 0) 1 =
      ∑ p ∈ P, w p := by
  rw [Ad_image_fiber]
  simp

theorem fiberWeight_nonneg (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (n : ℕ) :
    0 ≤ ∑ p ∈ P, if f p = n then w p else 0 := by
  classical
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact hw p hp
  · exact le_rfl

theorem fiberWeight_eq_of_injOn (P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (hf : Set.InjOn f (↑P : Set ℕ)) (p : ℕ) (hp : p ∈ P) :
    (∑ q ∈ P, if f q = f p then w q else 0) = w p := by
  classical
  rw [Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    simp only [ite_eq_right (fun he => hqp (hf hq hp he))]
  · exact fun hn => (hn hp).elim

theorem Ad_shift_eq_residue_sum (P : Finset ℕ) (a h d r : ℕ) (ν : ℤ)
    (hpos : ∀ p ∈ P, 0 ≤ ((a * p * h : ℕ) : ℤ) - ν)
    (hr : ∀ p : ℕ, (d : ℤ) ∣ ((a * p * h : ℕ) : ℤ) - ν ↔ p % d = r % d) :
    FundLemma.Ad
      (P.image fun p => (((a * p * h : ℕ) : ℤ) - ν).toNat)
      (fun n => ∑ p ∈ P,
        if (((a * p * h : ℕ) : ℤ) - ν).toNat = n then Real.log (p : ℝ) else 0) d =
      ∑ p ∈ P.filter (fun p => p % d = r % d), Real.log (p : ℝ) := by
  rw [Ad_image_fiber]
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro p hp
    exact (dvd_toNat_iff d _ (hpos p hp)).trans (hr p)
  · intros; rfl

/-- The interval has a strict lower endpoint and an included upper endpoint. -/
noncomputable def intervalPrimes (y1 y2 : ℝ) : Finset ℕ :=
  (Icc 1 ⌊y2⌋₊).filter (fun p : ℕ => p.Prime ∧ y1 < (p : ℝ))

theorem mem_intervalPrimes (y1 y2 : ℝ) (hy2 : 0 ≤ y2) (p : ℕ) :
    p ∈ intervalPrimes y1 y2 ↔ p.Prime ∧ y1 < (p : ℝ) ∧ (p : ℝ) ≤ y2 := by
  simp only [intervalPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hy2]
  constructor
  · exact fun hp => ⟨hp.2.1, hp.2.2, hp.1.2⟩
  · exact fun hp => ⟨⟨hp.1.one_le, hp.2.2⟩, hp.1, hp.2.1⟩

theorem interval_log_nonneg (y1 y2 : ℝ) (p : ℕ) (hp : p ∈ intervalPrimes y1 y2) :
    0 ≤ Real.log (p : ℝ) := by
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact Real.log_nonneg (by exact_mod_cast hprime.one_le)

theorem interval_sum_sub (P : ℕ → Prop) [DecidablePred P]
    (w : ℕ → ℝ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    (∑ p ∈ (Icc 1 ⌊y2⌋₊).filter (fun p => P p ∧ y1 < (p : ℝ)), w p) =
      (∑ p ∈ (Icc 1 ⌊y2⌋₊).filter P, w p) -
        ∑ p ∈ (Icc 1 ⌊y1⌋₊).filter P, w p := by
  have hsub : (Icc 1 ⌊y1⌋₊).filter P ⊆ (Icc 1 ⌊y2⌋₊).filter P := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hy12)⟩, hp.2⟩
  have heq : (Icc 1 ⌊y2⌋₊).filter (fun p => P p ∧ y1 < (p : ℝ)) =
      (Icc 1 ⌊y2⌋₊).filter P \ (Icc 1 ⌊y1⌋₊).filter P := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc,
      Nat.le_floor_iff hy1, Nat.le_floor_iff (hy1.trans hy12)]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hP, hlo⟩
      exact ⟨⟨⟨hp1, hp2⟩, hP⟩, fun hh => (not_le_of_gt hlo) hh.1.2⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, hP⟩, hn⟩
      exact ⟨⟨hp1, hp2⟩, hP, lt_of_not_ge (fun hh => hn ⟨⟨hp1, hh⟩, hP⟩)⟩
  rw [heq]
  exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hsub)

theorem thetaAP_sub (d r : ℕ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    (∑ p ∈ (intervalPrimes y1 y2).filter (fun p => p % d = r % d),
      Real.log (p : ℝ)) = Moduli.thetaAP d r y2 - Moduli.thetaAP d r y1 := by
  unfold intervalPrimes Moduli.thetaAP
  rw [Finset.filter_filter]
  simpa only [and_assoc, and_left_comm, and_comm] using
    interval_sum_sub (fun p : ℕ => p.Prime ∧ p % d = r % d)
      (fun p : ℕ => Real.log (p : ℝ)) y1 y2 hy1 hy12

theorem thetaCop_sub (d : ℕ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2) :
    (∑ p ∈ (intervalPrimes y1 y2).filter (fun p => ¬ p ∣ d),
      Real.log (p : ℝ)) = Moduli.thetaCop d y2 - Moduli.thetaCop d y1 := by
  unfold intervalPrimes Moduli.thetaCop
  rw [Finset.filter_filter]
  simpa only [and_assoc, and_left_comm, and_comm] using
    interval_sum_sub (fun p : ℕ => p.Prime ∧ ¬ p ∣ d)
      (fun p : ℕ => Real.log (p : ℝ)) y1 y2 hy1 hy12

/-- A common positive lower bound for the two logarithms is the usable sieve form.
The constant is nonnegative and precedes the modulus, class, and endpoints. -/
theorem APIn_two_ended (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d →
      ∀ y1 y2 w : ℝ, 2 ≤ y1 → y1 ≤ y2 → 0 < w →
        w ≤ Real.log y1 → w ≤ Real.log y2 →
        |(∑ p ∈ (intervalPrimes y1 y2).filter (fun p => p % d = r % d),
            Real.log (p : ℝ)) -
          (Moduli.thetaCop d y2 - Moduli.thetaCop d y1) / (d.totient : ℝ)| ≤
          2 * C * (d : ℝ) * y2 * w ^ (-A) := by
  obtain ⟨C0, hC0⟩ := hAP A hA
  refine ⟨|C0|, abs_nonneg _, ?_⟩
  intro d r hd hr y1 y2 w hy1 hy12 hw hw1 hw2
  have hy2 : 2 ≤ y2 := hy1.trans hy12
  have hendpoint : ∀ y : ℝ, 2 ≤ y → y ≤ y2 → w ≤ Real.log y →
      |Moduli.thetaAP d r y - Moduli.thetaCop d y / (d.totient : ℝ)| ≤
        |C0| * (d : ℝ) * y2 * w ^ (-A) := by
    intro y hy hyy hwy
    have hy0 : 0 ≤ y := by linarith
    have hly : 0 ≤ Real.log y := (Real.log_pos (by linarith)).le
    have hpow : Real.log y ^ (-A) ≤ w ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hw hwy (by linarith)
    calc
      _ ≤ C0 * (d : ℝ) * y * Real.log y ^ (-A) := hC0 d r hd hr y hy
      _ ≤ |C0| * (d : ℝ) * y * Real.log y ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hly _)
        apply mul_le_mul_of_nonneg_right _ hy0
        exact mul_le_mul_of_nonneg_right (le_abs_self C0) (Nat.cast_nonneg d)
      _ ≤ |C0| * (d : ℝ) * y2 * w ^ (-A) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hyy (by positivity)
        · exact hpow
        · exact Real.rpow_nonneg hly _
        · positivity
  have h1 := hendpoint y1 hy1 hy12 hw1
  have h2 := hendpoint y2 hy2 le_rfl hw2
  rw [thetaAP_sub d r y1 y2 (by linarith) hy12]
  have heq : Moduli.thetaAP d r y2 - Moduli.thetaAP d r y1 -
      (Moduli.thetaCop d y2 - Moduli.thetaCop d y1) / (d.totient : ℝ) =
      (Moduli.thetaAP d r y2 - Moduli.thetaCop d y2 / (d.totient : ℝ)) -
        (Moduli.thetaAP d r y1 - Moduli.thetaCop d y1 / (d.totient : ℝ)) := by
    rw [sub_div]
    ring
  rw [heq]
  calc
    _ ≤ |Moduli.thetaAP d r y2 - Moduli.thetaCop d y2 / (d.totient : ℝ)| +
          |Moduli.thetaAP d r y1 - Moduli.thetaCop d y1 / (d.totient : ℝ)| :=
      abs_sub _ _
    _ ≤ 2 * |C0| * (d : ℝ) * y2 * w ^ (-A) := by linarith

theorem APIn_two_ended_min (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d →
      ∀ y1 y2 : ℝ, 2 ≤ y1 → y1 ≤ y2 →
        |(∑ p ∈ (intervalPrimes y1 y2).filter (fun p => p % d = r % d),
            Real.log (p : ℝ)) -
          (Moduli.thetaCop d y2 - Moduli.thetaCop d y1) / (d.totient : ℝ)| ≤
          2 * C * (d : ℝ) * y2 * (min (Real.log y1) (Real.log y2)) ^ (-A) := by
  obtain ⟨C, hC, h⟩ := APIn_two_ended hAP A hA
  refine ⟨C, hC, ?_⟩
  intro d r hd hr y1 y2 hy1 hy12
  apply h d r hd hr y1 y2 _ hy1 hy12
  · exact lt_min (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem thetaCop_sub_eq_sum (d : ℕ) (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy12 : y1 ≤ y2)
    (hnd : ∀ p ∈ intervalPrimes y1 y2, ¬ p ∣ d) :
    Moduli.thetaCop d y2 - Moduli.thetaCop d y1 =
      ∑ p ∈ intervalPrimes y1 y2, Real.log (p : ℝ) := by
  rw [← thetaCop_sub d y1 y2 hy1 hy12, Finset.filter_eq_self.mpr hnd]

/-- Directly usable in Rem: the residue representative is obtained internally.
The common constant does not depend on a,h,nu,d or the interval. -/
theorem APIn_Ad_shift (hAP : Moduli.APIn) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a h d : ℕ) (ν : ℤ), 1 ≤ d →
      Nat.Coprime d (a * h) → Int.gcd (d : ℤ) ν = 1 →
      ∀ y1 y2 w : ℝ, 2 ≤ y1 → y1 ≤ y2 → 0 < w →
        w ≤ Real.log y1 → w ≤ Real.log y2 →
        (∀ p ∈ intervalPrimes y1 y2, 0 ≤ ((a * p * h : ℕ) : ℤ) - ν) →
        (∀ p ∈ intervalPrimes y1 y2, ¬ p ∣ d) →
        |FundLemma.Ad
          ((intervalPrimes y1 y2).image fun p => (((a * p * h : ℕ) : ℤ) - ν).toNat)
          (fun n => ∑ p ∈ intervalPrimes y1 y2,
            if (((a * p * h : ℕ) : ℤ) - ν).toNat = n then Real.log (p : ℝ) else 0) d -
          (∑ p ∈ intervalPrimes y1 y2, Real.log (p : ℝ)) / (d.totient : ℝ)| ≤
            2 * C * (d : ℝ) * y2 * w ^ (-A) := by
  obtain ⟨C, hC, h⟩ := APIn_two_ended hAP A hA
  refine ⟨C, hC, ?_⟩
  intro a h0 d ν hd hcop hν y1 y2 w hy1 hy12 hw hw1 hw2 hpos hnd
  obtain ⟨r, _, hr, hres⟩ := exists_residue a h0 d ν hd hcop hν
  rw [Ad_shift_eq_residue_sum _ a h0 d r ν hpos hres]
  rw [← thetaCop_sub_eq_sum d y1 y2 (by linarith) hy12 hnd]
  exact h d r hd hr y1 y2 w hy1 hy12 hw hw1 hw2

/-- A finite level estimate with the frozen strict cutoff d<D. -/
theorem sum_lvl_le_sq_of_one_le (z D : ℝ) (hD : 1 ≤ D) :
    (∑ d ∈ FundLemma.lvl z D, (d : ℝ)) ≤ D ^ (2 : ℕ) := by
  have hD0 : 0 ≤ D := by linarith
  have hn : 1 ≤ ⌈D⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hnR : (1 : ℝ) ≤ (⌈D⌉₊ : ℝ) := by exact_mod_cast hn
  have hnlt : (⌈D⌉₊ : ℝ) ≤ D + 1 := (Nat.ceil_lt_add_one hD0).le
  have hsum : (∑ d ∈ Finset.range ⌈D⌉₊, (d : ℝ)) * 2 =
      (⌈D⌉₊ : ℝ) * ((⌈D⌉₊ : ℝ) - 1) := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two ⌈D⌉₊)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one] using hh
  calc
    _ ≤ ∑ d ∈ Finset.range ⌈D⌉₊, (d : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intros; positivity
    _ ≤ D ^ (2 : ℕ) := by
      have hmul : (⌈D⌉₊ : ℝ) * ((⌈D⌉₊ : ℝ) - 1) ≤ (D + 1) * D := by
        apply mul_le_mul hnlt
        · linarith
        · linarith
        · linarith
      nlinarith [sq_nonneg (D - 1)]

/-- The same bound holds for every real cutoff, including D<=0. -/
theorem sum_lvl_le_sq (z D : ℝ) :
    (∑ d ∈ FundLemma.lvl z D, (d : ℝ)) ≤ D ^ (2 : ℕ) := by
  by_cases hD : 1 ≤ D
  · exact sum_lvl_le_sq_of_one_le z D hD
  · have hceil : ⌈D⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using (le_of_lt (lt_of_not_ge hD)))
    have heq : (∑ d ∈ FundLemma.lvl z D, (d : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hdlt : d < ⌈D⌉₊ := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      have : d = 0 := by omega
      simp [this]
    rw [heq]
    exact sq_nonneg D

/-- Sum a pointwise linear-in-d error bound over the frozen sieve level. -/
theorem Rem_le_mul_sq (P : Finset ℕ) (weight : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ)
    (z D E : ℝ) (hE : 0 ≤ E)
    (herr : ∀ d ∈ FundLemma.lvl z D,
      |FundLemma.Ad P weight d - X * FundLemma.gm g d| ≤ E * (d : ℝ)) :
    FundLemma.Rem P weight X g z D ≤ E * D ^ (2 : ℕ) := by
  unfold FundLemma.Rem
  calc
    _ ≤ ∑ d ∈ FundLemma.lvl z D, E * (d : ℝ) := Finset.sum_le_sum herr
    _ = E * ∑ d ∈ FundLemma.lvl z D, (d : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ E * D ^ (2 : ℕ) := mul_le_mul_of_nonneg_left (sum_lvl_le_sq z D) hE

end ModuliAuxSieve

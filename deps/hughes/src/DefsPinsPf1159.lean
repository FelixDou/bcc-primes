import ThmCofPins

/-! Kernel proof of the frozen pin `ThmCofPins.DefsPins` (node n40), all conjuncts (d1)-(d4).
Fresh namespace `DefsPinsPf1159`; nothing is restated from the frozen files. -/

namespace DefsPinsPf1159

open Finset Count

/-- The one-point position set `{e1}`. -/
def posOne (ρ : ℝ) : PositionSet ρ where
  points := {e1}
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
    simp [tau, e1]
    norm_num

/-- The companion `(0, 1)` of `e1`. -/
def compOne (ρ : ℝ) : CompanionChoice (posOne ρ) where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    obtain ⟨z, hz⟩ := z
    change z ∈ ({e1} : Finset Vec) at hz
    rw [Finset.mem_singleton] at hz
    subst hz
    show (1 : ℤ) * 1 - 0 * 0 = 1
    norm_num

/-- A `Dirty.Data` with two bands, given bands and band parameters. -/
def mk2 (band : Fin 2 → Finset ℕ) (w : Fin 2 → ℝ) : Dirty.Data :=
  { K := 2, J := 0, band := band, w := w, ρ := 0, Zz := posOne 0, W := compOne 0 }

/-- The sum over the tuples of two bands of a function of the product is the double sum over the band primes. -/
theorem sum_av_two (J : ℕ) (band : Fin 2 → Finset ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : PositionSet ρ)
    (W : CompanionChoice Zz) (S : ℕ → ℂ) :
    ∑ a : (i : Fin (Dirty.Data.mk 2 J band w ρ Zz W).K) → {p : ℕ // p ∈ Dirty.P (Dirty.Data.mk 2 J band w ρ Zz W) i},
        S (TypeI.av a) =
      ∑ p ∈ (band 0).filter Nat.Prime, ∑ q ∈ (band 1).filter Nat.Prime, S (p * q) := by
  have e1 : ∑ a : (i : Fin (Dirty.Data.mk 2 J band w ρ Zz W).K) →
        {p : ℕ // p ∈ Dirty.P (Dirty.Data.mk 2 J band w ρ Zz W) i}, S (TypeI.av a) =
      ∑ b : {p : ℕ // p ∈ Dirty.P ⟨2, J, band, w, ρ, Zz, W⟩ 0} ×
          {p : ℕ // p ∈ Dirty.P ⟨2, J, band, w, ρ, Zz, W⟩ 1}, S (b.1.1 * b.2.1) := by
    refine Fintype.sum_equiv (piFinTwoEquiv _) _ _ (fun a => ?_)
    simp only [TypeI.av, piFinTwoEquiv_apply, Fin.prod_univ_two]
  rw [e1, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort ((band 0).filter Nat.Prime)]
  refine Fintype.sum_congr _ _ (fun a => ?_)
  exact Finset.sum_coe_sort ((band 1).filter Nat.Prime) (fun q => S (a.1 * q))

/-- `Sh` on two bands, as a double sum over the band primes. -/
theorem sh_two (J : ℕ) (band : Fin 2 → Finset ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : PositionSet ρ)
    (W : CompanionChoice Zz) (ξ G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ) :
    ThmCof.Sh ⟨2, J, band, w, ρ, Zz, W⟩ ξ G ν x h =
      ∑ p ∈ (band 0).filter Nat.Prime, ∑ q ∈ (band 1).filter Nat.Prime,
        (if x < (((((p * q) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧ (((((p * q) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
          ξ (p * q) * G (((((p * q) * h : ℕ) : ℤ) - ν).toNat) else 0) := by
  classical
  unfold ThmCof.Sh
  exact sum_av_two J band w ρ Zz W (fun n =>
    if x < ((((n * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧ ((((n * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
      ξ n * G ((((n * h : ℕ) : ℤ) - ν).toNat) else 0)

/-- (d1), the two values of `Sh`. -/
theorem d1 : ∀ (X : Dirty.Data) (ξ G : ℕ → ℂ), X.K = 2 →
    (∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 3, 4} else {5, 7}) →
    ThmCof.Sh X ξ G (-1) 11 1 = ξ 14 * G 15 + ξ 15 * G 16 + ξ 21 * G 22 ∧
    ThmCof.Sh X ξ G 3 (25 / 2) 2 = ξ 10 * G 17 + ξ 14 * G 25 := by
  intro X ξ G hK hb
  obtain ⟨K, J, band, w, ρ, Zz, W⟩ := X
  dsimp only at hK
  subst hK
  have hb0 : band 0 = {2, 3, 4} := by simpa using hb 0
  have hb1 : band 1 = {5, 7} := by simpa using hb 1
  rw [sh_two, sh_two, hb0, hb1]
  simp only [Finset.sum_filter]
  constructor
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    ring
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num

/-- (d1), existence of the two-band `X`. -/
theorem d1_ex : ∃ X : Dirty.Data, X.K = 2 ∧
    ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {2, 3, 4} else {5, 7} :=
  ⟨mk2 (fun i => if (i : ℕ) = 0 then {2, 3, 4} else {5, 7}) (fun _ => 0), rfl, fun _ => rfl⟩

/-- (d2) The constant `1` is `MultD`. -/
theorem multD_one : ThmCof.MultD (fun _ : ℕ => (1 : ℂ)) := by
  refine ⟨rfl, fun _ _ _ => by simp, fun _ => by simp⟩

/-- (d2) Möbius is `MultD`. -/
theorem multD_moebius : ThmCof.MultD (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro m n hmn
    simp only
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn]
    push_cast
    rfl
  · intro n
    rw [Complex.norm_intCast]
    have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast h

/-- (d2) `μ(p) = -1` for every prime `p`. -/
theorem moebius_prime : ∀ p : ℕ, p.Prime → ((ArithmeticFunction.moebius p : ℤ) : ℂ) = -1 := by
  intro p hp
  rw [ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  rfl

/-- (d2) `μ(4) ≠ μ(2) μ(2)`. -/
theorem moebius_four : ((ArithmeticFunction.moebius 4 : ℤ) : ℂ) ≠
    ((ArithmeticFunction.moebius 2 : ℤ) : ℂ) * ((ArithmeticFunction.moebius 2 : ℤ) : ℂ) := by
  have h4 : ArithmeticFunction.moebius 4 = 0 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  rw [h4, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

/-- (d2) `n ↦ n` is not `MultD` (the bound fails at `2`). -/
theorem not_multD_id : ¬ ThmCof.MultD (fun n : ℕ => (n : ℂ)) := by
  rintro ⟨_, _, hb⟩
  have h := hb 2
  rw [Complex.norm_natCast] at h
  norm_num at h

/-- (d2) `n ↦ 1_{n ≤ 3}` is not `MultD` (`f 6 = 0 ≠ f 2 f 3`). -/
theorem not_multD_le3 : ¬ ThmCof.MultD (fun n : ℕ => if n ≤ 3 then (1 : ℂ) else 0) := by
  rintro ⟨_, hm, _⟩
  have h := hm 2 3 (by decide)
  norm_num at h

/-- (d2) `0` is not `MultD` (`f 1 = 0 ≠ 1`). -/
theorem not_multD_zero : ¬ ThmCof.MultD (fun _ : ℕ => (0 : ℂ)) := by
  rintro ⟨h1, _, _⟩
  exact zero_ne_one h1

/-- (d3) the `K`-subset with `t = (1, 3)`: `StartBands` holds when `2 · 16^3 ≤ L^θ`. -/
theorem d3_holds : ∀ (X : Dirty.Data) (θ x : ℝ), X.K = 2 → (∀ i : Fin X.K, X.w i = 16 ^ (2 * (i : ℕ) + 1)) →
    (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
    2 * 16 ^ 3 ≤ Real.log x ^ θ → ThmCof.StartBands X 2 θ x 1 := by
  intro X θ x hK hw hb hL
  refine ⟨hb, ⟨fun i => 2 * (i : ℕ) + 1, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have : (i : ℕ) < (j : ℕ) := hij
    show 2 * (i : ℕ) + 1 < 2 * (j : ℕ) + 1
    omega
  · intro i
    rw [hw i]
    norm_num
  · intro i
    rw [hw i]
    have hi : (i : ℕ) ≤ 1 := by have := i.2; omega
    have hpow : (16 : ℝ) ^ (2 * (i : ℕ) + 1) ≤ 16 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

/-- (d3) with `X.w = (16, 1)` (`t` would decrease) `StartBands` fails for every `θ`, `x`. -/
theorem d3_fails : ∀ (X : Dirty.Data) (θ x : ℝ), X.K = 2 → (∀ i : Fin X.K, X.w i = 16 ^ (1 - (i : ℕ))) →
    ¬ ThmCof.StartBands X 2 θ x 1 := by
  intro X θ x hK hw ⟨_, ⟨t, ht, htw⟩, _⟩
  have h0 : 0 < X.K := by omega
  have h1 : 1 < X.K := by omega
  let i0 : Fin X.K := ⟨0, h0⟩
  let i1 : Fin X.K := ⟨1, h1⟩
  have hlt : t i0 < t i1 := ht (show i0 < i1 from Fin.mk_lt_mk.mpr (by norm_num))
  have hw1 : X.w i1 = 1 := by rw [hw i1]; norm_num [i1]
  have ht1 : X.w i1 = 1 * (8 * 2) ^ (t i1) := htw i1
  have hge : (16 : ℝ) ≤ 16 ^ (t i1) := by
    calc (16 : ℝ) = 16 ^ 1 := by norm_num
      _ ≤ 16 ^ (t i1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hw1] at ht1
  norm_num at ht1
  linarith

/-- (d3) both kinds of `X` exist. -/
theorem d3_ex1 : ∃ X : Dirty.Data, X.K = 2 ∧ (∀ i : Fin X.K, X.w i = 16 ^ (2 * (i : ℕ) + 1)) ∧
    ∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (2 * X.w i)⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) :=
  ⟨mk2 (fun i => (Finset.range (⌊Real.exp (2 * (16 : ℝ) ^ (2 * (i : ℕ) + 1))⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((16 : ℝ) ^ (2 * (i : ℕ) + 1)) < (p : ℝ)))
      (fun i => (16 : ℝ) ^ (2 * (i : ℕ) + 1)), rfl, fun _ => rfl, fun _ => rfl⟩

theorem d3_ex2 : ∃ X : Dirty.Data, X.K = 2 ∧ ∀ i : Fin X.K, X.w i = 16 ^ (1 - (i : ℕ)) :=
  ⟨mk2 (fun _ => ∅) (fun i => (16 : ℝ) ^ (1 - (i : ℕ))), rfl, fun _ => rfl⟩

/-- (d4) the range of the `h`-sum at `x = 7/2`, `ν = -2`. -/
theorem d4 : ∀ (x : ℝ) (ν : ℤ), x = 7 / 2 → ν = -2 → Icc 1 (⌊2 * x⌋₊ + ν.natAbs) = Icc 1 9 := by
  intro x ν hx hν
  subst hx hν
  have h7 : ⌊(2 : ℝ) * (7 / 2)⌋₊ = 7 := by
    rw [show (2 : ℝ) * (7 / 2) = 7 by norm_num]
    exact Nat.floor_natCast 7
  rw [h7]
  rfl

/-- The pin `ThmCofPins.DefsPins`. -/
theorem defsPins : ThmCofPins.DefsPins :=
  ⟨d1, d1_ex, multD_one, multD_moebius, moebius_prime, moebius_four, not_multD_id, not_multD_le3,
    not_multD_zero, d3_holds, d3_fails, d3_ex1, d3_ex2, d4⟩

end DefsPinsPf1159

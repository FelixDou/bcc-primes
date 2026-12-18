/-
HEURISTIC — UNCHECKED Lean 4/Mathlib draft, not a kernel-checked result.
No Lean or Mathlib installation was available. In particular, the Bertrand
API line below is a proposed spelling/signature, not one inspected locally.
This file proves only the explicitly displayed analytic/band problem; it
makes no assertion that the full imported Dirty.Data has been constructed.
-/
import Mathlib

noncomputable section
namespace BandWitness1107

/-- The width multiplier and the largest upper-band coefficient. -/
def multiplier (C : ℝ) : ℝ := max C 1

def largest (c C : ℝ) (K : ℕ) : ℝ :=
  c * (8 * c) ^ (K - 1) * multiplier C

def thresholdT (B c κ θ : ℝ) (K : ℕ) (C : ℝ) : ℝ :=
  max 1 (max ((2 / (1 - κ)) * Real.log (2 * max B 1 / (1 - κ)))
    ((2 / θ) * Real.log (2 * largest c C K / θ)))

def thresholdX (B c κ θ : ℝ) (K : ℕ) (C : ℝ) : ℝ :=
  Real.exp (Real.exp (thresholdT B c κ θ K C))

def width (c C x : ℝ) {K : ℕ} (i : Fin K) : ℝ :=
  (8 * c) ^ (i : ℕ) * multiplier C * Real.log (Real.log x)

def band (c s : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (c * s)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp s < (p : ℝ))

/-- Explicit exponential domination, with no asymptotic invocation. -/
lemma linear_le_exp (a A t : ℝ) (ha : 0 < a) (hA : 0 < A)
    (ht : (2 / a) * Real.log (2 * A / a) ≤ t) :
    A * t ≤ Real.exp (a * t) := by
  let q : ℝ := 2 * A / a
  let u : ℝ := a * t / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hcancel : (a / 2) * (2 / a) = 1 := by
    field_simp [ne_of_gt ha] <;> ring
  have hlog : Real.log q ≤ u := by
    calc
      Real.log q = ((a / 2) * (2 / a)) * Real.log q := by rw [hcancel]; ring
      _ = (a / 2) * ((2 / a) * Real.log q) := by ring
      _ ≤ (a / 2) * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = u := by dsimp [u]; ring
  have hqe : q ≤ Real.exp u := by
    calc
      q = Real.exp (Real.log q) := (Real.exp_log hq).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hlog
  have hue : u ≤ Real.exp u := by
    have h := Real.add_one_le_exp u
    linarith
  calc
    A * t = q * u := by dsimp [q, u]; field_simp [ne_of_gt ha] <;> ring
    _ ≤ q * Real.exp u := mul_le_mul_of_nonneg_left hue (le_of_lt hq)
    _ ≤ Real.exp u * Real.exp u :=
      mul_le_mul_of_nonneg_right hqe (le_of_lt (Real.exp_pos _))
    _ = Real.exp (a * t) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [u]
      ring

lemma power_mono_exponent (r : ℝ) (hr : 1 ≤ r) (m n : ℕ) (hmn : m ≤ n) :
    r ^ m ≤ r ^ n := by
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      subst m
      exact le_rfl
  | succ n ih =>
      by_cases h : m ≤ n
      · calc
          r ^ m ≤ r ^ n := ih h
          _ ≤ r ^ (n + 1) := by
            rw [pow_succ]
            have hp : 0 ≤ r ^ n := pow_nonneg (by linarith) _
            nlinarith
      · have hm : m = n + 1 := by omega
        subst m
        exact le_rfl

lemma normalized_rpow (x z : ℝ) (hx : 0 < Real.log x) :
    Real.log x ^ z = Real.exp (z * Real.log (Real.log x)) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

lemma threshold_loglog (B c κ θ : ℝ) (K : ℕ) (C x : ℝ)
    (hx : thresholdX B c κ θ K C ≤ x) :
    0 < Real.log x ∧ thresholdT B c κ θ K C ≤ Real.log (Real.log x) := by
  have h1 : Real.exp (thresholdT B c κ θ K C) ≤ Real.log x := by
    have h := Real.log_le_log
      (Real.exp_pos (Real.exp (thresholdT B c κ θ K C))) hx
    simpa [thresholdX] using h
  have hL : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) h1
  have h2 := Real.log_le_log (Real.exp_pos (thresholdT B c κ θ K C)) h1
  exact ⟨hL, by simpa using h2⟩

lemma threshold_gt_one (B c κ θ : ℝ) (K : ℕ) (C : ℝ) :
    1 < thresholdX B c κ θ K C := by
  have h : Real.exp 0 < Real.exp (Real.exp (thresholdT B c κ θ K C)) :=
    Real.exp_lt_exp.mpr (Real.exp_pos _)
  simpa [thresholdX] using h

/-- Proposed Bertrand call; the precise library API is not verified here. -/
lemma band_nonempty (c s : ℝ) (hc : 2 ≤ c) (hs : 1 ≤ s) :
    (band c s).Nonempty := by
  let y : ℝ := Real.exp s
  have hy : 2 ≤ y := by
    have h := Real.add_one_le_exp s
    dsimp [y]
    linarith
  let n : ℕ := ⌊y⌋₊
  have hn : 1 ≤ n := by
    exact (Nat.le_floor_iff (by linarith : 0 ≤ y)).mpr (by exact_mod_cast (show (1 : ℝ) ≤ y by linarith))
  -- UNCHECKED API: intended output Prime p ∧ n < p ∧ p ≤ 2*n.
  obtain ⟨p, hp, hnp, hpn⟩ :=
    Nat.exists_prime_lt_and_le_two_mul n (by omega : n ≠ 0)
  have hf : (n : ℝ) ≤ y := Nat.floor_le (by linarith : 0 ≤ y)
  have hfl : y < (n : ℝ) + 1 := by
    simpa [n] using (Nat.lt_floor_add_one y)
  have hnp' : (n : ℝ) + 1 ≤ (p : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hnp)
  have hyp : y < (p : ℝ) := hfl.trans_le hnp'
  have hpn' : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hpn
  have hupper : (p : ℝ) ≤ Real.exp (c * s) := by
    calc
      (p : ℝ) ≤ 2 * (n : ℝ) := hpn'
      _ ≤ 2 * y := mul_le_mul_of_nonneg_left hf (by norm_num)
      _ ≤ y * y := by nlinarith
      _ = Real.exp (2 * s) := by
        dsimp [y]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (c * s) := Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨p, Finset.mem_filter.mpr ⟨?_, hp, ?_⟩⟩
  · apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Nat.le_floor_iff (le_of_lt (Real.exp_pos _))).mpr hupper
  · exact hyp

/-- The eight inner conjuncts, with K and explicit functions in place of X.
 This is NOT the frozen Nonvacuity statement over Dirty.Data. -/
theorem explicit_components (B c κ θ : ℝ) (K : ℕ) (C : ℝ)
    (hc : 2 ≤ c) (hk : 0 < κ) (hθ : 0 < θ)
    (hpar : 2 * θ + 3 * κ < 1) (hK : 1 ≤ K)
    (x : ℝ) (hx : thresholdX B c κ θ K C ≤ x) :
    Real.log x ^ B ≤ Real.log x ^ B ∧
    Real.log x ^ B ≤ Real.exp (Real.log x ^ (1 - κ)) ∧
    K = K ∧
    (∀ i : Fin K, band c (width c C x i) =
      (Finset.range (⌊Real.exp (c * width c C x i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (width c C x i) < (p : ℝ))) ∧
    (∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) →
      8 * c * width c C x i ≤ width c C x j) ∧
    (∀ i : Fin K, C * Real.log (Real.log x) ≤ width c C x i) ∧
    (∀ i : Fin K, c * width c C x i ≤ Real.log x ^ θ) ∧
    (∀ i : Fin K, (band c (width c C x i)).Nonempty) := by
  let t : ℝ := Real.log (Real.log x)
  let a : ℝ := 1 - κ
  let H : ℝ := max B 1
  let M : ℝ := multiplier C
  let r : ℝ := 8 * c
  let D : ℝ := largest c C K
  have ha : 0 < a := by dsimp [a]; linarith
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) (le_max_right B 1)
  have hM : 1 ≤ M := le_max_right C 1
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hD : 0 < D := by
    dsimp [D, largest, multiplier]
    have hpow : 0 < (8 * c) ^ (K - 1) := pow_pos (by linarith) _
    have hmax : 0 < max C 1 := lt_of_lt_of_le (by norm_num) (le_max_right C 1)
    positivity
  obtain ⟨hL, htT⟩ := threshold_loglog B c κ θ K C x hx
  have ht : 1 ≤ t := (le_max_left _ _).trans htT
  have ht0 : 0 ≤ t := by linarith
  have htw : (2 / a) * Real.log (2 * H / a) ≤ t := by
    exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans htT
  have htb : (2 / θ) * Real.log (2 * D / θ) ≤ t := by
    exact (le_trans (le_max_right _ _) (le_max_right _ _)).trans htT
  have hw : B * t ≤ Real.exp (a * t) :=
    (mul_le_mul_of_nonneg_right (le_max_left B 1) ht0).trans
      (linear_le_exp a H t ha hH htw)
  have hb : D * t ≤ Real.exp (θ * t) := linear_le_exp θ D t hθ hD htb
  have hpow (i : Fin K) : 1 ≤ r ^ (i : ℕ) := by
    simpa using power_mono_exponent r hr 0 (i : ℕ) (Nat.zero_le _)
  have hwidth (i : Fin K) : 1 ≤ width c C x i := by
    have hcoeff : 1 ≤ r ^ (i : ℕ) * M := by nlinarith [hpow i]
    have hh := mul_le_mul_of_nonneg_right hcoeff ht0
    change 1 ≤ r ^ (i : ℕ) * M * t
    nlinarith
  refine ⟨le_rfl, ?_, rfl, (fun _ => rfl), ?_, ?_, ?_, ?_⟩
  · rw [normalized_rpow x B hL, normalized_rpow x (1 - κ) hL]
    exact Real.exp_le_exp.mpr hw
  · intro i j hij
    change 8 * c * ((8 * c) ^ (i : ℕ) * multiplier C * t) ≤
      (8 * c) ^ (j : ℕ) * multiplier C * t
    rw [← hij, pow_succ]
    exact le_of_eq (by ring)
  · intro i
    have hcoeff : M ≤ r ^ (i : ℕ) * M := by nlinarith [hpow i]
    have hCM : C ≤ M := le_max_left C 1
    change C * t ≤ r ^ (i : ℕ) * M * t
    exact mul_le_mul_of_nonneg_right (hCM.trans hcoeff) ht0
  · intro i
    have hi : (i : ℕ) ≤ K - 1 := by omega
    have hp := power_mono_exponent r hr (i : ℕ) (K - 1) hi
    have hpM := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ M)
    have hpMc := mul_le_mul_of_nonneg_left hpM (by linarith : 0 ≤ c)
    have hpMct := mul_le_mul_of_nonneg_right hpMc ht0
    have hs : c * width c C x i ≤ D * t := by
      dsimp [width, D, largest, r, M, multiplier, t] at *
      nlinarith
    calc
      c * width c C x i ≤ D * t := hs
      _ ≤ Real.exp (θ * t) := hb
      _ = Real.log x ^ θ := (normalized_rpow x θ hL).symm
  · intro i
    exact band_nonempty c _ hc (hwidth i)

end BandWitness1107

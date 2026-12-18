import P516Env

/-!
unit: the steps of the proof of the frozen `RootDecomp479.Param` (node n76), each as a
lemma over opaque reals with only the hypotheses it uses (the one-theorem draft P516Main of
checkpoint n151 ran out of heartbeats in `nlinarith` over a ~50-hypothesis context).
Notation of the assembly: `a = L^κ`, `b = L^θ`, `r = L^(θ+2κ)`, `ℓ = log L`,
`g = a b (1+ℓ)`, `Q = r (a b) (1+ℓ)`.
-/

namespace P523

open RootDecomp479 P516

lemma powfacts {L κ θ : ℝ} (hL1 : 1 ≤ L) (hκ : 0 < κ) (hθ : 0 < θ) (hp : 2 * θ + 3 * κ < 1) :
    1 ≤ L ^ κ ∧ 1 ≤ L ^ θ ∧ 1 ≤ L ^ (θ + 2 * κ) ∧
    L ^ (2 * θ + 3 * κ) = L ^ (θ + 2 * κ) * (L ^ κ * L ^ θ) ∧
    L ^ κ ≤ L ∧ L ^ (θ + 2 * κ) ≤ L := by
  have hLpos : 0 < L := by linarith
  refine ⟨Real.one_le_rpow hL1 hκ.le, Real.one_le_rpow hL1 hθ.le,
    Real.one_le_rpow hL1 (by linarith), ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1
    ring
  · have := Real.rpow_le_rpow_of_exponent_le hL1 (show κ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  · have := Real.rpow_le_rpow_of_exponent_le hL1 (show θ + 2 * κ ≤ 1 by linarith)
    rwa [Real.rpow_one] at this

lemma qfacts {a b r ℓ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r) (hℓ : 0 ≤ ℓ) :
    1 ≤ a * b * (1 + ℓ) ∧ a * b * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) ∧
    ℓ ≤ a * b * (1 + ℓ) ∧ a * b ≤ a * b * (1 + ℓ) ∧ 1 ≤ r * (a * b) * (1 + ℓ) ∧
    a * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) ∧ r ≤ r * (a * b) * (1 + ℓ) ∧
    r * a * b ≤ r * (a * b) * (1 + ℓ) := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have h1ℓ : 1 ≤ 1 + ℓ := by linarith
  have hg : a * b ≤ a * b * (1 + ℓ) := le_mul_of_one_le_right (by linarith) h1ℓ
  have hg1 : 1 ≤ a * b * (1 + ℓ) := le_trans hab hg
  have hgQ : a * b * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) := by
    rw [mul_assoc r]
    exact le_mul_of_one_le_left (by linarith) hr
  have hℓg : ℓ ≤ a * b * (1 + ℓ) := by
    have : 1 + ℓ ≤ a * b * (1 + ℓ) := le_mul_of_one_le_left (by linarith) hab
    linarith
  have haQ : a * (1 + ℓ) ≤ r * (a * b) * (1 + ℓ) := by
    have h1 : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
    have h2 : a * (1 + ℓ) ≤ a * b * (1 + ℓ) := mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  have hrQ : r ≤ r * (a * b) * (1 + ℓ) := by
    rw [mul_assoc r]
    exact le_mul_of_one_le_right (by linarith) hg1
  have hrab : r * a * b ≤ r * (a * b) * (1 + ℓ) := by
    rw [mul_assoc r a b]
    exact le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) h1ℓ
  exact ⟨hg1, hgQ, hℓg, hg, le_trans hg1 hgQ, haQ, hrQ, hrab⟩

lemma d0_bound (K0 J : ℕ) {d0 a b : ℝ} (hb : 0 ≤ b) (hJ : (J : ℝ) ≤ a)
    (hd0 : d0 ≤ Real.exp b ^ (K0 * J)) : d0 ≤ Real.exp ((K0 : ℝ) * a * b) := by
  rw [← Real.exp_nat_mul] at hd0
  push_cast at hd0
  refine hd0.trans (Real.exp_le_exp.mpr ?_)
  have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have h1 : (K0 : ℝ) * (J : ℝ) ≤ (K0 : ℝ) * a := mul_le_mul_of_nonneg_left hJ hK
  have h2 := mul_le_mul_of_nonneg_right h1 hb
  linarith

lemma T_bound {Cpos R d0 Y K cθ a b r ℓ g μ cT : ℝ}
    (hCpos : 0 ≤ Cpos) (hRr : R ≤ 2 * r) (hd0 : 0 < d0) (hY : 0 < Y)
    (hK : 0 ≤ K) (hcθ : 0 ≤ cθ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr1 : 1 ≤ r)
    (hd0a : d0 ≤ Real.exp (K * a * b)) (hYb : Y ≤ Real.exp (cθ * b))
    (hrL : r ≤ Real.exp ℓ) (habg : a * b ≤ g) (hg1 : 1 ≤ g) (hℓg : ℓ ≤ g)
    (hμ : μ = Real.log (4 * Cpos + 1)) (hcT : cT = μ + 1 + K + cθ) :
    2 * (Cpos * R * d0 * Y) + 1 ≤ Real.exp (cT * g) := by
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have he1 : 1 ≤ Real.exp ((K + cθ) * (a * b)) :=
    Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
  have h1 : d0 * Y ≤ Real.exp ((K + cθ) * (a * b)) := by
    rw [show (K + cθ) * (a * b) = K * a * b + cθ * (a * b) by ring, Real.exp_add]
    have hb_ab : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
    have h2 : Real.exp (cθ * b) ≤ Real.exp (cθ * (a * b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb_ab hcθ)
    exact mul_le_mul hd0a (hYb.trans h2) hY.le (Real.exp_pos _).le
  have hT : Cpos * R * d0 * Y ≤ Cpos * (2 * r) * Real.exp ((K + cθ) * (a * b)) := by
    have h2 : Cpos * R ≤ Cpos * (2 * r) := mul_le_mul_of_nonneg_left hRr hCpos
    calc Cpos * R * d0 * Y = Cpos * R * (d0 * Y) := by ring
      _ ≤ Cpos * (2 * r) * Real.exp ((K + cθ) * (a * b)) :=
          mul_le_mul h2 h1 (mul_nonneg hd0.le hY.le) (mul_nonneg hCpos (by linarith))
  have hre : 1 ≤ r * Real.exp ((K + cθ) * (a * b)) := one_le_mul_of_one_le_of_one_le hr1 he1
  have h3 : 2 * (Cpos * R * d0 * Y) + 1 ≤
      (4 * Cpos + 1) * r * Real.exp ((K + cθ) * (a * b)) := by
    linarith
  have h4 : (4 * Cpos + 1) * r * Real.exp ((K + cθ) * (a * b)) ≤
      Real.exp (μ + ℓ + (K + cθ) * (a * b)) := by
    rw [Real.exp_add, Real.exp_add, hμ, Real.exp_log (show (0 : ℝ) < 4 * Cpos + 1 by linarith)]
    have h5 : (4 * Cpos + 1) * r ≤ (4 * Cpos + 1) * Real.exp ℓ :=
      mul_le_mul_of_nonneg_left hrL (by linarith)
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  have h6 : μ + ℓ + (K + cθ) * (a * b) ≤ cT * g := by
    have hμ0 : 0 ≤ μ := by rw [hμ]; exact Real.log_nonneg (by linarith)
    have i1 : μ ≤ μ * g := le_mul_of_one_le_right hμ0 hg1
    have i2 : (K + cθ) * (a * b) ≤ (K + cθ) * g := mul_le_mul_of_nonneg_left habg (by linarith)
    rw [hcT]
    linarith
  exact h3.trans (h4.trans (Real.exp_le_exp.mpr h6))

lemma e1_bound {J a L ℓ : ℝ} (hJ : J ≤ a) (haL : a ≤ L) (hL1 : 1 ≤ L) (hL : L = Real.exp ℓ) :
    J + 1 ≤ Real.exp (1 + ℓ) := by
  rw [Real.exp_add, ← hL]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L)
  linarith

lemma kp_bound {K b : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ b) :
    K * Real.exp b ≤ Real.exp ((K + 1) * b) := by
  have h1 : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have h2 : K * 1 ≤ K * b := mul_le_mul_of_nonneg_left hb hK
  calc K * Real.exp b ≤ Real.exp K * Real.exp b :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (K + b) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((K + 1) * b) := Real.exp_le_exp.mpr (by linarith)

lemma mass_exp {K J R lam h ℓ cT g a b r Q c2 cM : ℝ}
    (hK : 0 ≤ K) (hJ0 : 0 ≤ J) (hR0 : 0 ≤ R) (hlam : 0 ≤ lam) (hh : 0 ≤ h) (hℓ : 0 ≤ ℓ)
    (hcT : 0 ≤ cT) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hJ1 : J + 1 ≤ 2 * a) (h2R1 : 2 * R + 1 ≤ 5 * r) (hRQ : 2 * R ≤ 4 * Q)
    (haQ : a * (1 + ℓ) ≤ Q) (habg : a * b ≤ g) (hrg : r * g = Q)
    (hc2 : c2 = 2 * cT + 2 * K * (K + 1))
    (hcM : cM = 2 * K * (lam + 1) + 5 * c2 + 4 * (K * lam + h)) :
    K * ((J + 1) * (lam + (1 + ℓ))) +
        (2 * R + 1) * (2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b)) +
        (2 * R) * (K * lam + h) ≤ cM * Q := by
  have ha0 : 0 ≤ a := by linarith
  have s2 : lam + (1 + ℓ) ≤ (lam + 1) * (1 + ℓ) := by linarith [mul_nonneg hlam hℓ]
  have tA : K * ((J + 1) * (lam + (1 + ℓ))) ≤ 2 * K * (lam + 1) * Q := by
    have s1 : (J + 1) * (lam + (1 + ℓ)) ≤ (2 * a) * ((lam + 1) * (1 + ℓ)) :=
      mul_le_mul hJ1 s2 (by linarith) (by linarith)
    have s3 : (2 * a) * ((lam + 1) * (1 + ℓ)) ≤ 2 * (lam + 1) * Q := by
      have := mul_le_mul_of_nonneg_left haQ (by linarith : (0 : ℝ) ≤ 2 * (lam + 1))
      linarith
    have := mul_le_mul_of_nonneg_left (s1.trans s3) hK
    linarith
  have tB : (2 * R + 1) * (2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b)) ≤ 5 * c2 * Q := by
    have u1 : (K * (J + 1)) * ((K + 1) * b) ≤ (K * (2 * a)) * ((K + 1) * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ1 hK)
        (mul_nonneg (by linarith) hb)
    have u3 : (2 * K * (K + 1)) * (a * b) ≤ (2 * K * (K + 1)) * g :=
      mul_le_mul_of_nonneg_left habg (mul_nonneg (mul_nonneg (by norm_num) hK) (by linarith))
    have s2' : 2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b) ≤ c2 * g := by
      rw [hc2]
      linarith
    have s3 : 0 ≤ 2 * (cT * g) + (K * (J + 1)) * ((K + 1) * b) :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hcT hg))
        (mul_nonneg (mul_nonneg hK (by linarith)) (mul_nonneg (by linarith) hb))
    have s4 := mul_le_mul h2R1 s2' s3 (by linarith)
    have s6 : 5 * r * (c2 * g) = 5 * c2 * Q := by rw [← hrg]; ring
    linarith
  have tC : (2 * R) * (K * lam + h) ≤ 4 * (K * lam + h) * Q := by
    have := mul_le_mul_of_nonneg_right hRQ (add_nonneg (mul_nonneg hK hlam) hh)
    linarith
  rw [hcM]
  linarith

lemma S4_bound (K0 J R : ℕ) {a b r Q : ℝ} (hb : 0 ≤ b)
    (hJ1 : (J : ℝ) + 1 ≤ 2 * a) (h2R1 : 2 * (R : ℝ) + 1 ≤ 5 * r) (hrabQ : r * a * b ≤ Q) :
    (Real.exp b ^ ((2 * R + 1) * K0 * (J + 1))) ^ 4 ≤ Real.exp (40 * (K0 : ℝ) * Q) := by
  rw [← pow_mul, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have u1 : (2 * (R : ℝ) + 1) * (K0 : ℝ) * ((J : ℝ) + 1) ≤ 5 * r * (K0 : ℝ) * (2 * a) := by
    have v1 : (2 * (R : ℝ) + 1) * (K0 : ℝ) ≤ 5 * r * (K0 : ℝ) :=
      mul_le_mul_of_nonneg_right h2R1 hK
    exact mul_le_mul v1 hJ1 (by linarith) (mul_nonneg (by linarith : (0 : ℝ) ≤ 5 * r) hK)
  have u3 := mul_le_mul_of_nonneg_right u1 hb
  have u4 := mul_le_mul_of_nonneg_left hrabQ hK
  linarith

lemma M_facts (L : ℝ) (hL : 0 ≤ L) :
    Real.exp (L / 3600) ≤ (⌈Real.exp (L / 3600)⌉₊ : ℝ) ∧
    (⌈Real.exp (L / 3600)⌉₊ : ℝ) ≤ 2 * Real.exp (L / 3600) ∧
    0 < (⌈Real.exp (L / 3600)⌉₊ : ℝ) ∧
    ((⌈Real.exp (L / 3600)⌉₊ : ℕ) : ℝ)⁻¹ ≤ Real.exp (-(L / 3600)) := by
  have hM1 : Real.exp (L / 3600) ≤ (⌈Real.exp (L / 3600)⌉₊ : ℝ) := Nat.le_ceil _
  have hM3 : (⌈Real.exp (L / 3600)⌉₊ : ℝ) < Real.exp (L / 3600) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos (L / 3600)).le
  have h1 : (1 : ℝ) ≤ Real.exp (L / 3600) := Real.one_le_exp (div_nonneg hL (by norm_num))
  refine ⟨hM1, by linarith, lt_of_lt_of_le (Real.exp_pos _) hM1, ?_⟩
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hM1

lemma AB_facts {A B L : ℝ} (hL : 0 ≤ L) (hA : Real.exp (L / 6) ≤ A) (hB : Real.exp (L / 6) ≤ B) :
    0 < A * B ∧ (A * B)⁻¹ ≤ Real.exp (-(L / 3600)) := by
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hB
  refine ⟨mul_pos hApos hBpos, ?_⟩
  rw [Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  calc Real.exp (L / 3600) ≤ Real.exp (L / 6) * Real.exp (L / 6) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ A * B := mul_le_mul hA hB (Real.exp_pos _).le hApos.le

lemma z_le_one (L : ℝ) (hL : 0 ≤ L) : Real.exp (-(L / 3600)) ≤ 1 := by
  have := Real.exp_le_exp.mpr (show -(L / 3600) ≤ 0 by linarith)
  rwa [Real.exp_zero] at this

lemma first_bound {C0 A B L Q K S : ℝ} (M : ℕ) (hC0 : 0 ≤ C0) (hL : 0 ≤ L)
    (hA : Real.exp (L / 6) ≤ A) (hB : Real.exp (L / 6) ≤ B)
    (hM2 : (M : ℝ) ≤ 2 * Real.exp (L / 3600)) (hS0 : 0 ≤ S)
    (hS4 : S ^ 4 ≤ Real.exp (40 * K * Q)) :
    2 * (M : ℝ) * C0 * S ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) ≤
      4 * C0 * Real.exp (-(L / 3600) + 40 * K * Q) := by
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hB
  have hm : 0 < min A B := lt_min hApos hBpos
  have hmin : (min A B) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-(L / 600)) := by
    rw [Real.rpow_def_of_pos hm]
    apply Real.exp_le_exp.mpr
    have h1 : Real.exp (L / 6) ≤ min A B := le_min hA hB
    have h2 : L / 6 ≤ Real.log (min A B) := by
      rw [← Real.log_exp (L / 6)]
      exact Real.log_le_log (Real.exp_pos _) h1
    linarith
  have hS40 : 0 ≤ S ^ 4 := by positivity
  have hm0 : 0 ≤ (min A B) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hm.le _
  have hE0 : 0 ≤ Real.exp (L / 3600) := (Real.exp_pos _).le
  have k1 : 2 * (M : ℝ) * C0 ≤ 2 * (2 * Real.exp (L / 3600)) * C0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 (by norm_num)) hC0
  have k0 : 0 ≤ 2 * (2 * Real.exp (L / 3600)) * C0 :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hE0)) hC0
  have k2 : 2 * (M : ℝ) * C0 * S ^ 4 ≤
      2 * (2 * Real.exp (L / 3600)) * C0 * Real.exp (40 * K * Q) :=
    mul_le_mul k1 hS4 hS40 k0
  have k3 : 2 * (M : ℝ) * C0 * S ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) ≤
      2 * (2 * Real.exp (L / 3600)) * C0 * Real.exp (40 * K * Q) * Real.exp (-(L / 600)) :=
    mul_le_mul k2 hmin hm0 (mul_nonneg k0 (Real.exp_pos _).le)
  have k4 : 2 * (2 * Real.exp (L / 3600)) * C0 * Real.exp (40 * K * Q) * Real.exp (-(L / 600)) =
      4 * C0 * Real.exp (L / 3600 + 40 * K * Q + -(L / 600)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  have k5 : 4 * C0 * Real.exp (L / 3600 + 40 * K * Q + -(L / 600)) ≤
      4 * C0 * Real.exp (-(L / 3600) + 40 * K * Q) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
  exact k3.trans (k4.le.trans k5)

lemma N_one (k : ℕ) {Y b : ℝ} (hY1 : 1 ≤ Y) :
    (1 : ℝ) ≤ ((⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ k : ℕ) : ℝ) := by
  have h0 : 0 < ⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ k :=
    Nat.mul_pos (Nat.ceil_pos.mpr (by linarith)) (pow_pos (Nat.ceil_pos.mpr (Real.exp_pos b)) k)
  have h1 : 1 ≤ ⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ k := Nat.one_le_iff_ne_zero.mpr h0.ne'
  exact_mod_cast h1

lemma mass_nonneg (K0 J R : ℕ) {v0 P T ηm ψm : ℝ} (hv0 : 0 < v0) (hP : 0 ≤ P) (hψm : 0 ≤ ψm) :
    0 ≤ massExpl K0 J R v0 P T ηm ψm := by
  unfold massExpl
  have hvi : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  have h1 : 0 ≤ v0⁻¹ ^ (J + 1) * ((J + 1).factorial : ℝ) :=
    mul_nonneg (pow_nonneg hvi _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (2 * T + 1) ^ 2 * ((K0 : ℝ) * P) ^ (K0 * (J + 1)) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) _)
  have h3 : 0 ≤ v0⁻¹ ^ K0 * (2 * ηm ^ 2 * ψm) :=
    mul_nonneg (pow_nonneg hvi _) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hψm)
  exact mul_nonneg (mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _)) (pow_nonneg h3 _)

lemma N_bound (K0 J : ℕ) {Y a b cθ cN : ℝ} (hY1 : 1 ≤ Y) (hYb : Y ≤ Real.exp (cθ * b))
    (hcθ : 0 ≤ cθ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hJ : (J : ℝ) ≤ a)
    (hcN : cN = 1 + cθ + 6 * (K0 : ℝ)) :
    (((⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0) : ℕ)) : ℝ) ≤ Real.exp (cN * (a * b)) := by
  have hYpos : 0 < Y := by linarith
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have c1 : (⌈Y⌉₊ : ℝ) ≤ Real.exp (1 + cθ * (a * b)) := by
    have h1 := Nat.ceil_lt_add_one hYpos.le
    have h2 : Real.exp (cθ * b) ≤ Real.exp (cθ * (a * b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) ha) hcθ)
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : 1 ≤ Real.exp (cθ * (a * b)) := Real.one_le_exp (mul_nonneg hcθ (by linarith))
    have h5 : 2 * Real.exp (cθ * (a * b)) ≤ Real.exp 1 * Real.exp (cθ * (a * b)) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    rw [Real.exp_add]
    linarith
  have c2 : (⌈Real.exp b⌉₊ : ℝ) ≤ Real.exp (2 * b) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos b).le
    have h2 : (2 : ℝ) ≤ Real.exp b := by have := Real.add_one_le_exp b; linarith
    have h3 : Real.exp b * 2 ≤ Real.exp b * Real.exp b :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    rw [two_mul, Real.exp_add]
    linarith
  have c3 : (⌈Real.exp b⌉₊ : ℝ) ^ (K0 * J + 2 * K0) ≤
      Real.exp (((K0 * J + 2 * K0 : ℕ) : ℝ) * (2 * b)) :=
    P516.pow_le_exp _ (Nat.cast_nonneg _) c2
  have c4 : ((K0 * J + 2 * K0 : ℕ) : ℝ) * (2 * b) ≤ 6 * (K0 : ℝ) * (a * b) := by
    push_cast
    have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    have h1 : (K0 : ℝ) * (J : ℝ) ≤ (K0 : ℝ) * a := mul_le_mul_of_nonneg_left hJ hK
    have h2 : (K0 : ℝ) * 1 ≤ (K0 : ℝ) * a := mul_le_mul_of_nonneg_left ha hK
    have h3 : (K0 : ℝ) * (J : ℝ) + 2 * (K0 : ℝ) ≤ 3 * ((K0 : ℝ) * a) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ 2 * b)
    linarith
  push_cast
  calc (⌈Y⌉₊ : ℝ) * (⌈Real.exp b⌉₊ : ℝ) ^ (K0 * J + 2 * K0)
      ≤ Real.exp (1 + cθ * (a * b)) * Real.exp (6 * (K0 : ℝ) * (a * b)) :=
        mul_le_mul c1 (c3.trans (Real.exp_le_exp.mpr c4)) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (1 + cθ * (a * b) + 6 * (K0 : ℝ) * (a * b)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (cN * (a * b)) := by
        apply Real.exp_le_exp.mpr
        rw [hcN]
        linarith

lemma nb_real {R K n x r : ℝ} (hR0 : 0 ≤ R) (hK0 : 0 ≤ K) (hn0 : 0 ≤ n) (hx1 : 1 ≤ x)
    (h2R1 : 2 * R + 1 ≤ 5 * r) (hr1 : 1 ≤ r) :
    (2 * R + 1) * ((2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1))) + 4 ≤
      (30 * (K + 1) * (256 * n + 1) + 4) * (r * x ^ 2) := by
  have u1 : 2 * x + 1 ≤ 3 * x := by linarith
  have hnx : 0 ≤ n * x := mul_nonneg hn0 (by linarith)
  have u2 : 2 * (256 * n * x + 1) ≤ 2 * ((256 * n + 1) * x) := by linarith
  have p1 : 0 ≤ (2 * x + 1) * (K + 1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ 2 * (256 * n * x + 1) := by linarith
  have u3 : (2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1)) ≤
      (3 * x) * (K + 1) * (2 * ((256 * n + 1) * x)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right u1 (by linarith)) u2 p2
      (mul_nonneg (by linarith) (by linarith))
  have p3 : 0 ≤ (2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1)) := mul_nonneg p1 p2
  have u4 : (2 * R + 1) * ((2 * x + 1) * (K + 1) * (2 * (256 * n * x + 1))) ≤
      (5 * r) * ((3 * x) * (K + 1) * (2 * ((256 * n + 1) * x))) :=
    mul_le_mul h2R1 u3 p3 (by linarith)
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hrx : 1 ≤ r * x ^ 2 := one_le_mul_of_one_le_of_one_le hr1 hx2
  have e : (5 * r) * ((3 * x) * (K + 1) * (2 * ((256 * n + 1) * x))) =
      30 * (K + 1) * (256 * n + 1) * (r * x ^ 2) := by ring
  linarith

lemma nb_bound (ν : ℤ) (K0 R N : ℕ) {r : ℝ} (hN1 : (1 : ℝ) ≤ N)
    (h2R1 : 2 * (R : ℝ) + 1 ≤ 5 * r) (hr1 : 1 ≤ r) :
    ((nbBound ν K0 R N : ℕ) : ℝ) ≤
      (30 * ((K0 : ℝ) + 1) * (256 * |(ν : ℝ)| + 1) + 4) * (r * (N : ℝ) ^ 2) := by
  have hnat : ((ν.natAbs : ℕ) : ℝ) = |(ν : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have key := nb_real (Nat.cast_nonneg R) (Nat.cast_nonneg K0) (abs_nonneg (ν : ℝ)) hN1 h2R1 hr1
  unfold nbBound
  push_cast
  try rw [hnat]
  linarith [key]

lemma nb_exp {Bst r x L ℓ cN a b cB Q : ℝ} (hBst1 : 1 ≤ Bst) (hr0 : 0 ≤ r) (hrL : r ≤ L)
    (hL : L = Real.exp ℓ) (hx1 : 1 ≤ x) (hx : x ≤ Real.exp (cN * (a * b))) (hcN : 0 ≤ cN)
    (hQ1 : 1 ≤ Q) (hℓQ : ℓ ≤ Q) (habQ : a * b ≤ Q)
    (hcB : cB = Real.log Bst + 1 + 2 * cN) :
    Bst * (r * x ^ 2) ≤ Real.exp (cB * Q) := by
  have hx2 : x ^ 2 ≤ Real.exp (2 * cN * (a * b)) := by
    have := P516.pow_le_exp 2 (by linarith) hx
    push_cast at this
    calc x ^ 2 ≤ Real.exp (2 * (cN * (a * b))) := this
      _ = Real.exp (2 * cN * (a * b)) := by ring_nf
  have h1 : Bst * (r * x ^ 2) ≤ Real.exp (Real.log Bst + ℓ + 2 * cN * (a * b)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (show (0 : ℝ) < Bst by linarith), ← hL]
    calc Bst * (r * x ^ 2) = Bst * r * x ^ 2 := by ring
      _ ≤ Bst * L * Real.exp (2 * cN * (a * b)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrL (by linarith)) hx2 (by positivity)
            (mul_nonneg (by linarith) (by linarith))
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hlB : 0 ≤ Real.log Bst := Real.log_nonneg hBst1
  have w1 : Real.log Bst ≤ Real.log Bst * Q := le_mul_of_one_le_right hlB hQ1
  have w3 : 2 * cN * (a * b) ≤ 2 * cN * Q := mul_le_mul_of_nonneg_left habQ (by linarith)
  rw [hcB]
  linarith

lemma slab_final {C0 n K Q cT cB E Cs z L : ℝ} (hC0 : 0 ≤ C0) (hn0 : 0 ≤ n) (hK : 0 ≤ K)
    (hQ1 : 1 ≤ Q) (hcT : 0 ≤ cT) (hcB0 : 0 ≤ cB) (hz : z = Real.exp (-(L / 3600)))
    (hE : E = 40 * K + 2 * cT + cB) (hCs : Cs = 4 * C0 + 48064 * n + 34603008 * n ^ 2 + 15) :
    4 * C0 * Real.exp (-(L / 3600) + 40 * K * Q) +
        z * (48064 * n * Real.exp (cT * Q) + 34603008 * n ^ 2 * Real.exp (cT * Q) ^ 2 +
          15 * Real.exp (cB * Q)) ≤
      z * Real.exp ((Cs + E) * Q) := by
  have hQ0 : 0 ≤ Q := by linarith
  have hz0 : 0 ≤ z := by rw [hz]; exact (Real.exp_pos _).le
  have e1 : Real.exp (-(L / 3600) + 40 * K * Q) = z * Real.exp (40 * K * Q) := by
    rw [Real.exp_add, hz]
  rw [e1]
  have b1 : Real.exp (40 * K * Q) ≤ Real.exp (E * Q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by rw [hE]; linarith) hQ0)
  have b2 : Real.exp (cT * Q) ≤ Real.exp (E * Q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by rw [hE]; linarith) hQ0)
  have b3 : Real.exp (cT * Q) ^ 2 ≤ Real.exp (E * Q) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have h1 : 2 * cT ≤ E := by rw [hE]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hQ0
    linarith
  have b4 : Real.exp (cB * Q) ≤ Real.exp (E * Q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by rw [hE]; linarith) hQ0)
  have hEQ : 0 < Real.exp (E * Q) := Real.exp_pos _
  have b5 : 4 * C0 * Real.exp (40 * K * Q) + (48064 * n * Real.exp (cT * Q) +
      34603008 * n ^ 2 * Real.exp (cT * Q) ^ 2 + 15 * Real.exp (cB * Q)) ≤
      Cs * Real.exp (E * Q) := by
    have q1 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 4 * C0)
    have q2 := mul_le_mul_of_nonneg_left b2 (by linarith : (0 : ℝ) ≤ 48064 * n)
    have q3 := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 34603008 * n ^ 2)
    have q4 := mul_le_mul_of_nonneg_left b4 (by norm_num : (0 : ℝ) ≤ 15)
    rw [hCs]
    linarith
  have b6 : Cs * Real.exp (E * Q) ≤ Real.exp ((Cs + E) * Q) := by
    rw [add_mul, Real.exp_add]
    have hCs0 : 0 ≤ Cs := by rw [hCs]; nlinarith [sq_nonneg n]
    have h1 := Real.add_one_le_exp (Cs * Q)
    have h2 : Cs ≤ Cs * Q := le_mul_of_one_le_right hCs0 hQ1
    have h3 : Cs ≤ Real.exp (Cs * Q) := by linarith
    exact mul_le_mul_of_nonneg_right h3 hEQ.le
  have h7 := mul_le_mul_of_nonneg_left (b5.trans b6) hz0
  linarith

lemma threshold {L θ κ ε ℓ Ctot D Q : ℝ} (hL1 : 1 ≤ L) (hε : 0 < ε)
    (hεdef : ε = (1 - (2 * θ + 3 * κ)) / 2)
    (hℓ : ℓ ≤ L ^ ε / ε) (hQ : Q = L ^ (2 * θ + 3 * κ) * (1 + ℓ)) (hCtot0 : 0 ≤ Ctot)
    (hD : D = Ctot * (1 + 1 / ε)) (hD0 : 0 ≤ D) (hLD : (36000 * D) ^ (1 / ε) ≤ L) :
    Ctot * Q ≤ L / 36000 := by
  have hLpos : 0 < L := by linarith
  have hLε1 : 1 ≤ L ^ ε := Real.one_le_rpow hL1 hε.le
  have h1 : 1 + ℓ ≤ L ^ ε * (1 + 1 / ε) := by
    have : L ^ ε / ε = L ^ ε * (1 / ε) := by ring
    linarith
  have h2 : L ^ (2 * θ + 3 * κ) * L ^ ε * L ^ ε = L := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    have : 2 * θ + 3 * κ + ε + ε = 1 := by rw [hεdef]; ring
    rw [this, Real.rpow_one]
  have h3 : 36000 * D ≤ L ^ ε := by
    have hb0 : 0 ≤ (36000 * D) ^ (1 / ε) := Real.rpow_nonneg (by linarith) _
    have h4 := Real.rpow_le_rpow hb0 hLD hε.le
    rw [← Real.rpow_mul (show (0 : ℝ) ≤ 36000 * D by linarith), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at h4
    exact h4
  have hΛ0 : 0 ≤ L ^ (2 * θ + 3 * κ) := Real.rpow_nonneg hLpos.le _
  have hQle : Q ≤ L ^ (2 * θ + 3 * κ) * L ^ ε * (1 + 1 / ε) := by
    have := mul_le_mul_of_nonneg_left h1 hΛ0
    rw [hQ]
    linarith
  have hΛε : 0 ≤ L ^ (2 * θ + 3 * κ) * L ^ ε := mul_nonneg hΛ0 (Real.rpow_nonneg hLpos.le _)
  calc Ctot * Q ≤ Ctot * (L ^ (2 * θ + 3 * κ) * L ^ ε * (1 + 1 / ε)) :=
        mul_le_mul_of_nonneg_left hQle hCtot0
    _ = D * (L ^ (2 * θ + 3 * κ) * L ^ ε) := by rw [hD]; ring
    _ ≤ (L ^ ε / 36000) * (L ^ (2 * θ + 3 * κ) * L ^ ε) := by
        apply mul_le_mul_of_nonneg_right _ hΛε
        linarith
    _ = (L ^ (2 * θ + 3 * κ) * L ^ ε * L ^ ε) / 36000 := by ring
    _ = L / 36000 := by rw [h2]

end P523

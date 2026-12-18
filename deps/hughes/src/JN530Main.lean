import JN530Sites

/-!
# unit, part 3: the parameters and the proof of `EngineRoot.JointNonvac461` (n21)

Given `Cpos ≥ 1` and `xstar`, take `j = max 5 ⌈xstar⌉₊`, `L = (2^j)^100`, `x = e^L` (so `log x = L`,
`J = ⌊L^{1/100}⌋₊ = 2^j`), the band start `w = m log 2` with `m = 2^{j+8}` (so `e^w = 2^m`,
`e^{2w} = 2^{2m}`, `2 log L = 200 j log 2 ≤ w` and `2w ≤ 2^{j+9} ≤ L^{2/5} = 2^{40j}`), primes
`2^m < b ≤ 2^{m+1}`, `b < a ≤ 2b` (Bertrand) and `J` further primes in `(a, 2^J a] ⊆ (2^m, 2^{2m}]`,
`t = ⌈x⌉₊`, `Y = b`, `d0 = D = ∏ C`, and the two states of `JN530Sites`.
-/

namespace JointNonvac530

open Reg Count Dirty Engine EngineRoot

theorem rpow_hundredth (j : ℕ) : (((2 : ℝ) ^ j) ^ (100 : ℕ)) ^ ((1 : ℝ) / 100) = (2 : ℝ) ^ j := by
  rw [show ((1 : ℝ) / 100) = ((100 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

theorem rpow_twofifths (j : ℕ) :
    (((2 : ℝ) ^ j) ^ (100 : ℕ)) ^ ((2 : ℝ) / 5) = ((2 : ℝ) ^ j) ^ (40 : ℕ) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ j) 100, ← Real.rpow_mul (by positivity)]
  rw [show ((100 : ℕ) : ℝ) * (2 / 5) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem log_Lr (j : ℕ) : Real.log (((2 : ℝ) ^ j) ^ (100 : ℕ)) = 100 * j * Real.log 2 := by
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem exp_w (m : ℕ) : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem exp_2w (m : ℕ) : Real.exp (2 * ((m : ℝ) * Real.log 2)) = (2 : ℝ) ^ (2 * m) := by
  rw [show 2 * ((m : ℝ) * Real.log 2) = ((2 * m : ℕ) : ℝ) * Real.log 2 by push_cast; ring, exp_w]

theorem band_of (m p : ℕ) (hp : p.Prime) (hlo : 2 ^ m < p) (hhi : p ≤ 2 ^ (2 * m)) :
    p ∈ bandW ((m : ℝ) * Real.log 2) := by
  apply mem_bandW _ p hp
  · rw [exp_w]
    exact_mod_cast hlo
  · rw [exp_2w]
    exact_mod_cast hhi

theorem one_le_Dp (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) : 1 ≤ Dp C := by
  unfold Dp
  apply Nat.one_le_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (hC p hp).ne_zero

theorem main : JointNonvac461 := by
  refine ⟨by norm_num, le_refl _, le_refl _, by norm_num, by norm_num, by norm_num, le_refl _,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro z
    unfold nonvacPsi461
    split_ifs <;> norm_num
  · intro z hz
    unfold nonvacPsi461
    rw [if_neg (not_le.mpr hz)]
  intro Cpos hCpos xstar
  -- the scale
  obtain ⟨j, hj5, hjx⟩ : ∃ j : ℕ, 5 ≤ j ∧ xstar ≤ (j : ℝ) :=
    ⟨max 5 ⌈xstar⌉₊, le_max_left _ _,
      (Nat.le_ceil xstar).trans (by exact_mod_cast le_max_right _ _)⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 : ℝ) ^ j) ^ (100 : ℕ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ (j + 8) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (m : ℝ) * Real.log 2 := ⟨_, rfl⟩
  have hlogx : Real.log (Real.exp Lr) = Lr := Real.log_exp Lr
  have hLr1 : (1 : ℝ) ≤ Lr := by
    rw [hLr]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌊Real.log (Real.exp Lr) ^ (1 / 100 : ℝ)⌋₊ := ⟨_, rfl⟩
  have hJ : J = 2 ^ j := by
    rw [hJdef, hlogx, hLr, rpow_hundredth,
      show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  have hm2 : J + 2 ≤ m := by
    rw [hJ, hm, pow_add]
    have := Nat.one_le_two_pow (n := j)
    omega
  have hm8 : 2 ≤ m := by
    rw [hm, pow_add]
    have := Nat.one_le_two_pow (n := j)
    omega
  -- the band conditions
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hstart : 2 * Real.log (Real.log (Real.exp Lr)) ≤ w := by
    rw [hlogx, hLr, log_Lr, hw, hm]
    have hj : (200 : ℝ) * (j : ℝ) ≤ ((2 ^ (j + 8) : ℕ) : ℝ) := by
      have h := Nat.lt_two_pow_self (n := j)
      have : 200 * j ≤ 2 ^ (j + 8) := by
        rw [pow_add]
        omega
      exact_mod_cast this
    nlinarith
  have h2w : 2 * w ≤ Real.log (Real.exp Lr) ^ (2 / 5 : ℝ) := by
    rw [hlogx, hLr, rpow_twofifths, hw, hm]
    have h1 : ((2 ^ (j + 8) : ℕ) : ℝ) * 2 ≤ ((2 : ℝ) ^ j) ^ (40 : ℕ) := by
      rw [← pow_mul]
      push_cast
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h0 : (0 : ℝ) ≤ ((2 ^ (j + 8) : ℕ) : ℝ) := by positivity
    nlinarith
  -- the primes
  obtain ⟨b, hbp, hb1, hb2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (by positivity)
  obtain ⟨a, hap, ha1, ha2⟩ := Nat.exists_prime_lt_and_le_two_mul b hbp.ne_zero
  obtain ⟨C, hCc, hCp⟩ := prime_block J a hap.pos
  have hpow2 : 2 ^ (m + 2) ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha4 : a ≤ 2 ^ (m + 2) := by
    rw [pow_add]
    omega
  have hb_band : b ∈ bandW w := by
    rw [hw]
    apply band_of m b hbp hb1
    have : 2 * 2 ^ m ≤ 2 ^ (m + 2) := by rw [pow_add]; omega
    omega
  have ha_band : a ∈ bandW w := by
    rw [hw]
    exact band_of m a hap (by omega) (by omega)
  have hC_band : C ⊆ bandW w := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hCp p hp
    rw [hw]
    apply band_of m p hpp (by omega)
    calc p ≤ 2 ^ J * a := hhi
      _ ≤ 2 ^ J * 2 ^ (m + 2) := Nat.mul_le_mul_left _ ha4
      _ = 2 ^ (J + (m + 2)) := (pow_add 2 J (m + 2)).symm
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbC : b ∉ C := fun h => absurd (hCp b h).2.1 (by omega)
  have haC : a ∉ C := fun h => absurd (hCp a h).2.1 (lt_irrefl a)
  -- the states
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = ⌈Real.exp Lr⌉₊ := ⟨_, rfl⟩
  have ht : 1 ≤ t := by
    rw [htdef]
    exact Nat.ceil_pos.mpr (Real.exp_pos Lr)
  have hD : 1 ≤ Dp C := one_le_Dp C (fun p hp => (hCp p hp).1)
  have hb2' : 2 ≤ b := hbp.two_le
  obtain ⟨G, hG, hOm, sa, sb, hraw, hbad⟩ :=
    states_exist J w b a t C hb_band ha_band hC_band hCc ha1 ha2 hbC haC ht
      (cmpM1 (Real.log (Real.exp Lr)) 1 (b : ℝ))
  -- the scales
  have hAt : (t : ℝ) ≤ (uQ (Dp C) a b t : ℝ) := by
    exact_mod_cast uQ_ge_t (Dp C) a b t hD hb2' ha1 ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hA : (0 : ℝ) < (uQ (Dp C) a b t : ℝ) := by linarith
  have hB : (0 : ℝ) < ((uQ (Dp C) a b t + 1 : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨n, hndef⟩ :
      ∃ n : ℕ, n = ⌈Real.log (Real.exp Lr) ^ ((2 / 5 : ℝ) + 2 * (1 / 100 : ℝ))⌉₊ := ⟨_, rfl⟩
  have hLpos : 0 < Real.log (Real.exp Lr) := by rw [hlogx]; linarith
  have hy : 0 < Real.log (Real.exp Lr) ^ ((2 / 5 : ℝ) + 2 * (1 / 100 : ℝ)) :=
    Real.rpow_pos_of_pos hLpos _
  have hn1 : 1 ≤ n := by
    rw [hndef]
    exact Nat.ceil_pos.mpr hy
  have hT : (1 : ℝ) ≤ Cpos * (n : ℝ) * (kernW b (Dp C)
      (cmpM1 (Real.log (Real.exp Lr)) 1 (b : ℝ))).d0 *
      (kernW b (Dp C) (cmpM1 (Real.log (Real.exp Lr)) 1 (b : ℝ))).Y := by
    show (1 : ℝ) ≤ Cpos * (n : ℝ) * (Dp C : ℝ) * (b : ℝ)
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h2 : (1 : ℝ) ≤ (Dp C : ℝ) := by exact_mod_cast hD
    have h3 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpos h1) h2) h3
  obtain ⟨Xf, hXf⟩ := root_family (dataW J w) 1 _ _ _ hA hB hT
  have hx1 : (1 : ℝ) ≤ Real.exp Lr := Real.one_le_exp (by linarith)
  have h6 : Real.exp Lr ^ (1 / 6 : ℝ) ≤ Real.exp Lr := by
    calc Real.exp Lr ^ (1 / 6 : ℝ) ≤ Real.exp Lr ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = Real.exp Lr := Real.rpow_one _
  have htx : Real.exp Lr ≤ (t : ℝ) := by
    rw [htdef]
    exact Nat.le_ceil _
  refine ⟨Real.exp Lr, dataW J w, rfl, kernW b (Dp C) (cmpM1 (Real.log (Real.exp Lr)) 1 (b : ℝ)),
    (uQ (Dp C) a b t : ℝ), ((uQ (Dp C) a b t + 1 : ℤ) : ℝ), n, Xf, ?_, ?_, hJdef, hndef, ?_, rfl,
    hn1, ?_, ?_, ?_, hXf, ⟨G, Dp C, hG, hOm, le_rfl, ?_⟩, ⟨sa⟩, ⟨sa, sb, hraw, hbad⟩⟩
  · -- xstar ≤ x
    have hj2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
    have hjL : (2 : ℝ) ^ j ≤ Lr := by
      rw [hLr]
      exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
    have := Real.add_one_le_exp Lr
    linarith
  · -- e ≤ x
    exact Real.exp_le_exp.mpr hLr1
  · -- RootHyp
    refine ⟨⟨fun i => rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl, ?_, ?_, rfl⟩
    · intro i i' h
      exfalso
      have h1 : (i : ℕ) < 1 := i.isLt
      have h2 : (i' : ℕ) < 1 := i'.isLt
      omega
    · intro i
      exact hstart
    · show (J : ℝ) ≤ Real.log (Real.exp Lr) ^ (1 / 100 : ℝ)
      rw [hJdef]
      exact Nat.floor_le (by positivity)
    · show (1 : ℝ) ≤ (b : ℝ)
      exact_mod_cast hbp.one_lt.le
    · show Real.exp w ≤ 1 * (b : ℝ)
      rw [one_mul, hw, exp_w]
      exact_mod_cast hb1.le
    · intro i
      exact h2w
    · show Real.log (b : ℝ) ≤ 1 * Real.log (Real.exp Lr) ^ (2 / 5 : ℝ)
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbp.pos
      have hlogb : Real.log (b : ℝ) ≤ 2 * w :=
        (Real.log_le_iff_le_exp hbpos).mpr (le_of_mem_bandW hb_band)
      rw [one_mul]
      exact hlogb.trans h2w
    · intro z
      show |nonvacEta461 z| ≤ 1
      unfold nonvacEta461
      split_ifs <;> norm_num
    · intro z hz
      show nonvacEta461 z = 0
      unfold nonvacEta461
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases hz with hz | hz <;> linarith
  · -- n ≤ L^(θ+2κ) + 1
    rw [hndef]
    exact (Nat.ceil_lt_add_one hy.le).le
  · -- x^(1/6) ≤ A
    linarith
  · -- x^(1/6) ≤ B
    push_cast
    linarith
  · -- D < 2 d0
    show ((Dp C : ℕ) : ℝ) < 2 * (Dp C : ℝ)
    have h2 : (1 : ℝ) ≤ (Dp C : ℝ) := by exact_mod_cast hD
    linarith

end JointNonvac530

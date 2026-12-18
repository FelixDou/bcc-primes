import L2Lemmas

/-!
(G2) reduced basis and Cramer box, (G3) composition with explicit constants.
Route: b1 = a Q-minimal nonzero vector (exists_min), primitive (min_primitive),
Bezout completion w with det b1 w = 1, size reduction b2 = w - round(ip/Q) * b1.
No "second minimum" and no generation argument is needed: det b1 b2 = 1 over ℤ.
-/

namespace L2

/-- (G2) A reduced, unimodular basis: b1 shortest, |ip b1 b2| <= Q b1 / 2,
Q b1 <= Q b2, and 3 Q(b1) Q(b2) <= 4 / Y^2 (i.e. |b1||b2| <= (2/sqrt 3) covol). -/
theorem reduced_basis {Y : ℝ} (hY : 0 < Y) (a : ℝ) :
    ∃ b1 b2 : ℤ × ℤ, b1 ≠ (0, 0) ∧ det b1 b2 = 1 ∧
      (∀ u : ℤ × ℤ, u ≠ (0, 0) → Q Y a b1 ≤ Q Y a u) ∧
      Q Y a b1 ≤ Q Y a b2 ∧
      |ip Y a b1 b2| ≤ Q Y a b1 / 2 ∧
      3 * (Q Y a b1 * Q Y a b2) ≤ 4 / Y ^ 2 := by
  obtain ⟨b1, hb1, hmin⟩ := exists_min hY a
  have hprim := min_primitive hY a hb1 hmin
  have hbez := Int.gcd_eq_gcd_ab b1.1 b1.2
  rw [hprim] at hbez
  set w : ℤ × ℤ := (-(Int.gcdB b1.1 b1.2), Int.gcdA b1.1 b1.2) with hw
  have hdetw : det b1 w = 1 := by
    show b1.1 * Int.gcdA b1.1 b1.2 - b1.2 * (-(Int.gcdB b1.1 b1.2)) = 1
    push_cast at hbez
    linear_combination -1 * hbez
  have hQ1 := Q_pos hY a hb1
  set m : ℤ := round (ip Y a b1 w / Q Y a b1) with hm
  set b2 : ℤ × ℤ := (w.1 - m * b1.1, w.2 - m * b1.2) with hb2
  have hdet : det b1 b2 = 1 := by
    have : det b1 b2 = det b1 w := by simp only [det, hb2]; ring
    rw [this, hdetw]
  have hb2ne : b2 ≠ (0, 0) := by
    intro h; rw [h] at hdet; simp [det] at hdet
  have hip : ip Y a b1 b2 = ip Y a b1 w - (m : ℝ) * Q Y a b1 := by
    simp only [ip, Q, hb2]; push_cast; ring
  have hred : |ip Y a b1 b2| ≤ Q Y a b1 / 2 := by
    rw [hip]
    have hr := abs_sub_round (ip Y a b1 w / Q Y a b1)
    rw [← hm] at hr
    have e : ip Y a b1 w - (m : ℝ) * Q Y a b1 = (ip Y a b1 w / Q Y a b1 - m) * Q Y a b1 := by
      rw [sub_mul, div_mul_cancel₀ _ hQ1.ne']
    rw [e, abs_mul, abs_of_pos hQ1]
    nlinarith
  have hle12 := hmin b2 hb2ne
  have hlag := lagrange hY.ne' a b1 b2
  rw [hdet] at hlag
  have hQ2 : 0 < Q Y a b2 := Q_pos hY a hb2ne
  have hipsq : (ip Y a b1 b2) ^ 2 ≤ (Q Y a b1 / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hred 2
  have hprod : 3 * (Q Y a b1 * Q Y a b2) ≤ 4 / Y ^ 2 := by
    have e : ((((1 : ℤ) : ℝ)) / Y) ^ 2 = 1 / Y ^ 2 := by rw [Int.cast_one, div_pow, one_pow]
    rw [e] at hlag
    have : (Q Y a b1 / 2) ^ 2 ≤ Q Y a b1 * Q Y a b2 / 4 := by nlinarith
    have h4 : (4 : ℝ) / Y ^ 2 = 4 * (1 / Y ^ 2) := by ring
    rw [h4]; nlinarith
  exact ⟨b1, b2, hb1, hdet, hmin, hle12, hred, hprod⟩

/-- Cramer: with det b1 b2 = 1, v = det(v,b2) b1 + det(b1,v) b2. -/
lemma cramer (b1 b2 v : ℤ × ℤ) (hdet : det b1 b2 = 1) :
    v = (det v b2 * b1.1 + det b1 v * b2.1, det v b2 * b1.2 + det b1 v * b2.2) := by
  unfold det at *
  refine Prod.ext ?_ ?_
  · simp only; linear_combination (-v.1) * hdet
  · simp only; linear_combination (-v.2) * hdet

/-- (G2) Coefficient bound: Q v <= R^2 gives |k1| <= Y R |b2| and |k2| <= Y R |b1|. -/
lemma coeff_bound {Y : ℝ} (hY : 0 < Y) (a : ℝ) (b1 b2 v : ℤ × ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hv : Q Y a v ≤ R ^ 2) :
    |((det v b2 : ℤ) : ℝ)| ≤ Y * R * len Y a b2 ∧ |((det b1 v : ℤ) : ℝ)| ≤ Y * R * len Y a b1 := by
  have hs1 : len Y a b1 ^ 2 = Q Y a b1 := Real.sq_sqrt (Q_nonneg Y a b1)
  have hs2 : len Y a b2 ^ 2 = Q Y a b2 := Real.sq_sqrt (Q_nonneg Y a b2)
  have hl1 : 0 ≤ len Y a b1 := Real.sqrt_nonneg _
  have hl2 : 0 ≤ len Y a b2 := Real.sqrt_nonneg _
  constructor
  · apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hY.le hR) hl2)
    have h := det_sq_le hY a v b2
    have hq2 := Q_nonneg Y a b2
    calc ((det v b2 : ℤ) : ℝ) ^ 2 ≤ Y ^ 2 * (Q Y a v * Q Y a b2) := h
      _ ≤ Y ^ 2 * (R ^ 2 * Q Y a b2) := by gcongr
      _ = (Y * R * len Y a b2) ^ 2 := by rw [mul_pow, mul_pow, hs2]; ring
  · apply abs_le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hY.le hR) hl1)
    have h := det_sq_le hY a b1 v
    have hq1 := Q_nonneg Y a b1
    calc ((det b1 v : ℤ) : ℝ) ^ 2 ≤ Y ^ 2 * (Q Y a b1 * Q Y a v) := h
      _ ≤ Y ^ 2 * (Q Y a b1 * R ^ 2) := by gcongr
      _ = (Y * R * len Y a b1) ^ 2 := by rw [mul_pow, mul_pow, hs1]; ring

/-- The strip {|l| <= Ct Y, |h + l a| <= 16} lies in the Euclidean ball of radius Ct + 16. -/
lemma strip_Q_le {Y a Ct : ℝ} (hY : 0 < Y) (hCt : 0 ≤ Ct) (v : ℤ × ℤ)
    (h1 : |(v.1 : ℝ)| ≤ Ct * Y) (h2 : |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ 16) :
    Q Y a v ≤ (Ct + 16) ^ 2 := by
  have hA : |(v.1 : ℝ) / Y| ≤ Ct := by
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]; exact h1
  have hA2 : ((v.1 : ℝ) / Y) ^ 2 ≤ Ct ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hB2 : ((v.2 : ℝ) + (v.1 : ℝ) * a) ^ 2 ≤ 16 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  unfold Q; nlinarith

/-- (G1 + G2 + G3) Everything B1's first conjunct needs from lattice geometry,
in the frozen forms (LatticeFacts / BoxExists shapes), with C = 4 (Ct+16)^2.
Sharper constants proved on the way: A*A' <= 2 R^2 Y, A <= 2 R Y^0.8,
A'^2 <= 2 R^2 Y, A' >= R, with R = Ct + 16. -/
theorem box {Y a Ct : ℝ} (hY : 1 ≤ Y) (hCt : 0 ≤ Ct) (ht : Test Y a) :
    (∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ (∀ u : ℤ × ℤ, u ≠ (0, 0) → len Y a v ≤ len Y a u) ∧
        Y ^ (-0.8 : ℝ) ≤ len Y a v ∧ len Y a v ≤ 2 * Y ^ (-(1 / 2 : ℝ))) ∧
    ∃ (b1 b2 : ℤ × ℤ) (A A' : ℝ), det b1 b2 = 1 ∧ 1 ≤ A ∧ 1 ≤ A' ∧
      A * A' ≤ 4 * (Ct + 16) ^ 2 * Y ∧
      A ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧ A' ≤ 4 * (Ct + 16) ^ 2 * Y ^ (0.8 : ℝ) ∧
      ∀ v : ℤ × ℤ, |(v.1 : ℝ)| ≤ Ct * Y → |(v.2 : ℝ) + (v.1 : ℝ) * a| ≤ 16 →
        ∃ k1 k2 : ℤ, v = (k1 * b1.1 + k2 * b2.1, k1 * b1.2 + k2 * b2.2) ∧
          |(k1 : ℝ)| ≤ A ∧ |(k2 : ℝ)| ≤ A' := by
  have hY0 : 0 < Y := by linarith
  obtain ⟨b1, b2, hb1, hdet, hmin, hle12, _hred, hprod⟩ := reduced_basis hY0 a
  obtain ⟨u0, hu0, hQu0⟩ := dirichlet hY a
  have hQ1up : Q Y a b1 ≤ 2 / Y := le_trans (hmin u0 hu0) hQu0
  have hlow : Y ^ (-0.8 : ℝ) ≤ len Y a b1 := lower hY ht hb1
  have hYs1 : 1 ≤ Y * len Y a b1 := one_le_Y_mul_len hY a hb1
  set s1 := len Y a b1 with hs1def
  set s2 := len Y a b2 with hs2def
  have hs1sq : s1 ^ 2 = Q Y a b1 := Real.sq_sqrt (Q_nonneg Y a b1)
  have hs2sq : s2 ^ 2 = Q Y a b2 := Real.sq_sqrt (Q_nonneg Y a b2)
  have hs1nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2nn : 0 ≤ s2 := Real.sqrt_nonneg _
  have hs12 : s1 ≤ s2 := Real.sqrt_le_sqrt hle12
  have hp8 : 0 < Y ^ (-0.8 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hs1pos : 0 < s1 := lt_of_lt_of_le hp8 hlow
  -- product of lengths: (s1 s2)^2 = Q1 Q2 <= 4/(3Y^2) <= 4/Y^2, so s1 s2 <= 2/Y
  have hss : s1 * s2 ≤ 2 / Y := by
    have h1 : (s1 * s2) ^ 2 ≤ (2 / Y) ^ 2 := by
      rw [mul_pow, hs1sq, hs2sq, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h4 : (0 : ℝ) ≤ 4 / Y ^ 2 := by positivity
      linarith
    exact le_of_sq_le_sq h1 (by positivity)
  -- the rpow facts
  have hY8 : 1 ≤ Y ^ (0.8 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hinv : Y ^ (-0.8 : ℝ) * Y ^ (0.8 : ℝ) = 1 := by
    rw [← Real.rpow_add hY0]; norm_num
  have hY8Y : Y ≤ (Y ^ (0.8 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    calc Y = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ ((0.8 : ℝ) * ((2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hh : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    rw [show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have e2 : (2 : ℝ) / Y = 2 * (1 / Y) := by ring
  have hYinv : (0 : ℝ) ≤ 1 / Y := by positivity
  set R := Ct + 16 with hR
  have hR16 : 16 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hYR : Y ^ 2 * R ^ 2 * (2 / Y) = 2 * R ^ 2 * Y := by
    rw [mul_div_assoc', div_eq_iff hY0.ne']; ring
  refine ⟨⟨b1, hb1, fun u hu => Real.sqrt_le_sqrt (hmin u hu), hlow, ?_⟩, ?_⟩
  · -- len b1 <= sqrt(2/Y) <= 2 Y^(-1/2)
    show s1 ≤ 2 * Y ^ (-(1 / 2 : ℝ))
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs1sq, mul_pow, hh, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith
  · refine ⟨b1, b2, Y * R * s2, Y * R * s1, hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1 <= A
      have hYs : Y * s1 ≤ Y * s2 := mul_le_mul_of_nonneg_left hs12 hY0.le
      have hYs2 : 1 ≤ Y * s2 := le_trans hYs1 hYs
      nlinarith [mul_le_mul_of_nonneg_left hYs2 hR0]
    · nlinarith [mul_le_mul_of_nonneg_left hYs1 hR0]
    · -- A A' = Y^2 R^2 s1 s2 <= 2 R^2 Y
      have e : Y * R * s2 * (Y * R * s1) = Y ^ 2 * R ^ 2 * (s1 * s2) := by ring
      rw [e]
      have hRY : 0 ≤ R ^ 2 * Y := by positivity
      calc Y ^ 2 * R ^ 2 * (s1 * s2) ≤ Y ^ 2 * R ^ 2 * (2 / Y) := by gcongr
        _ = 2 * R ^ 2 * Y := hYR
        _ ≤ 4 * R ^ 2 * Y := by linarith
    · -- A = Y R s2 <= 2 R / s1 <= 2 R Y^0.8
      have h1 : Y * s2 ≤ 2 / s1 := by
        rw [le_div_iff₀ hs1pos]
        have := hss
        rw [le_div_iff₀ hY0] at this
        calc Y * s2 * s1 = s1 * s2 * Y := by ring
          _ ≤ 2 := this
      have h2 : 2 / s1 ≤ 2 * Y ^ (0.8 : ℝ) := by
        rw [div_le_iff₀ hs1pos]
        have := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 2 * Y ^ (0.8 : ℝ) by positivity)
        linarith
      have h3 : 0 ≤ (4 * R ^ 2 - 2 * R) * Y ^ (0.8 : ℝ) :=
        mul_nonneg (by nlinarith) (by positivity)
      calc Y * R * s2 = R * (Y * s2) := by ring
        _ ≤ R * (2 * Y ^ (0.8 : ℝ)) := mul_le_mul_of_nonneg_left (le_trans h1 h2) hR0
        _ ≤ 4 * R ^ 2 * Y ^ (0.8 : ℝ) := by linarith
    · -- A' = Y R s1, A'^2 = Y^2 R^2 Q1 <= 2 R^2 Y <= (4 R^2 Y^0.8)^2
      apply le_of_sq_le_sq _ (by positivity)
      have hR2 : 2 * R ^ 2 ≤ 16 * R ^ 4 := by
        nlinarith [mul_nonneg (sq_nonneg R) (show (0 : ℝ) ≤ 8 * R ^ 2 - 1 by nlinarith)]
      calc (Y * R * s1) ^ 2 = Y ^ 2 * R ^ 2 * Q Y a b1 := by rw [mul_pow, mul_pow, hs1sq]
        _ ≤ Y ^ 2 * R ^ 2 * (2 / Y) := by gcongr
        _ = 2 * R ^ 2 * Y := hYR
        _ ≤ 16 * R ^ 4 * Y := mul_le_mul_of_nonneg_right hR2 hY0.le
        _ ≤ 16 * R ^ 4 * (Y ^ (0.8 : ℝ)) ^ 2 := by gcongr
        _ = (4 * R ^ 2 * Y ^ (0.8 : ℝ)) ^ 2 := by ring
    · intro v h1 h2
      have hQv := strip_Q_le hY0 hCt v h1 h2
      obtain ⟨c1, c2⟩ := coeff_bound hY0 a b1 b2 v hR0 hQv
      exact ⟨det v b2, det b1 v, cramer b1 b2 v hdet, c1, c2⟩

theorem box2D : Box2D := fun _ _ _ hY hCt ht => box hY hCt ht

theorem pins : Pins := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : Q 1 0 (3, 4) = (5 : ℝ) ^ 2 := by unfold Q; norm_num
    unfold len; rw [h]; exact Real.sqrt_sq (by norm_num)
  · have h : Q 1024 ((1 : ℝ) / 5) (5, -1) = ((5 : ℝ) / 1024) ^ 2 := by unfold Q; norm_num
    unfold len; rw [h]; exact Real.sqrt_sq (by norm_num)
  · decide
  · decide
  · intro h
    have h1 := h 1 le_rfl (by rw [Nat.cast_one]; exact Real.one_le_rpow (by norm_num) (by norm_num))
    have h0 : |((1 : ℕ) : ℝ) * 0 - round (((1 : ℕ) : ℝ) * 0)| = 0 := by simp
    rw [h0] at h1
    linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 1024 by norm_num) (-0.7 : ℝ)]

theorem main : Main := ⟨pins, box2D⟩

end L2

import T4nvData

/-! Goodness (line 655: Test1 = (4.14), Test2 = (4.15) with (eq:sep)) of the two
witness states `stT = (e1, {211,223})` (`r = 1/8`) and `stS = ((447,-3568), {223,227})` (`r = -1/8`).
* `dZ_ge`: `‖x‖ ≥ 1/N` when `x N = m ∈ ℤ` and `N ∤ m`.
* `omission_pair`: the omission products of a two-site group (`K = 1`) are its two primes.
* `rpow02`, `rpow07`: `128^0.2 < 8` and `128^(-0.7) < 1/8`, so Test1 has `ℓ ≤ 7`, and `‖ℓ D/8‖ ≥ 1/8`.
* Test2: for `K = 1` every nonempty `I` is `{0}`, `T_f = Z = 1`; take `E = ∅` (weight `0`); the
 threshold is `100 e^{-log 200} = 1/2`, and `‖(D - D') r‖ = 1/2` for `D ≠ D'`. -/

namespace Dirty
namespace T4nv

open Reg Count

theorem dZ_ge (x : ℝ) (m : ℤ) (N : ℕ) (hN : 0 < N) (hx : x * N = m) (h : ¬ (N:ℤ) ∣ m) :
    1 / (N:ℝ) ≤ dZ x := by
  unfold dZ
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hN0 : (N:ℝ) ≠ 0 := hNr.ne'
  have hne : m - N * round x ≠ 0 := by
    intro h0; apply h; exact ⟨round x, by linarith⟩
  have h1 : (1:ℝ) ≤ |((m - N * round x : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have e : x - round x = ((m - N * round x : ℤ) : ℝ) / N := by
    push_cast
    rw [← hx]
    field_simp
  rw [e, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right h1 hNr.le

theorem r128 : (128:ℝ) = 2 ^ (7:ℝ) := by
  rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num

theorem rpow02 : (128:ℝ) ^ (0.2:ℝ) < 8 := by
  rw [r128, ← Real.rpow_mul (by norm_num), show (8:ℝ) = 2 ^ (3:ℝ) by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

theorem rpow07 : (128:ℝ) ^ (-0.7:ℝ) < 1/8 := by
  rw [r128, ← Real.rpow_mul (by norm_num), show (1/8:ℝ) = 2 ^ (-3:ℝ) by
    rw [Real.rpow_neg (by norm_num), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- The omission products of a group with exactly two sites `a ≠ b` (`K = 1`) are `val a`, `val b`. -/
theorem omission_pair (G : Finset (Site X0)) (a b : Site X0) (hab : a ≠ b)
    (hG : ∀ q, q ∈ G ↔ q = a ∨ q = b) (Dd : ℕ) (h : IsOmission X0 G Dd) :
    Dd = val a ∨ Dd = val b := by
  obtain ⟨o, ho, rfl⟩ := h
  have himg : Finset.univ.image o = {o i0} := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; rw [fin_eq i i0]
    · rintro rfl; exact ⟨i0, rfl⟩
  rw [himg]
  rcases (hG (o i0)).1 (ho i0).1 with h1 | h1
  · right
    have hsd : G \ {o i0} = {b} := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_singleton, hG, h1]
      constructor
      · rintro ⟨h2 | h2, h3⟩
        · exact absurd h2 h3
        · exact h2
      · rintro rfl; exact ⟨Or.inr rfl, fun h => hab h.symm⟩
    rw [hsd, Finset.prod_singleton]
  · left
    have hsd : G \ {o i0} = {a} := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_singleton, hG, h1]
      constructor
      · rintro ⟨h2 | h2, h3⟩
        · exact h2
        · exact absurd h2 h3
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩
    rw [hsd, Finset.prod_singleton]

theorem test1_of (s : State (setup X0)) (a b : Site X0) (hab : a ≠ b)
    (hG : ∀ q, q ∈ grp s ↔ q = a ∨ q = b)
    (hval : (val a = 211 ∨ val a = 223 ∨ val a = 227) ∧ (val b = 211 ∨ val b = 223 ∨ val b = 227))
    (hr : rz X0 s = 1/8 ∨ rz X0 s = -1/8) : Test1 X0 k0 s := by
  unfold Test1
  intro Dd hD _ _ ℓ hℓ1 hℓ
  have hD' : Dd = 211 ∨ Dd = 223 ∨ Dd = 227 := by
    rcases omission_pair _ a b hab hG Dd hD with rfl | rfl
    · exact hval.1
    · exact hval.2
  have hY : k0.Y = 128 := rfl
  rw [hY] at hℓ ⊢
  have hℓ7 : ℓ ≤ 7 := by
    have h8 : (ℓ:ℝ) < 8 := lt_of_le_of_lt hℓ rpow02
    have : ℓ < 8 := by exact_mod_cast h8
    omega
  have hnd : ¬ ((8:ℕ):ℤ) ∣ ((ℓ * Dd : ℕ) : ℤ) := by
    rcases hD' with rfl | rfl | rfl <;> omega
  have key : 1 / ((8:ℕ):ℝ) ≤ dZ (↑ℓ * ↑Dd * rz X0 s) := by
    rcases hr with hr | hr <;> rw [hr]
    · exact dZ_ge _ ((ℓ * Dd : ℕ) : ℤ) 8 (by norm_num) (by push_cast; ring) hnd
    · refine dZ_ge _ (-((ℓ * Dd : ℕ) : ℤ)) 8 (by norm_num) (by push_cast; ring) ?_
      rwa [Int.dvd_neg]
  have h8 : (1:ℝ)/8 ≤ dZ (↑ℓ * ↑Dd * rz X0 s) := by simpa using key
  linarith [rpow07]

theorem test2_of (s : State (setup X0)) (a b : Site X0) (hab : a ≠ b)
    (hG : ∀ q, q ∈ grp s ↔ q = a ∨ q = b)
    (hsep : ∀ Dd Dd' : ℕ, (Dd = val a ∨ Dd = val b) → (Dd' = val a ∨ Dd' = val b) → Dd ≠ Dd' →
      (1:ℝ)/2 ≤ dZ ((((Dd:ℤ):ℝ) - ((Dd':ℤ):ℝ)) * rz X0 s)) : Test2 X0 s := by
  unfold Test2
  intro I hI
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · rw [Finset.sum_empty]; exact (Real.exp_pos _).le
  · intro x hx _ Dd Dd' hD hD' y hy y' hy' hne
    have hI0 : ∀ i, i ∈ I := by
      intro i; obtain ⟨j, hj⟩ := hI; rwa [fin_eq i j]
    have hx1 : ∏ i, x i = 1 := by
      apply Finset.prod_eq_one; intro i _
      have := Fintype.mem_piFinset.1 hx i
      simpa [hI0 i] using this
    have hz1 : ∀ z ∈ ZTuples X0 I (I.max' hI), ∏ i, z i = 1 := by
      intro z hz
      apply Finset.prod_eq_one; intro i _
      have := Fintype.mem_piFinset.1 hz i
      have hne' : ¬ (i ∈ I ∧ i ≠ I.max' hI) := fun h => h.2 (fin_eq _ _)
      simpa [hne'] using this
    rw [hz1 y hy, hz1 y' hy', mul_one, mul_one] at hne
    rw [hz1 y hy, hz1 y' hy', hx1, mul_one, mul_one, Nat.cast_one, mul_one]
    have hw : 100 * Real.exp (-(X0.w (I.max' hI))) = 1/2 := by
      show 100 * Real.exp (-(Real.log 200)) = 1/2
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hw]
    exact hsep Dd Dd' (omission_pair _ a b hab hG Dd hD) (omission_pair _ a b hab hG Dd' hD') hne

theorem memGt (q : (setup X0).S) : q ∈ grp stT ↔ q = s211 ∨ q = s223 := by
  show q ∈ Gt ↔ _
  simp [Gt]

theorem memGs (q : (setup X0).S) : q ∈ grp stS ↔ q = s223 ∨ q = s227 := by
  show q ∈ Gs ↔ _
  simp [Gs]

/-- `‖m/2‖ ≥ 1/2` for odd `m`, in the form Test2 needs. -/
theorem half_of_odd (x : ℝ) (m : ℤ) (hx : x * 2 = m) (hm : m % 2 = 1) : (1:ℝ)/2 ≤ dZ x := by
  have := dZ_ge x m 2 (by norm_num) (by exact_mod_cast hx) (by omega)
  simpa using this

theorem good_T : Good X0 k0 stT := by
  refine ⟨test1_of stT s211 s223 s211_ne_s223 memGt
    ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩ (Or.inl rz_T), ?_⟩
  refine test2_of stT s211 s223 s211_ne_s223 memGt ?_
  intro Dd Dd' hD hD' hne
  rw [rz_T]
  rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
  · exact absurd rfl hne
  · exact half_of_odd _ (-3) (by rw [val_s211, val_s223]; push_cast; ring) (by decide)
  · exact half_of_odd _ 3 (by rw [val_s211, val_s223]; push_cast; ring) (by decide)
  · exact absurd rfl hne

theorem good_S : Good X0 k0 stS := by
  refine ⟨test1_of stS s223 s227 s223_ne_s227 memGs
    ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩ (Or.inr rz_S), ?_⟩
  refine test2_of stS s223 s227 s223_ne_s227 memGs ?_
  intro Dd Dd' hD hD' hne
  rw [rz_S]
  rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
  · exact absurd rfl hne
  · exact half_of_odd _ 1 (by rw [val_s223, val_s227]; push_cast; ring) (by decide)
  · exact half_of_odd _ (-1) (by rw [val_s223, val_s227]; push_cast; ring) (by decide)
  · exact absurd rfl hne

end T4nv
end Dirty

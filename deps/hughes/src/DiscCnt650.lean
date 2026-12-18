import HeadPlan602

/-!
# DiscT0Bound (n83), counting part: a copy of the unit counting file in the fresh namespace
`DiscCnt650`

* `tau_mul_le` : `τ(mn) ≤ τ(m) τ(n)`.
* `tau_aval_le` : `τ(aval a) ≤ 2^K` (K prime coordinates, repeats allowed).
* `count_le` : for coprime `A ≥ 1`, `B`, the number of box positions with `B m k - A r s = 0`
 is at most `∑_{1 ≤ j ≤ T} τ(Aj) τ(Bj)` whenever every `j` with `A j ≤ p q` is `≤ T`.
-/

namespace DiscCnt650

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

theorem tau_mul_le (m n : ℕ) :
    (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem tau_prod_le {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).Prime) : (∏ i ∈ s, f i).divisors.card ≤ 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hp : (f i).Prime := hf i (Finset.mem_insert_self i s)
    have h2 : (f i).divisors.card = 2 := by
      rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]
    have ih' := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    calc ((f i) * ∏ j ∈ s, f j).divisors.card
        ≤ (f i).divisors.card * (∏ j ∈ s, f j).divisors.card := tau_mul_le _ _
      _ ≤ 2 * 2 ^ s.card := by rw [h2]; exact Nat.mul_le_mul_left 2 ih'
      _ = 2 ^ s.card * 2 := by ring

theorem tau_aval_le (X : Data) (a : Tup X) : (aval a).divisors.card ≤ 2 ^ X.K := by
  have hpr : ∀ i ∈ (Finset.univ : Finset (Fin X.K)), ((a i).1).Prime := by
    intro i _
    have h := (a i).2
    simp only [P, Finset.mem_filter] at h
    exact h.2
  have := tau_prod_le (Finset.univ : Finset (Fin X.K)) (fun i => (a i).1) hpr
  simpa [aval] using this

/-- Box positions with determinant zero, for a coprime pair. -/
theorem count_le (A B : ℕ) (hcop : Nat.Coprime A B) (hA : 1 ≤ A) (p q : ℤ) (T : ℕ)
    (hT : ∀ j : ℕ, (A : ℤ) * (j : ℤ) ≤ p * q → j ≤ T) :
    (∑ m ∈ Finset.Icc (1 : ℤ) p, ∑ kk ∈ Finset.Icc (1 : ℤ) q, ∑ r ∈ Finset.Icc (1 : ℤ) p,
      ∑ s ∈ Finset.Icc (1 : ℤ) q,
        (if (B : ℤ) * m * kk - (A : ℤ) * r * s = 0 then (1 : ℝ) else 0)) ≤
    ∑ j ∈ Finset.Icc 1 T, ((A * j).divisors.card : ℝ) * ((B * j).divisors.card : ℝ) := by
  classical
  set box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (1 : ℤ) p ×ˢ (Finset.Icc (1 : ℤ) q ×ˢ (Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (1 : ℤ) q))
    with hbox
  set S := box.filter
    (fun x : ℤ × ℤ × ℤ × ℤ => (B : ℤ) * x.1 * x.2.1 - (A : ℤ) * x.2.2.1 * x.2.2.2 = 0) with hS
  have hsum : (∑ m ∈ Finset.Icc (1 : ℤ) p, ∑ kk ∈ Finset.Icc (1 : ℤ) q, ∑ r ∈ Finset.Icc (1 : ℤ) p,
      ∑ s ∈ Finset.Icc (1 : ℤ) q,
        (if (B : ℤ) * m * kk - (A : ℤ) * r * s = 0 then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    rw [hS, ← Finset.sum_boole, hbox]
    simp only [Finset.sum_product]
  rw [hsum]
  have hApos : (0 : ℤ) < A := by exact_mod_cast hA
  have hcopZ : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  let jf : ℤ × ℤ × ℤ × ℤ → ℕ := fun x => (x.1 * x.2.1).toNat / A
  -- the key facts at a position of S
  have key : ∀ x ∈ S, 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧ 1 ≤ x.2.2.2 ∧
      x.1 * x.2.1 = (A : ℤ) * (jf x : ℤ) ∧ x.2.2.1 * x.2.2.2 = (B : ℤ) * (jf x : ℤ) ∧
      1 ≤ jf x ∧ jf x ≤ T := by
    intro x hx
    rw [hS, Finset.mem_filter, hbox] at hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨hm1, hmp⟩, ⟨hk1, hkq⟩, ⟨hr1, hrp⟩, ⟨hs1, hsq⟩⟩, heq⟩ := hx
    have heq' : (B : ℤ) * (x.1 * x.2.1) = (A : ℤ) * (x.2.2.1 * x.2.2.2) := by linear_combination heq
    have hdvd : (A : ℤ) ∣ x.1 * x.2.1 := by
      have h1 : (A : ℤ) ∣ (B : ℤ) * (x.1 * x.2.1) := ⟨x.2.2.1 * x.2.2.2, heq'⟩
      exact hcopZ.dvd_of_dvd_mul_left h1
    obtain ⟨c, hc⟩ := hdvd
    have hmk : 0 < x.1 * x.2.1 := by positivity
    have hcpos : 0 < c := by
      by_contra h
      have h : c ≤ 0 := not_lt.mp h
      have : (A : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hApos.le h
      linarith
    have hjf : jf x = c.toNat := by
      show (x.1 * x.2.1).toNat / A = c.toNat
      rw [hc]
      have h2 : ((A : ℤ) * c).toNat = A * c.toNat := by
        have h3 : (((A * c.toNat : ℕ) : ℤ)) = (A : ℤ) * c := by
          push_cast
          rw [Int.toNat_of_nonneg hcpos.le]
        rw [← h3, Int.toNat_natCast]
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    have hcj : (jf x : ℤ) = c := by rw [hjf]; exact Int.toNat_of_nonneg hcpos.le
    refine ⟨hm1, hk1, hr1, hs1, by rw [hcj]; exact hc, ?_, ?_, ?_⟩
    · rw [hcj]
      have h1 : (A : ℤ) * (x.2.2.1 * x.2.2.2) = (A : ℤ) * ((B : ℤ) * c) := by
        rw [← heq', hc]; ring
      exact mul_left_cancel₀ hApos.ne' h1
    · have : (1 : ℤ) ≤ (jf x : ℤ) := by rw [hcj]; omega
      exact_mod_cast this
    · apply hT
      rw [hcj, ← hc]
      exact mul_le_mul hmp hkq (by omega) (by omega)
  have hmaps : Set.MapsTo jf (S : Set (ℤ × ℤ × ℤ × ℤ)) (Finset.Icc 1 T : Set ℕ) := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, h1, h2⟩ := key x hx
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨h1, h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply Finset.sum_le_sum
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  let g : ℤ × ℤ × ℤ × ℤ → ℕ × ℕ := fun x => (x.1.toNat, x.2.2.1.toNat)
  have hfib : ∀ x ∈ S.filter (fun x => jf x = j), 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1 ∧
      1 ≤ x.2.2.2 ∧ x.1 * x.2.1 = (A : ℤ) * (j : ℤ) ∧ x.2.2.1 * x.2.2.2 = (B : ℤ) * (j : ℤ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := key x hx.1
    rw [hx.2] at h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hcard : (S.filter (fun x => jf x = j)).card ≤
      ((A * j).divisors ×ˢ (B * j).divisors).card := by
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfib x hx
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors]
      have e1 : ((x.1.toNat : ℕ) : ℤ) = x.1 := Int.toNat_of_nonneg (by omega)
      have e2 : ((x.2.1.toNat : ℕ) : ℤ) = x.2.1 := Int.toNat_of_nonneg (by omega)
      have e3 : ((x.2.2.1.toNat : ℕ) : ℤ) = x.2.2.1 := Int.toNat_of_nonneg (by omega)
      have e4 : ((x.2.2.2.toNat : ℕ) : ℤ) = x.2.2.2 := Int.toNat_of_nonneg (by omega)
      have hA' : A * j = x.1.toNat * x.2.1.toNat := by
        have : ((A * j : ℕ) : ℤ) = ((x.1.toNat * x.2.1.toNat : ℕ) : ℤ) := by
          push_cast; rw [e1, e2, h5]
        exact_mod_cast this
      have hB' : B * j = x.2.2.1.toNat * x.2.2.2.toNat := by
        have : ((B * j : ℕ) : ℤ) = ((x.2.2.1.toNat * x.2.2.2.toNat : ℕ) : ℤ) := by
          push_cast; rw [e3, e4, h6]
        exact_mod_cast this
      have p1 : 0 < x.1.toNat := Int.lt_toNat.mpr (by omega)
      have p2 : 0 < x.2.1.toNat := Int.lt_toNat.mpr (by omega)
      have p3 : 0 < x.2.2.1.toNat := Int.lt_toNat.mpr (by omega)
      have p4 : 0 < x.2.2.2.toNat := Int.lt_toNat.mpr (by omega)
      have hpos1 : 0 < x.1.toNat * x.2.1.toNat := Nat.mul_pos p1 p2
      have hpos2 : 0 < x.2.2.1.toNat * x.2.2.2.toNat := Nat.mul_pos p3 p4
      refine ⟨⟨⟨x.2.1.toNat, hA'⟩, by rw [hA']; exact hpos1.ne'⟩,
        ⟨⟨x.2.2.2.toNat, hB'⟩, by rw [hB']; exact hpos2.ne'⟩⟩
    · intro x hx y hy hxy
      obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hfib x hx
      obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hfib y hy
      simp only [g, Prod.mk.injEq] at hxy
      obtain ⟨h1, h3⟩ := hxy
      have e1 : x.1 = y.1 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) h1
        rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
      have e3 : x.2.2.1 = y.2.2.1 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) h3
        rwa [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h
      have e2 : x.2.1 = y.2.1 := by
        have h : x.1 * x.2.1 = x.1 * y.2.1 := by rw [hx5, e1, hy5]
        exact mul_left_cancel₀ (by omega) h
      have e4 : x.2.2.2 = y.2.2.2 := by
        have h : x.2.2.1 * x.2.2.2 = x.2.2.1 * y.2.2.2 := by rw [hx6, e3, hy6]
        exact mul_left_cancel₀ (by omega) h
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  rw [Finset.card_product] at hcard
  exact_mod_cast hcard

end DiscCnt650

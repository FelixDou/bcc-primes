import Mathlib

/-!
# W578Gen: generic finite bounds behind `EngineEnd.W` (the paper line 1035)

For a finset `A` of naturals and weights `q : ℕ → ℝ`, put
`esum q J A = ∑_{S ⊆ A, |S| = J} ∏_{p ∈ S} q p` and `wJ q J A = J! * esum q J A`.

* `succ_mul_esum` : `(J+1) e_{J+1}(A) = ∑_{p ∈ A} q p * e_J(A \ {p})` (double counting of the pairs
 `(T, p)` with `p ∈ T`, through `S = T \ {p}`).
* `wJ_succ` : hence `w_{J+1}(A) = ∑_{p ∈ A} q p * w_J(A \ {p})`, and `wJ_zero` : `w_0(A) = 1`.
* `wJ_range` : for `q ≥ 0`, `0 ≤ w_J(A) ≤ (∑_A q)^J`.
* `wJ_deficit` : for `q ≥ 0` and `∑_A q ≤ 1`,
 `1 - w_J(A) ≤ J (1 - ∑_A q) + J (J-1)/2 · ∑_A q^2`.
* `one_sub_prod_le_sum` : `1 - ∏ f ≤ ∑ (1 - f)` when `0 ≤ f ≤ 1`.
* `local_bound` : the band factor of `wAB` with `q p = 1/(p V)`, `V = ∑_{p ∈ P} 1/p`.

No hypotheses beyond those displayed.
-/

namespace W578

open Finset

/-- `e_J(A) = ∑_{S ⊆ A, |S| = J} ∏_{p ∈ S} q p`. -/
noncomputable def esum (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ S ∈ A.powersetCard J, ∏ p ∈ S, q p

/-- `w_J(A) = J! · e_J(A)`. -/
noncomputable def wJ (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) : ℝ :=
  (J.factorial : ℝ) * esum q J A

/-- For `p ∈ A`, multiplying the `J`-subsets of `A \ {p}` by `q p` gives the `(J+1)`-subsets of `A`
that contain `p`. -/
theorem mul_esum_erase (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) (p : ℕ) (hp : p ∈ A) :
    q p * esum q J (A.erase p) =
      ∑ T ∈ (A.powersetCard (J + 1)).filter (fun T => p ∈ T), ∏ x ∈ T, q x := by
  unfold esum
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => insert p S) (fun T => T.erase p) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS : p ∉ S := fun h => (Finset.notMem_erase p A) (hS.1 h)
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hp (hS.1.trans (Finset.erase_subset p A)), ?_⟩,
      Finset.mem_insert_self p S⟩
    rw [Finset.card_insert_of_notMem hpS, hS.2]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    simp only [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase p hT.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hT.2, hT.1.2]
    rfl
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS : p ∉ S := fun h => (Finset.notMem_erase p A) (hS.1 h)
    exact Finset.erase_insert hpS
  · intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.insert_erase hT.2
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS : p ∉ S := fun h => (Finset.notMem_erase p A) (hS.1 h)
    rw [Finset.prod_insert hpS]

/-- Double counting: `(J+1) e_{J+1}(A) = ∑_{p ∈ A} q p · e_J(A \ {p})`. -/
theorem succ_mul_esum (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) :
    ((J : ℝ) + 1) * esum q (J + 1) A = ∑ p ∈ A, q p * esum q J (A.erase p) := by
  rw [Finset.sum_congr rfl (fun p hp => mul_esum_erase q J A p hp)]
  rw [Finset.sum_comm' (t' := A.powersetCard (J + 1)) (s' := fun T => T)
    (f := fun _ T => ∏ x ∈ T, q x)]
  · unfold esum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.sum_const, hT.2, nsmul_eq_mul]
    push_cast
    ring
  · intro p T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨_, ⟨hTA, hc⟩, hpT⟩
      exact ⟨hpT, hTA, hc⟩
    · rintro ⟨hpT, hTA, hc⟩
      exact ⟨hTA hpT, ⟨hTA, hc⟩, hpT⟩

theorem wJ_zero (q : ℕ → ℝ) (A : Finset ℕ) : wJ q 0 A = 1 := by
  simp [wJ, esum]

/-- The first-draw recursion `w_{J+1}(A) = ∑_{p ∈ A} q p · w_J(A \ {p})`. -/
theorem wJ_succ (q : ℕ → ℝ) (J : ℕ) (A : Finset ℕ) :
    wJ q (J + 1) A = ∑ p ∈ A, q p * wJ q J (A.erase p) := by
  unfold wJ
  calc (((J + 1).factorial : ℕ) : ℝ) * esum q (J + 1) A
      = (J.factorial : ℝ) * (((J : ℝ) + 1) * esum q (J + 1) A) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
    _ = (J.factorial : ℝ) * ∑ p ∈ A, q p * esum q J (A.erase p) := by
        rw [succ_mul_esum]
    _ = ∑ p ∈ A, q p * ((J.factorial : ℝ) * esum q J (A.erase p)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

/-- `0 ≤ w_J(A) ≤ (∑_A q)^J` for `q ≥ 0`. -/
theorem wJ_range (q : ℕ → ℝ) (hq : ∀ p, 0 ≤ q p) (J : ℕ) :
    ∀ A : Finset ℕ, 0 ≤ wJ q J A ∧ wJ q J A ≤ (∑ p ∈ A, q p) ^ J := by
  induction J with
  | zero =>
    intro A
    simp [wJ_zero]
  | succ J ih =>
    intro A
    rw [wJ_succ]
    constructor
    · exact Finset.sum_nonneg (fun p _ => mul_nonneg (hq p) (ih _).1)
    · calc ∑ p ∈ A, q p * wJ q J (A.erase p)
          ≤ ∑ p ∈ A, q p * (∑ x ∈ A, q x) ^ J := by
            refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ (hq p))
            refine (ih _).2.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => hq x)) ?_ J)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p A)
              (fun x _ _ => hq x)
        _ = (∑ p ∈ A, q p) ^ (J + 1) := by
            rw [← Finset.sum_mul]
            ring

theorem half_coef_nonneg (J : ℕ) : 0 ≤ (J : ℝ) * ((J : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos J with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ J := by exact_mod_cast h
    have h2 : 0 ≤ (J : ℝ) - 1 := by linarith
    have h3 : 0 ≤ (J : ℝ) := by linarith
    have := mul_nonneg h3 h2
    linarith

/-- The deficit bound: for `q ≥ 0` and `∑_A q ≤ 1`,
`1 - w_J(A) ≤ J (1 - ∑_A q) + J (J-1)/2 · ∑_A q^2`. -/
theorem wJ_deficit (q : ℕ → ℝ) (hq : ∀ p, 0 ≤ q p) (J : ℕ) :
    ∀ A : Finset ℕ, (∑ p ∈ A, q p) ≤ 1 →
      1 - wJ q J A ≤ (J : ℝ) * (1 - ∑ p ∈ A, q p) +
        (J : ℝ) * ((J : ℝ) - 1) / 2 * ∑ p ∈ A, q p ^ 2 := by
  induction J with
  | zero =>
    intro A _
    simp [wJ_zero]
  | succ J ih =>
    intro A hA
    rw [wJ_succ]
    have hs0 : 0 ≤ ∑ p ∈ A, q p := Finset.sum_nonneg (fun p _ => hq p)
    have hT0 : 0 ≤ ∑ p ∈ A, q p ^ 2 := Finset.sum_nonneg (fun p _ => sq_nonneg (q p))
    have hc0 := half_coef_nonneg J
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 - (J : ℝ) * (1 - ∑ x ∈ A, q x) -
        (J : ℝ) * ((J : ℝ) - 1) / 2 * ∑ x ∈ A, q x ^ 2 := ⟨_, rfl⟩
    have hstep : ∀ p ∈ A, q p * C - (J : ℝ) * q p ^ 2 ≤ q p * wJ q J (A.erase p) := by
      intro p hpA
      have hsub : ∑ x ∈ A.erase p, q x = (∑ x ∈ A, q x) - q p := by
        rw [← Finset.sum_erase_add A q hpA]
        ring
      have hle : ∑ x ∈ A.erase p, q x ≤ 1 := by
        rw [hsub]
        linarith [hq p]
      have hT' : ∑ x ∈ A.erase p, q x ^ 2 ≤ ∑ x ∈ A, q x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p A)
          (fun x _ _ => sq_nonneg (q x))
      have hih := ih (A.erase p) hle
      rw [hsub] at hih
      have hCp : C - (J : ℝ) * q p ≤ wJ q J (A.erase p) := by
        rw [hC]
        nlinarith [mul_le_mul_of_nonneg_left hT' hc0]
      nlinarith [mul_le_mul_of_nonneg_left hCp (hq p)]
    have hsum := Finset.sum_le_sum hstep
    have hrw : ∑ p ∈ A, (q p * C - (J : ℝ) * q p ^ 2) =
        (∑ p ∈ A, q p) * C - (J : ℝ) * ∑ p ∈ A, q p ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [hrw, hC] at hsum
    push_cast
    have h1s : 0 ≤ 1 - ∑ p ∈ A, q p := sub_nonneg.2 hA
    nlinarith [mul_nonneg (mul_nonneg hJ0 h1s) h1s, mul_nonneg (mul_nonneg hc0 hT0) h1s]

/-- `1 - ∏ f ≤ ∑ (1 - f)` for `0 ≤ f ≤ 1`. -/
theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have h0' : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, f i ≤ 1 := Finset.prod_le_one₀ h0' h1'
    have hih := ih h0' h1'
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hx1 := h1 x (Finset.mem_insert_self x s)
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hP1)]

/-- `∑_B q ≤ q b + ∑_{B \ {b}} q` for `q b ≥ 0`. -/
theorem sum_le_add_sum_erase (q : ℕ → ℝ) (B : Finset ℕ) (b : ℕ) (hb : 0 ≤ q b) :
    ∑ p ∈ B, q p ≤ q b + ∑ p ∈ B.erase b, q p := by
  by_cases h : b ∈ B
  · rw [Finset.add_sum_erase B q h]
  · rw [Finset.erase_eq_of_notMem h]
    linarith

/-- The band factor of `wAB`: for a finset `P` of positive naturals, `a ∈ P`, any `b`, `V = ∑_{p ∈ P} 1/p`
and `w = (V^J)⁻¹ J! ∑_{S ⊆ P \ {a,b}, |S| = J} ∏_{p ∈ S} 1/p`:
`0 ≤ w`, `w ≤ 1` and `1 - w ≤ J (1/(a V) + 1/(b V)) + J (J-1)/2 ∑_{p ∈ P} (1/(p V))^2`. -/
theorem local_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (a b : ℕ) (ha : a ∈ P)
    (J : ℕ) (V : ℝ) (hV : V = ∑ p ∈ P, (1 : ℝ) / p) (w : ℝ)
    (hw : w = (V ^ J)⁻¹ * (J.factorial : ℝ) *
      ∑ S ∈ ((P.erase a).erase b).powersetCard J, ∏ p ∈ S, (1 : ℝ) / p) :
    0 ≤ w ∧ w ≤ 1 ∧
      1 - w ≤ (J : ℝ) * (1 / ((a : ℝ) * V) + 1 / ((b : ℝ) * V)) +
        (J : ℝ) * ((J : ℝ) - 1) / 2 * ∑ p ∈ P, (1 / ((p : ℝ) * V)) ^ 2 := by
  -- positivity of `V`
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Finset.sum_nonneg (fun p _ => by positivity)
  have hVpos : 0 < V := by
    have ha0 : (0 : ℝ) < 1 / (a : ℝ) := by
      have : (0 : ℝ) < a := by exact_mod_cast hP a ha
      positivity
    have hle : (1 : ℝ) / (a : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p :=
      Finset.single_le_sum (f := fun p : ℕ => (1 : ℝ) / p) (fun p _ => by positivity) ha
    rw [hV]
    linarith
  -- the normalized weights
  set q : ℕ → ℝ := fun p => 1 / ((p : ℝ) * V) with hqdef
  have hq : ∀ p, 0 ≤ q p := fun p => by
    simp only [hqdef]
    positivity
  have hqsplit : ∀ p : ℕ, q p = (1 : ℝ) / p * V⁻¹ := fun p => by
    simp only [hqdef]
    rw [one_div, one_div, mul_inv]
  have hsumP : ∑ p ∈ P, q p = 1 := by
    rw [Finset.sum_congr rfl (fun p _ => hqsplit p), ← Finset.sum_mul, ← hV]
    exact mul_inv_cancel₀ hVpos.ne'
  -- the band factor is `w_J` of `A = P \ {a, b}`
  set A := (P.erase a).erase b with hAdef
  have hwJ : w = wJ q J A := by
    rw [hw]
    unfold wJ esum
    rw [mul_comm ((V ^ J)⁻¹), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.prod_congr rfl (fun p _ => hqsplit p), Finset.prod_mul_distrib, Finset.prod_const,
      hS.2, inv_pow]
    ring
  have hAsub : A ⊆ P := (Finset.erase_subset b _).trans (Finset.erase_subset a P)
  have hsA1 : ∑ p ∈ A, q p ≤ 1 := by
    rw [← hsumP]
    exact Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun x _ _ => hq x)
  have hsA0 : 0 ≤ ∑ p ∈ A, q p := Finset.sum_nonneg (fun p _ => hq p)
  have hdef : 1 - ∑ p ∈ A, q p ≤ q a + q b := by
    have h1 : ∑ p ∈ P, q p = q a + ∑ p ∈ P.erase a, q p := (Finset.add_sum_erase P q ha).symm
    have h2 := sum_le_add_sum_erase q (P.erase a) b (hq b)
    rw [hAdef]
    linarith
  have hTA : ∑ p ∈ A, q p ^ 2 ≤ ∑ p ∈ P, q p ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun x _ _ => sq_nonneg (q x))
  obtain ⟨hr0, hr1⟩ := wJ_range q hq J A
  have hdeficit := wJ_deficit q hq J A hsA1
  have hc0 := half_coef_nonneg J
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  refine ⟨?_, ?_, ?_⟩
  · rw [hwJ]
    exact hr0
  · rw [hwJ]
    exact hr1.trans (pow_le_one₀ hsA0 hsA1)
  · rw [hwJ]
    have e1 : (1 / ((a : ℝ) * V) + 1 / ((b : ℝ) * V)) = q a + q b := rfl
    have e2 : ∑ p ∈ P, (1 / ((p : ℝ) * V)) ^ 2 = ∑ p ∈ P, q p ^ 2 := rfl
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hdef hJ0, mul_le_mul_of_nonneg_left hTA hc0]

end W578

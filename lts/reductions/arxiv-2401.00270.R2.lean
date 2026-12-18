import OMAStatements.S_arxiv_2401_00270

/-!
# BCC primes via products of primes in separated intervals

Credit: @FelixDou

References:
* Jones and Zvonkin, INTEGERS 25 (2025), A75, Conjecture 1.
* S. D. Hughes, arXiv:2612.15815v1, Theorem 12, second estimate, and
  the second part of the proof of Corollary 13.

Use K=N+1 prime bands with c=2, theta=1/4, kappa=1/10, and shift 2.
The tuple and interval conventions follow Hughes, ModuliPlan and Moduli2Plan.
Each hypothesis has its own quantifiers. The comparison need only hold for
one choice of K and B. The model estimate holds for each fixed choice.

The full Lean 4.35.0 proof of the same target and all three inputs is at
https://github.com/FelixDou/bcc-primes/tree/e5375e407a71ae5dff319145964d3ca4f54b7e18
See src/BCCAtCofactor.lean for the assembly, src/BCCInfinitude.lean for
the unconditional theorem and evidence/full-audit.log for its axiom audit.
This file is the reduction in the platform toolchain. The analytic
libraries used in the standalone proof are outside its allowed imports.
Paper: https://aixiv.online/abs/2612.07092
-/

namespace OMA.R_arxiv_2401_00270_R2

open Finset Filter
open scoped Classical

/-- A one-sided consequence of Hughes's cofactor estimate at A=2.
The two masks on primes are arbitrary. Proper prime powers are discarded
with an error absorbed in C, as in the proof of his Corollary 13. -/
def H1 : Prop :=
  ∃ (N : ℕ) (B C : ℝ), ∀ᶠ x : ℝ in atTop, ∀ (S T : ℕ → Prop) [DecidablePred S] [DecidablePred T],
    let t (i : Fin (N+1)) := Real.log x ^ (1 / 10 : ℝ) * (16 : ℝ) ^ i.val
    let P (i : Fin (N+1)) := (range (⌊Real.exp (2 * t i)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp (t i) < (q : ℝ))
    let w := Real.log x ^ max B 1
    let M (n : ℕ) := (∏ r ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (r : ℝ) / ((r : ℝ) - 1)) *
      (if ∀ r ∈ n.primeFactors, w < (r : ℝ) then 1 else 0)
    let d (a h : ℕ) := ((a * h : ℕ) : ℤ) - 2
    let Q (a : ℕ) := (Icc 1 (⌊2*x⌋₊ + 2)).filter (fun h : ℕ =>
      h.Prime ∧ T h ∧ x < (d a h : ℝ) ∧ (d a h : ℝ) ≤ 2*x)
    (∑ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
      if ∀ i, S (u i).val then
        let a := ∏ i, (u i).val
        ∑ h ∈ Q a, (M (d a h).toNat -
          (if (d a h).toNat.Prime then Real.log ((d a h).toNat : ℝ) else 0))
      else 0) ≤ C * x / Real.log x ^ 2

/-- A classical lower sieve in the class 3 modulo 4. Only the cofactor h
is required to be prime. The shifted product need only avoid small primes. -/
def H2 : Prop :=
  ∀ (N : ℕ) (B : ℝ), ∃ m : ℝ, 0 < m ∧ ∀ᶠ x : ℝ in atTop,
    let t (i : Fin (N+1)) := Real.log x ^ (1 / 10 : ℝ) * (16 : ℝ) ^ i.val
    let P (i : Fin (N+1)) := (range (⌊Real.exp (2 * t i)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp (t i) < (q : ℝ))
    let w := Real.log x ^ max B 1
    let M (n : ℕ) := (∏ r ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (r : ℝ) / ((r : ℝ) - 1)) *
      (if ∀ r ∈ n.primeFactors, w < (r : ℝ) then 1 else 0)
    let d (a h : ℕ) := ((a * h : ℕ) : ℤ) - 2
    let Q (a : ℕ) := (Icc 1 (⌊2*x⌋₊ + 2)).filter (fun h : ℕ =>
      h.Prime ∧ h % 4 = 3 ∧ x < (d a h : ℝ) ∧ (d a h : ℝ) ≤ 2*x)
    ∀ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
      let a := ∏ i, (u i).val
      m * x / ((a : ℝ) * Real.log x) ≤ ∑ h ∈ Q a, M (d a h).toNat

/-- A weak form of Mertens' estimate in the progression 3 modulo 4. -/
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
    c ≤ ∑ q ∈ (range (⌊Real.exp (2*t)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp t < (q : ℝ)),
      if q % 4 = 3 then (1 : ℝ) / q else 0

/-- Requiring each coordinate separately gives an exact product of harmonic sums. -/
lemma tuple_mass {K : ℕ} (P : Fin K → Finset ℕ) :
    (∑ u : (i : Fin K) → {q : ℕ // q ∈ P i},
      if ∀ i, (u i).val % 4 = 3 then (1 : ℝ) / (↑(∏ i, (u i).val) : ℝ) else 0) =
      ∏ i, ∑ q ∈ P i, if q % 4 = 3 then (1 : ℝ) / q else 0 := by
  let f (i : Fin K) (q : {q : ℕ // q ∈ P i}) : ℝ :=
    if q.val % 4 = 3 then 1 / (q.val : ℝ) else 0
  calc
    _ = ∑ u : (i : Fin K) → {q : ℕ // q ∈ P i}, ∏ i, f i (u i) := by
      apply sum_congr rfl
      intro u _
      unfold f
      rw [Fintype.prod_ite_zero, prod_div_distrib, prod_const_one, Nat.cast_prod]
      split_ifs <;> rfl
    _ = ∏ i, ∑ q, f i q := (Fintype.prod_sum f).symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      exact sum_coe_sort (P i) (fun q : ℕ => if q % 4 = 3 then (1 : ℝ) / q else 0)

/-- All prime divisors are accounted for, including when factors repeat. -/
lemma factors_ok {K : ℕ} (u : Fin K → ℕ) (hp : ∀ i, (u i).Prime)
    (hu : ∀ i, u i % 4 = 3) {h : ℕ} (hh : h.Prime) (hh3 : h % 4 = 3) :
    ∀ q ∈ ((∏ i, u i) * h).primeFactors, q % 4 = 3 := by
  intro q hq
  obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hq'.dvd_mul.mp hd with ha | hb
  · obtain ⟨i, _, hi⟩ := (hq'.prime.dvd_finsetProd_iff u).mp ha
    rw [(Nat.prime_dvd_prime_iff_eq hq' (hp i)).mp hi]
    exact hu i
  · rw [(Nat.prime_dvd_prime_iff_eq hq' hh).mp hb]
    exact hh3

/-- If a cutoff is above every BCC prime, each retained tuple has zero prime weight. -/
lemma no_hits {K : ℕ} {P : Fin K → Finset ℕ}
    (hp : ∀ i, ∀ q ∈ P i, q.Prime)
    {x : ℝ} {b : ℕ} (hbx : (b : ℝ) < x)
    (hn : ¬ ∃ p : ℕ, (p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3) ∧ b < p)
    (u : (i : Fin K) → {q : ℕ // q ∈ P i}) (hu : ∀ i, (u i).val % 4 = 3)
    {h : ℕ} (hh : h.Prime) (hh3 : h % 4 = 3)
    (hx : x < (((((∏ i, (u i).val) * h : ℕ) : ℤ) - 2 : ℤ) : ℝ)) :
    ¬ (((((∏ i, (u i).val) * h : ℕ) : ℤ) - 2 : ℤ).toNat).Prime := by
  let a : ℕ := ∏ i, (u i).val
  have hv : (b : ℤ) < ((a * h : ℕ) : ℤ) - 2 := by exact_mod_cast hbx.trans hx
  intro hprime
  apply hn
  refine ⟨(((a * h : ℕ) : ℤ) - 2).toNat, ⟨hprime, ?_⟩, by omega⟩
  rw [show (((a * h : ℕ) : ℤ) - 2).toNat + 2 = a * h by omega]
  exact factors_ok (fun i => (u i).val) (fun i => hp i _ (u i).property) hu hh hh3

lemma saving {m d x L C : ℝ} (hm : 0 < m) (hd : 0 < d) (hx : 0 < x)
    (hl : 0 < L) (h : C / (m * d) < L) :
    C * x / L ^ 2 < m * x / L * d := by
  have h' := (div_lt_iff₀ (mul_pos hm hd)).mp h
  have hv := mul_lt_mul_of_pos_right h' hx
  field_simp
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The factor restrictions cost a fixed positive proportion for fixed N.
This dominates the extra factor of 1/log x in the comparison error. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2401_00270.main := by
  intro h1 h2 h3
  obtain ⟨N, B, C, hcmp⟩ := h1
  obtain ⟨m, hm, hmodel⟩ := h2 N B
  obtain ⟨c, hc, hband⟩ := h3
  apply Set.infinite_of_forall_exists_gt
  intro b
  by_contra hfinite
  let W (x : ℝ) (i : Fin (N+1)) := Real.log x ^ (1 / 10 : ℝ) * (16 : ℝ) ^ i.val
  let F (v : ℝ) := (range (⌊Real.exp (2*v)⌋₊ + 1)).filter
    (fun q : ℕ => q.Prime ∧ Real.exp v < (q : ℝ))
  have hev : ∀ᶠ x : ℝ in atTop, ∀ i : Fin (N+1),
      c ≤ ∑ q ∈ F (W x i), if q % 4 = 3 then (1 : ℝ)/q else 0 := by
    apply eventually_all.mpr
    intro i
    have hw : Tendsto (fun x => W x i) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 10)).comp
        Real.tendsto_log_atTop).atTop_mul_const (by positivity : (0:ℝ) < 16 ^ i.val)
    exact hw.eventually hband
  obtain ⟨x, he, hlower, ht, hbx, hx, hbig⟩ :=
    (hcmp.and (hmodel.and (hev.and ((eventually_gt_atTop (b : ℝ)).and
      ((eventually_gt_atTop (1 : ℝ)).and
        (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (C / (m * c ^ (N+1)))))))))).exists
  have hx0 : 0 < x := by linarith
  have hL := Real.log_pos hx
  let P (i : Fin (N+1)) := F (W x i)
  have hp : ∀ i, ∀ q ∈ P i, q.Prime := fun _ _ h => (mem_filter.mp h).2.1
  let d (a h : ℕ) := ((a * h : ℕ) : ℤ) - 2
  let Q (a : ℕ) := (Icc 1 (⌊2*x⌋₊ + 2)).filter (fun h : ℕ =>
      h.Prime ∧ h % 4 = 3 ∧ x < (d a h : ℝ) ∧ (d a h : ℝ) ≤ 2*x)
  let w := Real.log x ^ max B 1
  let M (n : ℕ) := (∏ r ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (r : ℝ) / ((r : ℝ) - 1)) *
    (if ∀ r ∈ n.primeFactors, w < (r : ℝ) then 1 else 0)
  have hprod : c ^ (N+1) ≤
      ∏ i, ∑ q ∈ P i, if q % 4 = 3 then (1 : ℝ) / q else 0 := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod (s := (univ : Finset (Fin (N+1)))) (fun _ _ => hc.le)
        (fun i _ => ht i))
  apply (saving hm (pow_pos hc (N+1)) hx0 hL hbig).not_ge
  calc
    _ ≤ m * x / Real.log x *
        (∑ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
          if ∀ i, (u i).val % 4 = 3 then (1 : ℝ) / (↑(∏ i, (u i).val) : ℝ) else 0) := by
      rw [tuple_mass]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (∑ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
        if ∀ i, (u i).val % 4 = 3 then
          let a := ∏ i, (u i).val
          ∑ h ∈ Q a, (M (d a h).toNat -
            (if (d a h).toNat.Prime then Real.log ((d a h).toNat : ℝ) else 0))
        else 0) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro u _
      by_cases hu : ∀ i, (u i).val % 4 = 3
      · rw [if_pos hu, if_pos hu]
        let a := ∏ i, (u i).val
        calc
          _ = m * x / ((a : ℝ) * Real.log x) := by
            dsimp only [a]
            rw [div_mul_div_comm, mul_one, mul_comm (Real.log x)]
          _ ≤ ∑ h ∈ Q a, M (d a h).toNat := hlower u
          _ ≤ _ := by
            apply sum_le_sum
            intro h hh
            obtain ⟨_, hh', hh3, hx', _⟩ := mem_filter.mp hh
            have hnp : ¬ (d a h).toNat.Prime := no_hits hp hbx hfinite u hu hh' hh3 hx'
            rw [if_neg hnp, sub_zero]
      · rw [if_neg hu, if_neg hu, mul_zero]
    _ ≤ _ := he (fun q => q % 4 = 3) (fun q => q % 4 = 3)

end OMA.R_arxiv_2401_00270_R2

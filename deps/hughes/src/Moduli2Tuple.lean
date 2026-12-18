import Moduli2Defs
import ModuliAuxScale
import ModuliSieveCore
import ModuliSieveDecay
import ModuliSieveCombine
import ModuliModelAnalytic1506

/-! Per-tuple sieve for the prime cofactor, with shift 2 and exact upper endpoint. -/
namespace Moduli2Tuple
open Finset Filter ModuliPlan ModuliAuxSieve

abbrev Tuples (N : ℕ) (κ x : ℝ) :=
  (i : Fin (N+1)) → {p : ℕ // p ∈ Moduli.band 2 (w N κ x i)}
noncomputable def tupleProd {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) : ℕ := ∏ i, (a i).val
noncomputable def lo (x : ℝ) (a : ℕ) : ℝ := (x+2)/(a : ℝ)
noncomputable def hi (x : ℝ) (a : ℕ) : ℝ := (2*x+2)/(a : ℝ)
noncomputable def primes (x : ℝ) (a : ℕ) : Finset ℕ := intervalPrimes (lo x a) (hi x a)
def shift (a h : ℕ) : ℤ := (a*h : ℕ)- (2 : ℤ)
noncomputable def siftSet (x : ℝ) (a : ℕ) : Finset ℕ := (primes x a).image fun h => (shift a h).toNat
noncomputable def weight (x : ℝ) (a n : ℕ) : ℝ :=
  ∑ h ∈ primes x a, if (shift a h).toNat = n then Real.log (h : ℝ) else 0
noncomputable def mass (x : ℝ) (a : ℕ) : ℝ := ∑ h ∈ primes x a, Real.log (h : ℝ)
noncomputable def model (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes x a, Moduli.Lw (W B x) (shift a h).toNat
noncomputable def weightedModel (B x : ℝ) (a : ℕ) : ℝ :=
  ∑ h ∈ primes x a, Moduli.Lw (W B x) (shift a h).toNat * Real.log (h : ℝ)

lemma tuple_bounds {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) :
    0 < tupleProd a ∧ Real.exp (sigma N κ x) ≤ (tupleProd a : ℝ) ∧
      (tupleProd a : ℝ) ≤ Real.exp (2*sigma N κ x) := by
  have hm (i : Fin (N+1)) :=
    (ModuliAux.mem_band_iff 2 (w N κ x i) (a i).val).mp (a i).property
  refine ⟨Finset.prod_pos (fun i _ => (hm i).1.pos), ?_, ?_⟩
  · unfold sigma tupleProd
    rw [Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) (fun i _ => (hm i).2.1.le)
  · unfold sigma tupleProd
    rw [Finset.mul_sum, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hm i).2.2)

lemma component_le {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) (i : Fin (N+1)) :
    (a i).val ≤ tupleProd a := by
  apply Nat.le_of_dvd (tuple_bounds a).1
  exact Finset.dvd_prod_of_mem (fun j : Fin (N+1) => (a j).val) (Finset.mem_univ i)

lemma shift_cast (a h : ℕ) : (shift a h : ℝ) = (a : ℝ)*h-2 := by simp [shift]

lemma interval_mem {x : ℝ} {a h : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    h ∈ primes x a ↔ h.Prime ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x := by
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hy : 0 ≤ hi x a := by unfold hi; positivity
  rw [primes, mem_intervalPrimes _ _ hy, lo, hi, shift_cast,
    div_lt_iff₀ har, le_div_iff₀ har]
  constructor <;> rintro ⟨hp,hl,hu⟩ <;> refine ⟨hp, ?_, ?_⟩ <;> nlinarith

lemma shift_pos {x : ℝ} {a h : ℕ} (hx : 0 ≤ x) (ha : 0 < a)
    (hh : h ∈ primes x a) : 0 < shift a h := by
  have hr := (interval_mem hx ha).mp hh
  have : (0 : ℝ) < (shift a h : ℝ) := lt_of_le_of_lt hx hr.2.1
  exact_mod_cast this

lemma lo_hi {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    lo x a ≤ hi x a ∧ hi x a ≤ 2*lo x a ∧ x/(a : ℝ) ≤ lo x a := by
  have har : 0 < (a : ℝ) := by exact_mod_cast ha
  have hl : lo x a * a = x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  have hu : hi x a * a = 2*x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  constructor
  · exact (div_le_div_iff_of_pos_right har).mpr (by linarith)
  constructor
  · apply (mul_le_mul_iff_left₀ har).mp
    nlinarith
  · unfold lo
    exact div_le_div_of_nonneg_right (by linarith) har.le

lemma interval_gap {x : ℝ} {a : ℕ} (ha : 2 < a) : 2*lo x a-1 < hi x a := by
  have har : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hl : lo x a * a = x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  have hu : hi x a * a = 2*x+2 := div_mul_cancel₀ _ (ne_of_gt har)
  have ha2 : (2 : ℝ) < a := by exact_mod_cast ha
  apply (mul_lt_mul_iff_left₀ har).mp
  nlinarith

lemma eventually_sigma_small (N : ℕ) (κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2*sigma N κ x ≤ Real.log x/4 := by
  filter_upwards [ModuliAuxScale.eventually_logY0_le N κ (by norm_num : (0 : ℝ)<3/16)] with x hx
  rw [Y0, Real.log_exp] at hx
  linarith

/-- The tuple-independent interval geometry, including dominance over every band prime. -/
structure Geometry (N : ℕ) (κ B x : ℝ) (a : Tuples N κ x) : Prop where
  x_pos : 0 < x
  log_large : 1 ≤ Real.log x
  a_large : 2 < tupleProd a
  y_lower : Real.exp (Real.log x/2) ≤ lo x (tupleProd a)
  y_two : 2 ≤ lo x (tupleProd a)
  log_lower : Real.log x/2 ≤ Real.log (lo x (tupleProd a))
  log_upper : Real.log (hi x (tupleProd a)) ≤ 2*Real.log x
  y_above_a : (tupleProd a : ℝ) < lo x (tupleProd a)
  a_above_z : (z B x : ℝ) < tupleProd a
  components_z : ∀ i, (z B x : ℝ) < (a i).val
  components_large : ∀ i, 2 < (a i).val

lemma eventually_geometry (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x, Geometry N κ B x a := by
  filter_upwards [eventually_sigma_small N κ,
    ModuliAuxScale.eventually_primes_large N hκ B (2 : ℤ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 (2*Real.log 2))),
    eventually_ge_atTop (4 : ℝ)] with x hs hp hL hx a
  have hL4 : 4 ≤ Real.log x := (le_max_left _ _).trans hL
  have hL2 : 2*Real.log 2 ≤ Real.log x := (le_max_right _ _).trans hL
  have ha := tuple_bounds a
  have har : 0 < (tupleProd a : ℝ) := by exact_mod_cast ha.1
  have hcomp (i : Fin (N+1)) : 2 < (a i).val := by
    have := (hp i (a i).val (a i).property).2
    norm_num at this
    have h4 : 4 < (a i).val := by exact_mod_cast this
    omega
  have ha2 : 2 < tupleProd a := (hcomp 0).trans_le (component_le a 0)
  have haz : (z B x : ℝ) < tupleProd a :=
    (hp 0 (a 0).val (a 0).property).1.trans_le (by exact_mod_cast component_le a 0)
  have hau : (tupleProd a : ℝ) ≤ Real.exp (Real.log x/4) :=
    ha.2.2.trans (Real.exp_le_exp.mpr hs)
  have hex : Real.exp (Real.log x/2) * (tupleProd a : ℝ) ≤ x := by
    calc
      _ ≤ Real.exp (Real.log x/2) * Real.exp (Real.log x/4) :=
        mul_le_mul_of_nonneg_left hau (Real.exp_pos _).le
      _ = Real.exp (Real.log x/2+Real.log x/4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log (by linarith)
  have hy : Real.exp (Real.log x/2) ≤ lo x (tupleProd a) := by
    apply (le_div_iff₀ har).mpr
    linarith
  have hyt : 2 ≤ lo x (tupleProd a) := by
    have ht := Real.exp_le_exp.mpr (show Real.log 2 ≤ Real.log x/2 by linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ)<2)] at ht
    exact ht.trans hy
  have hy0 : 0 < lo x (tupleProd a) := by linarith
  have hlu : Real.log x/2 ≤ Real.log (lo x (tupleProd a)) := by
    simpa using Real.log_le_log (Real.exp_pos _) hy
  have hyy := lo_hi (by linarith : 0 ≤ x) ha.1
  have hyhi0 : 0 < hi x (tupleProd a) := hy0.trans_le hyy.1
  have hyhi : hi x (tupleProd a) ≤ x*x := by
    have ha1 : (1 : ℝ) ≤ tupleProd a := by exact_mod_cast (show 1 ≤ tupleProd a by omega)
    apply (div_le_iff₀ har).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr ha1)]
  have hlu2 : Real.log (hi x (tupleProd a)) ≤ 2*Real.log x := by
    have ht := Real.log_le_log hyhi0 hyhi
    rw [Real.log_mul (by linarith : x ≠ 0) (by linarith : x ≠ 0)] at ht
    linarith
  have haya : (tupleProd a : ℝ) < lo x (tupleProd a) :=
    hau.trans_lt ((Real.exp_lt_exp.mpr (by linarith : Real.log x/4<Real.log x/2)).trans_le hy)
  exact ⟨by linarith, by linarith, ha2, hy, hyt, hlu, hlu2, haya, haz, (fun i => (hp i (a i).val (a i).property).1), hcomp⟩


noncomputable def g : ℕ → ℝ := ModuliAux.sieveG 1 2

lemma g_eq_density : g = density 1 2 := by
  funext q
  by_cases hq : q ∣ 1
  · have hq2 : q ∣ 2 := hq.trans (by norm_num)
    simp [g, ModuliAux.sieveG, density, hq, hq2, Int.natCast_dvd]
  · simp [g, ModuliAux.sieveG, density, hq, Int.natCast_dvd]

lemma g_two : g 2 = 0 := by rw [g_eq_density]; exact ModuliSieveCore.density_two 1 2

lemma g_admissible {q : ℕ} (hq : q.Prime) : 0 ≤ g q ∧ g q < 1 := by
  rw [g_eq_density]
  exact ModuliSieveCore.density_admissible 1 2 hq

lemma g_le {q : ℕ} (hq : 3 ≤ q) : g q ≤ 1/((q : ℝ)-1) := by
  rw [g_eq_density]
  exact ModuliSieveCore.density_le 1 2 hq

lemma g_odd {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : g q = 1/((q : ℝ)-1) := by
  have hnd : ¬ q ∣ 2 := by
    intro hd
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
  simp [g, ModuliAux.sieveG, h2, hnd]

lemma gm_odd {d : ℕ} (hd : Squarefree d) (h2 : ¬ 2 ∣ d) :
    FundLemma.gm g d = 1/(d.totient : ℝ) := by
  have ht : d.totient = ∏ q ∈ d.primeFactors, (q-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
      Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul]
  rw [ht, Nat.cast_prod, FundLemma.gm, one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  rw [g_odd hp (by intro he; subst q; exact h2 (Nat.dvd_of_mem_primeFactors hq)),
    Nat.cast_sub hp.one_le, Nat.cast_one]
  exact one_div _

lemma gm_even {d : ℕ} (hd : d ≠ 0) (h2 : 2 ∣ d) : FundLemma.gm g d = 0 := by
  apply Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hd⟩)
  exact g_two

lemma tuple_not_dvd {N : ℕ} {κ x : ℝ} (a : Tuples N κ x) {q : ℕ} (hq : q.Prime)
    (hne : ∀ i, q ≠ (a i).val) : ¬ q ∣ tupleProd a := by
  intro hd
  obtain ⟨i,_,hi⟩ := (Prime.dvd_finsetProd_iff hq.prime (fun i : Fin (N+1) => (a i).val)).mp hd
  have hp := ((ModuliAux.mem_band_iff _ _ _).mp (a i).property).1
  exact hne i ((Nat.dvd_prime hp).mp hi |>.resolve_left hq.ne_one)

lemma small_not_dvd_tuple {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {q : ℕ} (hq : q.Prime) (hqz : (q : ℝ) < z B x) :
    ¬ q ∣ tupleProd a := by
  apply tuple_not_dvd a hq
  intro i he
  have hz := hs.components_z i
  have : (q : ℝ) = (a i).val := by exact_mod_cast he
  linarith

lemma prime_above_z {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {h : ℕ} (hh : h ∈ primes x (tupleProd a)) :
    h.Prime ∧ (z B x : ℝ) < h ∧ 2 < h := by
  have hi := (mem_intervalPrimes _ _
    (show 0 ≤ hi x (tupleProd a) from
      (by linarith [hs.y_two, (lo_hi hs.x_pos.le (tuple_bounds a).1).1])) h).mp hh
  have hal : (tupleProd a : ℝ) < h := hs.y_above_a.trans hi.2.1
  refine ⟨hi.1, hs.a_above_z.trans hal, ?_⟩
  have ha2 : (2 : ℝ) < tupleProd a := by exact_mod_cast hs.a_large
  exact_mod_cast ha2.trans hal

lemma shift_not_even {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {h : ℕ} (hh : h ∈ primes x (tupleProd a)) :
    ¬ (2 : ℤ) ∣ shift (tupleProd a) h := by
  have ha : ¬ 2 ∣ tupleProd a := tuple_not_dvd a Nat.prime_two (by
    intro i he
    have hi := hs.components_large i
    omega)
  have hhp := prime_above_z hs hh
  have hh2 : ¬ 2 ∣ h := by
    intro hd
    have := (Nat.dvd_prime hhp.1).mp hd
    omega
  have hn : ¬ 2 ∣ tupleProd a * h := fun hd => (Nat.prime_two.dvd_mul.mp hd).elim ha hh2
  simpa [shift] using not_dvd_shift_of_dvd_nu (tupleProd a) 1 h 2 (2 : ℤ)
    Nat.prime_two (by norm_num) (by norm_num) hn

lemma Ad_even_zero {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) {d : ℕ} (hd : 2 ∣ d) :
    FundLemma.Ad (siftSet x (tupleProd a)) (weight x (tupleProd a)) d = 0 := by
  classical
  unfold siftSet weight
  rw [Ad_image_fiber]
  apply Finset.sum_eq_zero
  intro h hh
  have hm := Finset.mem_filter.mp hh
  have hspos := shift_pos hs.x_pos.le (tuple_bounds a).1 hm.1
  have hdiv := (dvd_toNat_iff d _ hspos.le).mp hm.2
  exact (shift_not_even hs hm.1 ((Int.natCast_dvd_natCast.mpr hd).trans hdiv)).elim

/-- Pointwise progression remainders, uniformly before the interval and tuple. -/
lemma pointwise_remainders (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a → ∀ d ∈ FundLemma.lvl (z B x) D,
      |FundLemma.Ad (siftSet x (tupleProd a)) (weight x (tupleProd a)) d -
        mass x (tupleProd a) * FundLemma.gm g d| ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*(d : ℝ) := by
  obtain ⟨C,hC,herror⟩ := APIn_Ad_shift hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs d hd
  have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
  have hqz : ∀ q ∈ d.primeFactors, (q : ℝ) < z B x := (Finset.mem_filter.mp hd).2.2
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hLp : 0 < Real.log x/2 := by linarith [hs.log_large]
  by_cases h2 : 2 ∣ d
  · rw [gm_even hsq.ne_zero h2, Ad_even_zero hs h2]
    simp only [mul_zero, sub_self, abs_zero]
    positivity
  · have hcop : Nat.Coprime d (tupleProd a * 1) := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hqa
      have hqf := Nat.mem_primeFactors.mpr ⟨hq,hqd,hsq.ne_zero⟩
      exact small_not_dvd_tuple hs hq (hqz q hqf) (by simpa using hqa)
    have hc2 : Nat.Coprime d 2 := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hq2
      have hqeq := (Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one
      subst q
      exact h2 hqd
    have hgcd : Int.gcd (d : ℤ) 2 = 1 := by
      simpa [Int.gcd] using hc2.gcd_eq_one
    have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hlog2 : Real.log x/2 ≤ Real.log (hi x (tupleProd a)) :=
      hs.log_lower.trans (Real.log_le_log (by linarith [hs.y_two]) hy12)
    have hno : ∀ h ∈ intervalPrimes (lo x (tupleProd a)) (hi x (tupleProd a)), ¬ h ∣ d := by
      intro h hh hhd
      have hhp := prime_above_z hs hh
      have hpf := Nat.mem_primeFactors.mpr ⟨hhp.1,hhd,hsq.ne_zero⟩
      exact not_lt_of_ge hhp.2.1.le (hqz h hpf)
    have he := herror (tupleProd a) 1 d 2 (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero)
      hcop hgcd (lo x (tupleProd a)) (hi x (tupleProd a)) (Real.log x/2)
      hs.y_two hy12 (by linarith [hs.log_large]) hs.log_lower hlog2
      (by intro h hh; simpa [shift] using (shift_pos hs.x_pos.le (tuple_bounds a).1 hh).le) hno
    rw [gm_odd hsq h2, ← div_eq_mul_one_div]
    unfold siftSet Moduli2Tuple.weight mass
    simpa only [primes, shift, mul_one, mul_assoc, mul_left_comm, mul_comm] using he

lemma remainder_bound (hAP : Moduli.APIn) (A2 : ℝ) (hA2 : 0 < A2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (κ B x D : ℝ) (a : Tuples N κ x),
      Geometry N κ B x a →
      FundLemma.Rem (siftSet x (tupleProd a)) (weight x (tupleProd a))
        (mass x (tupleProd a)) g (z B x) D ≤
          (2*C*hi x (tupleProd a)*(Real.log x/2)^(-A2))*D^(2 : ℕ) := by
  obtain ⟨C,hC,he⟩ := pointwise_remainders hAP A2 hA2
  refine ⟨C,hC,?_⟩
  intro N κ B x D a hs
  apply Rem_le_mul_sq
  · have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
    have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
    exact mul_nonneg (mul_nonneg (by positivity) hy2) (Real.rpow_nonneg (by linarith [hs.log_large]) _)
  · exact he N κ B x D a hs


noncomputable def apExponent (Ks B : ℝ) : ℝ := 2*sieveS Ks*max B 1+3

lemma apExponent_pos {Ks : ℝ} (hKs : 1 ≤ Ks) (B : ℝ) : 0 < apExponent Ks B := by
  have hs := ModuliSieveCore.sieveS_ge hKs
  have hm := le_max_right B (1 : ℝ)
  unfold apExponent
  nlinarith

lemma ap_budget {Ks B x : ℝ} (hKs : 1 ≤ Ks) (hL : 1 ≤ Real.log x) :
    (Real.log x/2)^(-apExponent Ks B)*(sieveD Ks B x)^(2 : ℕ) ≤
      (2 : ℝ)^(apExponent Ks B+2*sieveS Ks)*Real.log x^(-3 : ℝ) := by
  let L := Real.log x
  let s := sieveS Ks
  let m := max B 1
  let A2 := apExponent Ks B
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith [ModuliSieveCore.sieveS_ge hKs]
  have hz0 : 0 ≤ (z B x : ℝ) := Nat.cast_nonneg _
  have hD : (sieveD Ks B x)^(2 : ℕ) ≤ (2 : ℝ)^(2*s)*L^(2*s*m) := by
    calc
      (sieveD Ks B x)^(2 : ℕ) = (z B x : ℝ)^(2*s) := by
        unfold sieveD
        rw [Real.rpow_pow_comm hz0, ← Real.rpow_natCast (z B x : ℝ) 2, ← Real.rpow_mul hz0]
        norm_num
        rfl
      _ ≤ (2*W B x)^(2*s) :=
        Real.rpow_le_rpow hz0 (ModuliSieveDecay.cutoff_le hL).2 (by positivity)
      _ = (2 : ℝ)^(2*s)*L^(2*s*m) := by
        unfold W
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
        rw [show max B 1*(2*s) = 2*s*m by dsimp [m]; ring]
  have he : (L/2)^(-A2) = L^(-A2)*(2 : ℝ)^A2 := by
    rw [Real.div_rpow hL0.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have hp : L^(-A2)*L^(2*s*m) = L^(-3 : ℝ) := by
    rw [← Real.rpow_add hL0]
    congr 1
    dsimp [A2, apExponent, s, m]
    ring
  calc
    (L/2)^(-A2)*(sieveD Ks B x)^2 ≤
        (L^(-A2)*(2 : ℝ)^A2)*((2 : ℝ)^(2*s)*L^(2*s*m)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ((2 : ℝ)^A2*(2 : ℝ)^(2*s))*(L^(-A2)*L^(2*s*m)) := by ring
    _ = (2 : ℝ)^(A2+2*s)*L^(-3 : ℝ) := by rw [hp, Real.rpow_add (by norm_num)]

lemma mass_nonneg (x : ℝ) (a : ℕ) : 0 ≤ mass x a := by
  exact Finset.sum_nonneg (fun h hh => interval_log_nonneg _ _ h hh)

lemma weight_nonneg (x : ℝ) (a n : ℕ) : 0 ≤ weight x a n := by
  apply fiberWeight_nonneg
  exact fun h hh => interval_log_nonneg _ _ h hh

lemma weightedModel_eq {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) (hW : 0 ≤ W B x) :
    weightedModel B x (tupleProd a) =
      cW B x*FundLemma.S (siftSet x (tupleProd a)) (weight x (tupleProd a)) (z B x) := by
  classical
  unfold siftSet Moduli2Tuple.weight
  rw [S_image_fiber, Finset.sum_filter, Finset.mul_sum]
  unfold Moduli2Tuple.weightedModel
  apply Finset.sum_congr rfl
  intro h hh
  have hn : (shift (tupleProd a) h).toNat ≠ 0 := by
    have ht := shift_pos hs.x_pos.le (tuple_bounds a).1 hh
    omega
  have he := ModuliSieveCore.rough_iff B x hW _ hn
  have hc : (∏ q ∈ (Icc 1 ⌊W B x⌋₊).filter Nat.Prime,
      (q : ℝ)/((q : ℝ)-1)) = cW B x := by simp [cW, Moduli.Lw]
  rw [Moduli.Lw, hc]
  simp only [he]
  split_ifs <;> simp_all

/-- The lower sieve with a fixed logarithmic level and an error O(y2 L^-3). -/
theorem sieve (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hBand : Moduli.BandEst)
    (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      Geometry N κ B x a ∧
      mass x (tupleProd a)/2 - E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        weightedModel B x (tupleProd a) := by
  obtain ⟨Ks,hKs,hdim⟩ := ModuliAux.bandEst_implies_dim hBand
  obtain ⟨C,hC,hRem⟩ := remainder_bound hAP (apExponent Ks B) (apExponent_pos hKs B)
  let E : ℝ := 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_geometry N hκ B, ModuliModelAnalytic1506.eventually_logW B]
    with x hgeo hlogW a
  have hs := hgeo a
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hz : 2 ≤ (z B x : ℝ) := by
    unfold z
    push_cast
    linarith [Nat.lt_floor_add_one (W B x), hlogW.1]
  have hR := hRem N κ B x (sieveD Ks B x) a hs
  have hRb : FundLemma.Rem (siftSet x (tupleProd a)) (weight x (tupleProd a))
      (mass x (tupleProd a)) g (z B x) (sieveD Ks B x) ≤
        E*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
    have hb := mul_le_mul_of_nonneg_left (ap_budget hKs hs.log_large (B := B))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hy2)
    dsimp [E]
    calc
      _ ≤ (2*C*hi x (tupleProd a)*(Real.log x/2)^(-apExponent Ks B))*(sieveD Ks B x)^2 := hR
      _ ≤ 2*C*(2 : ℝ)^(apExponent Ks B+2*sieveS Ks)*hi x (tupleProd a)*Real.log x^(-3 : ℝ) := by
        nlinarith only [hb]
  have hX := mass_nonneg x (tupleProd a)
  have hLow := ModuliSieveCore.lower_half hLower hKs hz g
    (fun q hq => g_admissible ((ModuliAux.mem_primesLT_iff _ q).mp hq).1)
    (hdim g g_two (fun q _ hq => g_le hq) (z B x) hz)
    (siftSet x (tupleProd a)) (weight x (tupleProd a)) (mass x (tupleProd a))
    (fun n _ => weight_nonneg x (tupleProd a) n) hX
  have hc := ModuliSieveCore.cW_nonneg B x
  have hV : 1 ≤ cW B x*FundLemma.V g (z B x) := by
    rw [g_eq_density]
    exact ModuliSieveCore.cW_mul_V B x hlogW.1 1 2
  have he := weightedModel_eq hs (by linarith [hlogW.1])
  have hf := ModuliSieveCombine.combine (mass x (tupleProd a)) (FundLemma.V g (z B x))
    (cW B x) (FundLemma.Rem (siftSet x (tupleProd a)) (weight x (tupleProd a))
      (mass x (tupleProd a)) g (z B x) (sieveD Ks B x))
    (FundLemma.S (siftSet x (tupleProd a)) (weight x (tupleProd a)) (z B x))
    (E*hi x (tupleProd a)*Real.log x^(-3 : ℝ)) hc hX hV hLow hRb
  refine ⟨hs,?_⟩
  rw [he]
  convert hf using 1
  ring


/-- At most one integer of the full dyadic interval lies beyond the true endpoint. -/
lemma dyadic_card_le {y v : ℝ} (hy : 2 ≤ y) (hv : 2*y-1 < v)
    (s : Finset ℕ) (hs : ∀ h : ℕ, h ∈ s ↔ h.Prime ∧ y < (h : ℝ) ∧ (h : ℝ) ≤ v) :
    Moduli.dyadicCount y ≤ s.card+1 := by
  classical
  let t := (Icc 1 ⌊2*y⌋₊).filter fun h : ℕ => h.Prime ∧ y < (h : ℝ)
  have hmiss : ∀ h ∈ t \ s, 2*y-1 < (h : ℝ) ∧ (h : ℝ) ≤ 2*y := by
    intro h hh
    obtain ⟨hht,hhs⟩ := Finset.mem_sdiff.mp hh
    obtain ⟨hhI,hhP,hhy⟩ := Finset.mem_filter.mp hht
    have hhu := (Nat.le_floor_iff (by linarith : 0 ≤ 2*y)).mp (Finset.mem_Icc.mp hhI).2
    have hvh : v < (h : ℝ) := by
      by_contra hn
      exact hhs ((hs h).mpr ⟨hhP,hhy,le_of_not_gt hn⟩)
    exact ⟨hv.trans hvh,hhu⟩
  have hcard : (t \ s).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro h hh j hj
    have hhr := hmiss h hh
    have hjr := hmiss j hj
    have hhj : (h : ℝ) < j+1 := by linarith
    have hjh : (j : ℝ) < h+1 := by linarith
    have hhn : h < j+1 := by exact_mod_cast hhj
    have hjn : j < h+1 := by exact_mod_cast hjh
    omega
  have hinter : (t ∩ s).card ≤ s.card := Finset.card_le_card Finset.inter_subset_right
  have heq := Finset.card_sdiff_add_card_inter t s
  change t.card ≤ _
  omega

lemma mass_lower {N : ℕ} {κ B x c : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a)
    (hdy : c*lo x (tupleProd a)/Real.log (lo x (tupleProd a)) ≤
      (Moduli.dyadicCount (lo x (tupleProd a)) : ℝ))
    (hlog : Real.log (lo x (tupleProd a)) ≤ c*lo x (tupleProd a)/2) :
    (c/2)*lo x (tupleProd a) ≤ mass x (tupleProd a) := by
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hcard := dyadic_card_le hs.y_two (interval_gap hs.a_large) (primes x (tupleProd a))
    (fun h => mem_intervalPrimes _ _ hy2 h)
  have hcardR : (Moduli.dyadicCount (lo x (tupleProd a)) : ℝ) ≤
      (primes x (tupleProd a)).card+1 := by exact_mod_cast hcard
  have hlp : 0 < Real.log (lo x (tupleProd a)) := Real.log_pos (by linarith [hs.y_two])
  have hcardlog : ((primes x (tupleProd a)).card : ℝ)*Real.log (lo x (tupleProd a)) ≤
      mass x (tupleProd a) := by
    calc
      _ = ∑ h ∈ primes x (tupleProd a), Real.log (lo x (tupleProd a)) := by simp
      _ ≤ mass x (tupleProd a) := by
        apply Finset.sum_le_sum
        intro h hh
        have hhlo := (mem_intervalPrimes _ _ hy2 h).mp hh
        exact Real.log_le_log (by linarith [hs.y_two]) hhlo.2.1.le
  have he := mul_le_mul_of_nonneg_right (hdy.trans hcardR) hlp.le
  rw [div_mul_cancel₀ _ (ne_of_gt hlp)] at he
  nlinarith

lemma eventually_log_le_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, Real.log y ≤ c*y/2 := by
  filter_upwards [ModuliAuxScale.eventually_mul_log_le_rpow (by norm_num : (0 : ℝ)<1) (2/c)]
    with y hy
  rw [Real.rpow_one] at hy
  have ht := mul_le_mul_of_nonneg_left hy hc.le
  have he : c*((2/c)*Real.log y) = 2*Real.log y := by field_simp
  rw [he] at ht
  linarith

lemma eventually_mass_lower (hDy : Moduli.DyadicIn) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      (c/2)*lo x (tupleProd a) ≤ mass x (tupleProd a) := by
  obtain ⟨c,hc,y0,hdy⟩ := hDy
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (eventually_log_le_linear hc)
  have ht : Tendsto (fun x : ℝ => Real.exp (Real.log x/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_geometry N hκ B, ht.eventually (eventually_ge_atTop (max y0 Y))]
    with x hgeo hx a
  have hs := hgeo a
  exact mass_lower hs
    (hdy _ (((le_max_left _ _).trans hx).trans hs.y_lower))
    (hY _ (((le_max_right _ _).trans hx).trans hs.y_lower))

lemma Lw_nonneg (W0 : ℝ) (n : ℕ) : 0 ≤ Moduli.Lw W0 n := by
  unfold Moduli.Lw
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact div_nonneg (by positivity) (by linarith)
  · split_ifs <;> norm_num

lemma weightedModel_le {N : ℕ} {κ B x : ℝ} {a : Tuples N κ x}
    (hs : Geometry N κ B x a) :
    weightedModel B x (tupleProd a) ≤ 2*Real.log x*model B x (tupleProd a) := by
  classical
  unfold Moduli2Tuple.weightedModel model
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h hh
  have hy12 := (lo_hi hs.x_pos.le (tuple_bounds a).1).1
  have hy2 : 0 ≤ hi x (tupleProd a) := by linarith [hs.y_two]
  have hhu := (mem_intervalPrimes _ _ hy2 h).mp hh
  have hl : Real.log (h : ℝ) ≤ 2*Real.log x :=
    (Real.log_le_log (by exact_mod_cast hhu.1.pos) hhu.2.2).trans hs.log_upper
  exact (mul_le_mul_of_nonneg_left hl (Lw_nonneg _ _)).trans_eq (mul_comm _ _)

/-- Intermediate (i), on the literal prime interval; no cofactor hypothesis is used. -/
theorem lower (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*(x/(tupleProd a : ℝ))/Real.log x ≤ model B x (tupleProd a) := by
  obtain ⟨E,hE,hsieve⟩ := sieve hAP hLower hBand N hκ B
  obtain ⟨c,hc,hmass⟩ := eventually_mass_lower hDy N hκ B
  have hsmall := ModuliModelAnalytic1506.eventually_cW_small B hBand hE
    (by positivity : 0 < c/16)
  have hfinal : ∀ᶠ x : ℝ in atTop, ∀ a : Tuples N κ x,
      (c/16)*(x/(tupleProd a : ℝ))/Real.log x ≤ model B x (tupleProd a) := by
    filter_upwards [hsieve,hmass,hsmall] with x hx hm he a
    obtain ⟨hs,hsiev⟩ := hx a
    have hL : 0 < Real.log x := by linarith [hs.log_large]
    have hlo : 0 ≤ lo x (tupleProd a) := by linarith [hs.y_two]
    have hyy := lo_hi hs.x_pos.le (tuple_bounds a).1
    have hhi : 0 ≤ hi x (tupleProd a) := hlo.trans hyy.1
    have hcoef : E*cW B x*Real.log x^(-3 : ℝ) ≤ c/16 := by
      have hp : Real.log x^(-3 : ℝ) ≤ Real.log x^(-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs.log_large (by norm_num)
      exact (mul_le_mul_of_nonneg_left hp
        (mul_nonneg hE (ModuliSieveCore.cW_nonneg B x))).trans he
    have herr : E*cW B x*hi x (tupleProd a)*Real.log x^(-3 : ℝ) ≤
        (c/8)*lo x (tupleProd a) := by
      have he1 := mul_le_mul_of_nonneg_right hcoef hhi
      have he2 := mul_le_mul_of_nonneg_left hyy.2.1 (show 0 ≤ c/16 by positivity)
      nlinarith only [he1,he2]
    have hmain : (c/8)*lo x (tupleProd a) ≤ weightedModel B x (tupleProd a) := by
      have hmx := hm a
      linarith
    have hwm := weightedModel_le hs
    have hlow : ((c/16)*lo x (tupleProd a))/Real.log x ≤ model B x (tupleProd a) := by
      apply (div_le_iff₀ hL).mpr
      nlinarith only [hmain,hwm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyy.2.2 (show 0 ≤ c/16 by positivity)) hL.le).trans hlow
  obtain ⟨X0,hX0⟩ := eventually_atTop.mp hfinal
  exact ⟨c/16,X0,by positivity,hX0⟩

/-- The normalization used by the module's draft OneTuple statement. -/
theorem lower_normalized (hAP : Moduli.APIn) (hLower : FundLemma.Lower) (hDy : Moduli.DyadicIn)
    (hBand : Moduli.BandEst) (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) :
    ∃ m X0 : ℝ, 0 < m ∧ ∀ x : ℝ, X0 ≤ x → ∀ a : Tuples N κ x,
      m*x/((tupleProd a : ℝ)*Real.log x) ≤ model B x (tupleProd a) := by
  obtain ⟨m,X0,hm,hbound⟩ := lower hAP hLower hDy hBand N hκ B
  refine ⟨m,X0,hm,?_⟩
  intro x hx a
  simpa only [div_mul_eq_div_div, mul_div_assoc] using hbound x hx a


/-- The literal interval equals the module's bounded prime-cofactor support. -/
lemma primes_eq_bounded {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    primes x a = ((Icc 1 (⌊2*x⌋₊+2)).filter fun h : ℕ =>
      h.Prime ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x) := by
  classical
  ext h
  rw [interval_mem hx ha, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hh
    refine ⟨⟨hh.1.one_le,?_⟩,hh⟩
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hpu := hh.2.2
    rw [shift_cast] at hpu
    have hsmall : ((h-2 : ℕ) : ℝ) ≤ 2*x := by
      rw [Nat.cast_sub hh.1.two_le, Nat.cast_ofNat]
      nlinarith [mul_nonneg (sub_nonneg.mpr har) (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have hfloor : h-2 ≤ ⌊2*x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ 2*x)).mpr hsmall
    omega
  · exact fun hh => hh.2

lemma model_eq_bounded {x B : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : 0 < a) :
    model B x a = ∑ h ∈ ((Icc 1 (⌊2*x⌋₊+2)).filter fun h : ℕ =>
      h.Prime ∧ x < (shift a h : ℝ) ∧ (shift a h : ℝ) ≤ 2*x),
      Moduli.Lw (W B x) (shift a h).toNat := by
  unfold model
  rw [primes_eq_bounded hx ha]

end Moduli2Tuple

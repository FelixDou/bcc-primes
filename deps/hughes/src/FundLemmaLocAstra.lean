import FundLemmaPlan

/-!
Proof of the frozen FundLemmaPlan.Localisation (n17), unit.
Adapted from the hosted draft filed on n41; fresh namespace.
The proof imports only the frozen statement module and assumes no other node.

Normalization: ordered primes are indexed starting at 1;
F(m)=log(prefixProd T m), x(m)=log(primeAt T m), A=log D, Z=log z.
The prefix and delta powers have natural exponents (floor division).
The inner exponent in zn uses real division and a real power.
-/

namespace FundLemmaLocAstra

open FundLemma FundLemmaPlan

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

/- List bookkeeping, independent of the analytic argument. -/

lemma ordered_length (T : Finset ℕ) : (ordered T).length = T.card := by
  simp [ordered]

lemma mem_ordered (T : Finset ℕ) (p : ℕ) : p ∈ ordered T ↔ p ∈ T := by
  simp [ordered]

lemma ordered_nodup (T : Finset ℕ) : (ordered T).Nodup := by
  unfold ordered
  exact Finset.sort_nodup _ _

lemma ordered_weakly_decreasing (T : Finset ℕ) :
    (ordered T).Pairwise (fun a b : ℕ => b ≤ a) := by
  unfold ordered
  exact Finset.pairwise_sort T (fun a b => b ≤ a)

lemma pairwise_strict_of_weak_nodup (L : List ℕ) :
    L.Pairwise (fun a b : ℕ => b ≤ a) → L.Nodup →
      L.Pairwise (fun a b : ℕ => b < a) := by
  induction L with
  | nil =>
      intro _ _
      exact List.Pairwise.nil
  | cons a L ih =>
      intro h hn
      rcases List.pairwise_cons.mp h with ⟨ha, ht⟩
      rcases List.nodup_cons.mp hn with ⟨hna, hnt⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih ht hnt⟩
      intro b hb
      have hba : b ≤ a := ha b hb
      have hne : b ≠ a := by
        intro he
        apply hna
        simpa [he] using hb
      omega

lemma ordered_strictly_decreasing (T : Finset ℕ) :
    (ordered T).Pairwise (fun a b : ℕ => b < a) :=
  pairwise_strict_of_weak_nodup (ordered T)
    (ordered_weakly_decreasing T) (ordered_nodup T)

lemma list_getD_mem (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    L.getD i 1 ∈ L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
      cases i with
      | zero => simp
      | succ i =>
          have hi' : i < L.length := by simpa using hi
          have hm := ih i hi'
          simpa using (List.mem_cons_of_mem a hm)

lemma list_getD_antitone (L : List ℕ) :
    L.Pairwise (fun a b : ℕ => b ≤ a) →
      ∀ i j : ℕ, i ≤ j → j < L.length → L.getD j 1 ≤ L.getD i 1 := by
  induction L with
  | nil =>
      intro _ i j _ hj
      simp at hj
  | cons a L ih =>
      intro h i j hij hj
      rcases List.pairwise_cons.mp h with ⟨ha, ht⟩
      cases i with
      | zero =>
          cases j with
          | zero => simp
          | succ j =>
              have hj' : j < L.length := by simpa using hj
              have hmem := list_getD_mem L j hj'
              simpa using (ha (L.getD j 1) hmem)
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              have hij' : i ≤ j := by omega
              have hj' : j < L.length := by simpa using hj
              simpa using (ih ht i j hij' hj')

lemma list_take_prod_succ (L : List ℕ) (m : ℕ) (hm : m < L.length) :
    (L.take (m + 1)).prod = (L.take m).prod * L.getD m 1 := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a L ih =>
      cases m with
      | zero => simp
      | succ m =>
          have hm' : m < L.length := by simpa using hm
          have hh := congrArg (fun k : ℕ => a * k) (ih m hm')
          simpa [Nat.mul_assoc] using hh

lemma prefixProd_zero (T : Finset ℕ) : prefixProd T 0 = 1 := by
  simp [prefixProd]

lemma prefixProd_succ (T : Finset ℕ) (m : ℕ) (hm : m < T.card) :
    prefixProd T (m + 1) = prefixProd T m * (primeAt T (m + 1) : ℝ) := by
  have hm' : m < (ordered T).length := by simpa [ordered_length] using hm
  have hh := congrArg (fun k : ℕ => (k : ℝ))
    (list_take_prod_succ (ordered T) m hm')
  simpa [prefixProd, primeAt] using hh

lemma primeAt_mem (T : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (hmc : m ≤ T.card) :
    primeAt T m ∈ T := by
  have hi : m - 1 < (ordered T).length := by rw [ordered_length]; omega
  have hh := list_getD_mem (ordered T) (m - 1) hi
  exact (mem_ordered T (primeAt T m)).mp (by simpa [primeAt] using hh)

lemma primeAt_antitone (T : Finset ℕ) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ T.card) :
    primeAt T j ≤ primeAt T i := by
  have hidx : i - 1 ≤ j - 1 := by omega
  have hjidx : j - 1 < (ordered T).length := by rw [ordered_length]; omega
  exact list_getD_antitone (ordered T) (ordered_weakly_decreasing T)
    (i - 1) (j - 1) hidx hjidx

lemma primesLT_mem_info {z : ℝ} {p : ℕ} (hp : p ∈ primesLT z) :
    Nat.Prime p ∧ (p : ℝ) < z := by
  rcases Finset.mem_filter.mp hp with ⟨hr, hprime⟩
  have hc : p < ⌈z⌉₊ := Finset.mem_range.mp hr
  refine ⟨hprime, ?_⟩
  exact Nat.lt_ceil.mp hc

lemma primeAt_prime {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : Nat.Prime (primeAt T m) :=
  (primesLT_mem_info (hT (primeAt_mem T m hm hmc))).1

lemma primeAt_bounds {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) :
    2 ≤ (primeAt T m : ℝ) ∧ (primeAt T m : ℝ) < z := by
  have hp := primesLT_mem_info (hT (primeAt_mem T m hm hmc))
  exact ⟨by exact_mod_cast hp.1.two_le, hp.2⟩

lemma primeAt_pos {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : 0 < (primeAt T m : ℝ) := by
  have hp := (primeAt_bounds hT hm hmc).1
  linarith

lemma prefixProd_pos {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z) :
    ∀ m : ℕ, m ≤ T.card → 0 < prefixProd T m := by
  intro m
  induction m with
  | zero => intro _; simp [prefixProd_zero]
  | succ m ih =>
      intro hm
      have hmc : m < T.card := by omega
      rw [prefixProd_succ T m hmc]
      exact mul_pos (ih (by omega)) (primeAt_pos hT (by omega) hm)

lemma cut_pos {beta z : ℝ} {T : Finset ℕ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : 0 < cut beta T m := by
  unfold cut
  exact mul_pos (prefixProd_pos hT m hmc)
    (Real.rpow_pos_of_pos (primeAt_pos hT hm hmc) beta)

/- Passage to one fixed logarithmic normalization. -/

noncomputable def logPrefix (T : Finset ℕ) (m : ℕ) : ℝ :=
  Real.log (prefixProd T m)

noncomputable def logPrime (T : Finset ℕ) (m : ℕ) : ℝ :=
  Real.log (primeAt T m : ℝ)

lemma logPrefix_zero (T : Finset ℕ) : logPrefix T 0 = 0 := by
  simp [logPrefix, prefixProd_zero]

lemma logPrefix_succ {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : m < T.card) :
    logPrefix T (m + 1) = logPrefix T m + logPrime T (m + 1) := by
  unfold logPrefix logPrime
  rw [prefixProd_succ T m hm,
    Real.log_mul (ne_of_gt (prefixProd_pos hT m (by omega)))
      (ne_of_gt (primeAt_pos (m := m + 1) hT (by omega) (by omega)))]

lemma log_cut {beta z : ℝ} {T : Finset ℕ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) :
    Real.log (cut beta T m) = logPrefix T m + beta * logPrime T m := by
  unfold cut logPrefix logPrime
  rw [Real.log_mul (ne_of_gt (prefixProd_pos hT m hmc))
      (ne_of_gt (Real.rpow_pos_of_pos (primeAt_pos hT hm hmc) beta)),
    Real.log_rpow (primeAt_pos hT hm hmc)]

lemma logPrime_antitone {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ T.card) :
    logPrime T j ≤ logPrime T i := by
  apply Real.log_le_log (primeAt_pos hT (by omega) hj)
  exact_mod_cast primeAt_antitone T i j hi hij hj

lemma logPrime_lt_log_z {T : Finset ℕ} {z : ℝ} (hT : T ⊆ primesLT z)
    {m : ℕ} (hm : 1 ≤ m) (hmc : m ≤ T.card) : logPrime T m < Real.log z := by
  exact Real.log_lt_log (primeAt_pos hT hm hmc) (primeAt_bounds hT hm hmc).2

lemma failure_membership {beta D z : ℝ} {n : ℕ} {T : Finset ℕ}
    (hT : T ∈ failures beta D z n) :
    T ⊆ primesLT z ∧ T.card = n ∧ 0 < n ∧ D ≤ cut beta T n ∧
      ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → cut beta T m < D := by
  classical
  rcases Finset.mem_filter.mp hT with ⟨hpow, hn, hfail, hpass⟩
  rcases Finset.mem_powersetCard.mp hpow with ⟨hsub, hcard⟩
  exact ⟨hsub, hcard, hn, hfail, hpass⟩

/-- The whole analytic argument uses this abstract finite log chain. -/
structure LogChain (beta A Z : ℝ) (n : ℕ) (F x : ℕ → ℝ) : Prop where
  positive : 0 < n
  zero : F 0 = 0
  step : ∀ m : ℕ, m < n → F (m + 1) = F m + x (m + 1)
  upper : ∀ m : ℕ, 1 ≤ m → m ≤ n → x m < Z
  antitone : ∀ m : ℕ, 1 ≤ m → m < n → x (m + 1) ≤ x m
  terminal : A ≤ F n + beta * x n
  passed : ∀ m : ℕ, 0 < m → m < n → m % 2 = n % 2 → F m + beta * x m < A

lemma logChain_of_failure {beta D z : ℝ} {n : ℕ} {T : Finset ℕ}
    (hD : 0 < D) (hT : T ∈ failures beta D z n) :
    LogChain beta (Real.log D) (Real.log z) n (logPrefix T) (logPrime T) := by
  rcases failure_membership hT with ⟨hsub, hcard, hn, hfail, hpass⟩
  refine {
    positive := hn
    zero := logPrefix_zero T
    step := ?_
    upper := ?_
    antitone := ?_
    terminal := ?_
    passed := ?_ }
  · intro m hm
    exact logPrefix_succ hsub (by omega)
  · intro m hm hmn
    exact logPrime_lt_log_z hsub hm (by omega)
  · intro m hm hmn
    exact logPrime_antitone hsub hm (by omega) (by omega)
  · have hh := Real.log_le_log hD hfail
    rw [log_cut (beta := beta) (m := n) hsub (by omega) (by omega)] at hh
    exact hh
  · intro m hm hmn hpar
    have hp := hpass m hm hmn hpar
    have hh := Real.log_lt_log (cut_pos (beta := beta) (m := m) hsub (by omega) (by omega)) hp
    rw [log_cut (beta := beta) (m := m) hsub (by omega) (by omega)] at hh
    exact hh

/- The scalar argument. All floor divisions here are natural divisions. -/

lemma rho_positive {beta : ℝ} (hb : 1 < beta) : 0 < rho beta := by
  unfold rho
  exact div_pos (by linarith) (by linarith)

lemma rho_less_one {beta : ℝ} (hb : 1 < beta) : rho beta < 1 := by
  unfold rho
  apply (div_lt_iff₀ (by linarith : 0 < beta + 1)).mpr
  linarith

lemma rho_cancel {beta : ℝ} (hb : 1 < beta) :
    rho beta / (beta - 1) = 1 / (beta + 1) := by
  have hm : beta - 1 ≠ 0 := ne_of_gt (by linarith : 0 < beta - 1)
  have hp : beta + 1 ≠ 0 := ne_of_gt (by linarith : 0 < beta + 1)
  unfold rho
  field_simp [hm, hp]
  <;> ring

/-- The passed test at l-1 gives the linear two-step estimate. -/
lemma log_two_step {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (H : LogChain beta A Z n F x)
    {l : ℕ} (hl : 2 ≤ l) (hln : l < n) (hpar : l % 2 = (n - 1) % 2) :
    F l < rho beta * F (l - 2) + (1 - rho beta) * A := by
  have hp : 0 < beta + 1 := by linarith
  have eprev : l - 2 + 1 = l - 1 := by omega
  have elast : l - 1 + 1 = l := by omega
  have hprev : F (l - 1) = F (l - 2) + x (l - 1) := by
    simpa only [eprev] using H.step (l - 2) (by omega)
  have hlast : F l = F (l - 1) + x l := by
    simpa only [elast] using H.step (l - 1) (by omega)
  have hant : x l ≤ x (l - 1) := by
    simpa only [elast] using H.antitone (l - 1) (by omega) (by omega)
  have hpass : F (l - 1) + beta * x (l - 1) < A :=
    H.passed (l - 1) (by omega) (by omega) (by omega)
  have hcut : F (l - 2) + (beta + 1) * x (l - 1) < A := by
    linarith
  have hx : x (l - 1) < (A - F (l - 2)) / (beta + 1) := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith [hcut]
  have hprod : F l ≤ F (l - 2) + 2 * x (l - 1) := by linarith
  have htwo := mul_lt_mul_of_pos_left hx (by norm_num : (0 : ℝ) < 2)
  have hid : F (l - 2) + 2 * ((A - F (l - 2)) / (beta + 1)) =
      rho beta * F (l - 2) + (1 - rho beta) * A := by
    unfold rho
    field_simp [ne_of_gt hp]
    <;> ring
  calc
    F l ≤ F (l - 2) + 2 * x (l - 1) := hprod
    _ < F (l - 2) + 2 * ((A - F (l - 2)) / (beta + 1)) := by linarith
    _ = rho beta * F (l - 2) + (1 - rho beta) * A := hid

lemma prefix_log_bound {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (hZ : 0 < Z) (H : LogChain beta A Z n F x) :
    ∀ l : ℕ, 1 ≤ l → l < n → l % 2 = (n - 1) % 2 →
      F l < A - (A - Z) * rho beta ^ (l / 2) := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
      intro hl hln hpar
      by_cases h1 : l = 1
      · subst l
        calc
          F 1 = x 1 := by simpa [H.zero] using H.step 0 (by omega)
          _ < Z := H.upper 1 (by omega) (by omega)
          _ = A - (A - Z) * rho beta ^ ((1 : ℕ) / 2) := by norm_num <;> ring
      have hl2 : 2 ≤ l := by omega
      have hrec := log_two_step hb H hl2 hln hpar
      by_cases h2 : l = 2
      · subst l
        have hrec' : F 2 < (1 - rho beta) * A := by simpa [H.zero] using hrec
        have hrZ : 0 < rho beta * Z := mul_pos (rho_positive hb) hZ
        have hid : A - (A - Z) * rho beta ^ ((2 : ℕ) / 2) =
            (1 - rho beta) * A + rho beta * Z := by norm_num <;> ring
        rw [hid]
        linarith
      have hih : F (l - 2) < A - (A - Z) * rho beta ^ ((l - 2) / 2) :=
        ih (l - 2) (by omega) (by omega) (by omega) (by omega)
      have hscaled := mul_lt_mul_of_pos_left hih (rho_positive hb)
      have he : l / 2 = (l - 2) / 2 + 1 := by omega
      calc
        F l < rho beta * F (l - 2) + (1 - rho beta) * A := hrec
        _ < rho beta * (A - (A - Z) * rho beta ^ ((l - 2) / 2)) +
            (1 - rho beta) * A := by linarith
        _ = A - (A - Z) * rho beta ^ (l / 2) := by rw [he, pow_succ] <;> ring

lemma delta_log_bound {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (hZ : 0 < Z) (H : LogChain beta A Z n F x) :
    (A - Z) / (beta - 1) * rho beta ^ ((n + 1) / 2) < x n := by
  have hp : 0 < beta + 1 := by linarith
  have hprev : F (n - 1) < A - (A - Z) * rho beta ^ ((n - 1) / 2) := by
    by_cases hn : n = 1
    · subst n
      calc
        F 0 = 0 := H.zero
        _ < Z := hZ
        _ = A - (A - Z) * rho beta ^ (((1 : ℕ) - 1) / 2) := by norm_num <;> ring
    · exact prefix_log_bound hb hZ H (n - 1) (by have := H.positive; omega)
        (by have := H.positive; omega) rfl
  have en : n - 1 + 1 = n := by have := H.positive; omega
  have hstep : F n = F (n - 1) + x n := by
    simpa only [en] using H.step (n - 1) (by have := H.positive; omega)
  have hnum : (A - Z) * rho beta ^ ((n - 1) / 2) < (beta + 1) * x n := by
    linarith [H.terminal]
  have hquot : ((A - Z) * rho beta ^ ((n - 1) / 2)) / (beta + 1) < x n := by
    apply (div_lt_iff₀ hp).mpr
    nlinarith [hnum]
  have he : (n + 1) / 2 = (n - 1) / 2 + 1 := by have := H.positive; omega
  calc
    (A - Z) / (beta - 1) * rho beta ^ ((n + 1) / 2) =
        (A - Z) * rho beta ^ ((n - 1) / 2) * (rho beta / (beta - 1)) := by
          rw [he, pow_succ]
          ring
    _ = ((A - Z) * rho beta ^ ((n - 1) / 2)) / (beta + 1) := by
          rw [rho_cancel hb]
          ring
    _ < x n := hquot

/-- The elementary comparison needed for the odd parity. -/
lemma sqrt_rho_le {beta : ℝ} (hb : 1 < beta) :
    Real.sqrt (rho beta) ≤ beta / (beta + 1) := by
  have hp : 0 < beta + 1 := by linarith
  have hbeta : 0 < beta := by linarith
  have hq : 0 < beta / (beta + 1) := div_pos hbeta hp
  have hid : (beta / (beta + 1)) ^ 2 - rho beta = 1 / (beta + 1) ^ 2 := by
    unfold rho
    field_simp [ne_of_gt hp]
    <;> ring
  have hpos : 0 < 1 / (beta + 1) ^ 2 := by positivity
  have hsq : rho beta < (beta / (beta + 1)) ^ 2 := by linarith
  have hs := Real.sq_sqrt (le_of_lt (rho_positive hb))
  have hspos := Real.sqrt_nonneg (rho beta)
  by_contra h
  have hlt : beta / (beta + 1) < Real.sqrt (rho beta) := lt_of_not_ge h
  have hmul : 0 < (Real.sqrt (rho beta) - beta / (beta + 1)) *
      (Real.sqrt (rho beta) + beta / (beta + 1)) :=
    mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith

lemma parity_exponent (beta s : ℝ) (n : ℕ) (hb : 1 < beta)
    (hrange : if n % 2 = 0 then beta ≤ s else beta + 1 ≤ s) :
    rho beta ^ ((n : ℝ) / 2) ≤ ((s - 1) / (beta - 1)) * rho beta ^ ((n + 1) / 2) := by
  have hm : 0 < beta - 1 := by linarith
  have hp : 0 < beta + 1 := by linarith
  have hr : 0 < rho beta := rho_positive hb
  by_cases hn : n % 2 = 0
  · have hs : beta ≤ s := by simpa [hn] using hrange
    have hcoef : 1 ≤ (s - 1) / (beta - 1) := by
      apply (le_div_iff₀ hm).mpr
      linarith
    have hn' : n = 2 * (n / 2) := by omega
    have hnreal : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hn'
    have hreal : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := by linarith
    have hnat : (n + 1) / 2 = n / 2 := by omega
    rw [hreal, Real.rpow_natCast, hnat]
    have h := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (le_of_lt hr) (n / 2))
    simpa only [one_mul] using h
  · have hs : beta + 1 ≤ s := by simpa [hn] using hrange
    have hn' : n = 2 * (n / 2) + 1 := by omega
    have hnreal : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hn'
    have hreal : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) + (1 / 2 : ℝ) := by linarith
    have hnat : (n + 1) / 2 = n / 2 + 1 := by omega
    have hcoefid : ((s - 1) / (beta - 1)) * rho beta = (s - 1) / (beta + 1) := by
      calc
        ((s - 1) / (beta - 1)) * rho beta =
            (s - 1) * (rho beta / (beta - 1)) := by ring
        _ = (s - 1) / (beta + 1) := by rw [rho_cancel hb] <;> ring
    have hroot : Real.sqrt (rho beta) ≤ ((s - 1) / (beta - 1)) * rho beta := by
      rw [hcoefid]
      calc
        Real.sqrt (rho beta) ≤ beta / (beta + 1) := sqrt_rho_le hb
        _ ≤ (s - 1) / (beta + 1) := by
          apply (le_div_iff₀ hp).mpr
          have hcancel : (beta / (beta + 1)) * (beta + 1) = beta := by
            field_simp [ne_of_gt hp]
            <;> ring
          rw [hcancel]
          linarith
    have hpow : rho beta ^ ((n : ℝ) / 2) =
        rho beta ^ (n / 2) * Real.sqrt (rho beta) := by
      rw [hreal, Real.rpow_add hr, Real.rpow_natCast, Real.sqrt_eq_rpow]
      <;> norm_num
    rw [hpow, hnat, pow_succ]
    calc
      rho beta ^ (n / 2) * Real.sqrt (rho beta) ≤
          rho beta ^ (n / 2) * (((s - 1) / (beta - 1)) * rho beta) :=
        mul_le_mul_of_nonneg_left hroot (pow_nonneg (le_of_lt hr) (n / 2))
      _ = ((s - 1) / (beta - 1)) * (rho beta ^ (n / 2) * rho beta) := by ring

/-- A failed chain necessarily has log D < (n+beta) log z. -/
lemma log_level_lt {beta A Z : ℝ} {n : ℕ} {F x : ℕ → ℝ}
    (hb : 1 < beta) (H : LogChain beta A Z n F x) : A < ((n : ℝ) + beta) * Z := by
  have hF : ∀ m : ℕ, m ≤ n → F m ≤ (m : ℝ) * Z := by
    intro m
    induction m with
    | zero => intro _; simp [H.zero]
    | succ m ih =>
        intro hm
        have hstep := H.step m (by omega)
        have hupper := H.upper (m + 1) (by omega) hm
        have hprev := ih (by omega)
        rw [hstep]
        push_cast
        linarith
  have hlast : beta * x n < beta * Z :=
    mul_lt_mul_of_pos_left (H.upper n (by have := H.positive; omega) le_rfl) (by linarith)
  calc
    A ≤ F n + beta * x n := H.terminal
    _ ≤ (n : ℝ) * Z + beta * x n := by linarith [hF n le_rfl]
    _ < (n : ℝ) * Z + beta * Z := by linarith
    _ = ((n : ℝ) + beta) * Z := by ring

/- Converting log statements back to exactly the frozen real-power expressions. -/

lemma lt_of_log_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a < Real.log b) : a < b := by
  have he := Real.exp_lt_exp.mpr h
  simpa only [Real.exp_log ha, Real.exp_log hb] using he

lemma le_of_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a ≤ Real.log b) : a ≤ b := by
  have he := Real.exp_le_exp.mpr h
  simpa only [Real.exp_log ha, Real.exp_log hb] using he

lemma sifting_mul_log {D z : ℝ} (hZ : 0 < Real.log z) :
    sifting D z * Real.log z = Real.log D := by
  unfold sifting
  field_simp [ne_of_gt hZ]
  <;> ring

lemma log_prefix_rhs {beta D z : ℝ} (hD : 0 < D) (hz : 0 < z)
    (hZ : 0 < Real.log z) (l : ℕ) :
    Real.log (D * z ^ (-(sifting D z - 1) * rho beta ^ (l / 2))) =
      Real.log D - (Real.log D - Real.log z) * rho beta ^ (l / 2) := by
  rw [Real.log_mul (ne_of_gt hD)
      (ne_of_gt (Real.rpow_pos_of_pos hz (-(sifting D z - 1) * rho beta ^ (l / 2)))),
    Real.log_rpow hz]
  calc
    Real.log D + (-(sifting D z - 1) * rho beta ^ (l / 2)) * Real.log z =
        Real.log D - (sifting D z * Real.log z - Real.log z) * rho beta ^ (l / 2) := by ring
    _ = Real.log D - (Real.log D - Real.log z) * rho beta ^ (l / 2) := by
      rw [sifting_mul_log hZ]

lemma delta_mul_log {beta D z : ℝ} (hZ : 0 < Real.log z) (n : ℕ) :
    delta beta D z n * Real.log z =
      (Real.log D - Real.log z) / (beta - 1) * rho beta ^ ((n + 1) / 2) := by
  unfold delta
  calc
    ((sifting D z - 1) / (beta - 1) * rho beta ^ ((n + 1) / 2)) * Real.log z =
        ((sifting D z - 1) * Real.log z) / (beta - 1) * rho beta ^ ((n + 1) / 2) := by ring
    _ = (Real.log D - Real.log z) / (beta - 1) * rho beta ^ ((n + 1) / 2) := by
      rw [sub_mul, sifting_mul_log hZ, one_mul]

/-- n17, with every parameter and rounding convention as in the frozen plan. -/
theorem localisation : FundLemmaPlan.Localisation := by
  classical
  constructor
  · intro beta D z n T hb hD hz hT
    have hzpos : 0 < z := by linarith
    have hz1 : 1 < z := by linarith
    have hZ : 0 < Real.log z := Real.log_pos hz1
    rcases failure_membership hT with ⟨hsub, hcard, hn, hfail, hpass⟩
    have H := logChain_of_failure hD hT
    have hp : 0 < (primeAt T n : ℝ) := primeAt_pos hsub (by omega) (by omega)
    have hdelta : z ^ delta beta D z n ≤ (primeAt T n : ℝ) := by
      apply le_of_log_le (Real.rpow_pos_of_pos hzpos _) hp
      rw [Real.log_rpow hzpos, delta_mul_log (beta := beta) (D := D) hZ n]
      exact (delta_log_bound hb hZ H).le
    refine ⟨?_, hdelta, ?_⟩
    · intro l hl hln hpar
      have hlog := prefix_log_bound hb hZ H l hl hln hpar
      have hpp : 0 < prefixProd T l := prefixProd_pos hsub l (by omega)
      have hrhs : 0 < D * z ^ (-(sifting D z - 1) * rho beta ^ (l / 2)) :=
        mul_pos hD (Real.rpow_pos_of_pos hzpos _)
      apply lt_of_log_lt hpp hrhs
      rw [log_prefix_rhs (beta := beta) hD hzpos hZ l]
      exact hlog
    · intro hpar
      have hexp : rho beta ^ ((n : ℝ) / 2) ≤ delta beta D z n := by
        exact parity_exponent beta (sifting D z) n hb (by simpa only [parityRange] using hpar)
      have hcut : zn beta z n ≤ z ^ delta beta D z n := by
        unfold zn
        apply le_of_log_le (Real.rpow_pos_of_pos hzpos _) (Real.rpow_pos_of_pos hzpos _)
        rw [Real.log_rpow hzpos, Real.log_rpow hzpos]
        exact mul_le_mul_of_nonneg_right hexp (le_of_lt hZ)
      exact hcut.trans hdelta
  · intro beta D z n hb hD hz hrange
    have hz1 : 1 < z := by linarith
    have hZ : 0 < Real.log z := Real.log_pos hz1
    have hempty : failures beta D z n = ∅ := by
      apply Finset.ext
      intro T
      constructor
      · intro hT
        exfalso
        have H := logChain_of_failure hD hT
        have hlt := log_level_lt hb H
        have hle : ((n : ℝ) + beta) * Real.log z ≤ Real.log D := by
          apply (le_div_iff₀ hZ).mp
          change (n : ℝ) + beta ≤ Real.log D / Real.log z
          dsimp [sifting] at hrange
          linarith
        linarith
      · intro hT
        simp at hT
    refine ⟨hempty, ?_⟩
    intro g
    simp [Vn, hempty]

end FundLemmaLocAstra

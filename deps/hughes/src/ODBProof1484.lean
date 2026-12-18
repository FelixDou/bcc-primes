import FundLemmaPlan

/-!
# Proof of `FundLemmaPlan.OneDepthBound` (node n18), assuming `FundLemmaPlan.Localisation` (n17)

Clauses:
(a) free-cutoff elementary symmetric bound `VnCut ≤ V(L) G^n / n!` (no Dim);
(b) `G ≤ log (V(L)/V(z))` for `L ≤ z`;
(c) `V(z_n) ≤ V(z) K e^(n/9)` (Dim at the top `z` only; `w = 2` when `z_n < 2`);
(d) `V_n ≤ V(z) K^10 (n decay / e)^n / n!` from n17, (a), (b), (c) and `(1 + 9 log K / n)^n ≤ K^9`.
-/

namespace ODBProof1484

open Finset FundLemma FundLemmaPlan
open Classical

/-! ## Primes below `z` and the product `V` -/

theorem mem_primesLT {z : ℝ} {p : ℕ} : p ∈ primesLT z ↔ p.Prime ∧ (p : ℝ) < z := by
  unfold primesLT
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact And.comm

theorem primesLT_eq_empty {x : ℝ} (hx : x ≤ 2) : primesLT x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  rw [mem_primesLT] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  linarith [hp.2]

theorem V_eq_one (g : ℕ → ℝ) {x : ℝ} (hx : x ≤ 2) : V g x = 1 := by
  unfold V
  rw [primesLT_eq_empty hx, Finset.prod_empty]

theorem primesLT_mono {x y : ℝ} (hxy : x ≤ y) : primesLT x ⊆ primesLT y := by
  intro p hp
  rw [mem_primesLT] at hp ⊢
  exact ⟨hp.1, lt_of_lt_of_le hp.2 hxy⟩

/-- `V g z = V g L * ∏_{L ≤ p < z} (1 - g p)` for `L ≤ z`. -/
theorem V_split (g : ℕ → ℝ) {L z : ℝ} (hLz : L ≤ z) (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ p ∈ primesLT z ∧ L ≤ (p : ℝ)) :
    V g z = V g L * ∏ p ∈ P, (1 - g p) := by
  unfold V
  rw [← Finset.prod_filter_mul_prod_filter_not (primesLT z) (fun p : ℕ => (p : ℝ) < L)]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, mem_primesLT]
    constructor
    · rintro ⟨⟨hp, _⟩, hpL⟩
      exact ⟨hp, hpL⟩
    · rintro ⟨hp, hpL⟩
      exact ⟨⟨hp, lt_of_lt_of_le hpL hLz⟩, hpL⟩
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    rw [Finset.mem_filter, hP, not_lt]

theorem V_pos {g : ℕ → ℝ} {L z : ℝ} (hg : admissibleDensity g z) (hLz : L ≤ z) : 0 < V g L := by
  unfold V
  apply Finset.prod_pos
  intro p hp
  have := (hg p (primesLT_mono hLz hp)).2
  linarith

/-- `V` is antitone on `[L, z]`. -/
theorem V_anti {g : ℕ → ℝ} {z L x : ℝ} (hg : admissibleDensity g z) (hLx : L ≤ x) (hxz : x ≤ z) :
    V g x ≤ V g L := by
  rw [V_split g hLx ((primesLT x).filter (fun p : ℕ => L ≤ (p : ℝ))) (fun p => Finset.mem_filter)]
  have h1 := V_pos hg (le_trans hLx hxz)
  have h2 : ∏ p ∈ (primesLT x).filter (fun p : ℕ => L ≤ (p : ℝ)), (1 - g p) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      have := (hg p (primesLT_mono hxz (Finset.mem_filter.mp hp).1)).2
      linarith
    · intro p hp
      have := (hg p (primesLT_mono hxz (Finset.mem_filter.mp hp).1)).1
      linarith
  calc V g L * _ ≤ V g L * 1 := mul_le_mul_of_nonneg_left h2 h1.le
    _ = V g L := mul_one _

/-! ## The last prime of a sorted subset -/

theorem primeAt_spec (T : Finset ℕ) (n : ℕ) (hn : 0 < n) (hcard : T.card = n) :
    primeAt T n ∈ T ∧ ∀ p ∈ T, primeAt T n ≤ p := by
  have hlen : (ordered T).length = n := by
    unfold ordered
    rw [Finset.length_sort]
    exact hcard
  have hidx : n - 1 < (ordered T).length := by omega
  have hget : primeAt T n = (ordered T)[n - 1] := by
    unfold primeAt
    exact List.getD_eq_getElem _ _ hidx
  have hpw : List.Pairwise (fun a b : ℕ => a ≥ b) (ordered T) := by
    unfold ordered
    exact Finset.pairwise_sort _ _
  constructor
  · rw [hget]
    have h : (ordered T)[n - 1] ∈ ordered T := List.getElem_mem hidx
    unfold ordered at h
    exact (Finset.mem_sort _).mp h
  · intro p hp
    have hp' : p ∈ ordered T := by
      unfold ordered
      exact (Finset.mem_sort _).mpr hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    rw [hget]
    rcases lt_or_eq_of_le (show i ≤ n - 1 by omega) with h | h
    · exact (List.pairwise_iff_getElem.mp hpw) i (n - 1) hi hidx h
    · subst h
      exact le_refl _

/-! ## The elementary symmetric bound `e_n ≤ (∑ f)^n / n!` -/

theorem bernoulli_aux (S x : ℝ) (hS : 0 ≤ S) (hx : 0 ≤ x) (n : ℕ) :
    S ^ (n + 1) + ((n : ℝ) + 1) * x * S ^ n ≤ (S + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hSx : 0 ≤ S + x := add_nonneg hS hx
    have hextra : 0 ≤ ((k : ℝ) + 1) * x * x * S ^ k := by positivity
    have expand : (S ^ (k + 1) + ((k : ℝ) + 1) * x * S ^ k) * (S + x) =
        S ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * x * S ^ (k + 1) +
          ((k : ℝ) + 1) * x * x * S ^ k := by
      push_cast
      ring
    calc S ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * x * S ^ (k + 1)
        ≤ (S ^ (k + 1) + ((k : ℝ) + 1) * x * S ^ k) * (S + x) := by
          rw [expand]
          linarith
      _ ≤ (S + x) ^ (k + 1) * (S + x) := mul_le_mul_of_nonneg_right ih hSx
      _ = (S + x) ^ (k + 1 + 1) := by ring

theorem esymm_le (f : ℕ → ℝ) (P : Finset ℕ) (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) :
    (∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (n.factorial : ℝ) ≤ (∑ p ∈ P, f p) ^ n := by
  induction P using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, zero_mul]
      exact pow_nonneg (le_refl _) _
  | insert a P ha ih =>
    have hfP : ∀ p ∈ P, 0 ≤ f p := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a P)
    cases n with
    | zero => simp
    | succ n =>
      have hdisj : Disjoint (P.powersetCard (n + 1)) ((P.powersetCard n).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_image] at hT2
        obtain ⟨T', _, rfl⟩ := hT2
        have hsub := (Finset.mem_powersetCard.mp hT1).1
        exact ha (hsub (Finset.mem_insert_self a T'))
      have hinj : Set.InjOn (insert a) (↑(P.powersetCard n) : Set (Finset ℕ)) := by
        intro T1 hT1 T2 hT2 h
        have h1 : a ∉ T1 := fun h' => ha ((Finset.mem_powersetCard.mp hT1).1 h')
        have h2 : a ∉ T2 := fun h' => ha ((Finset.mem_powersetCard.mp hT2).1 h')
        have := congrArg (fun T => Finset.erase T a) h
        simp only [Finset.erase_insert h1, Finset.erase_insert h2] at this
        exact this
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.sum_insert ha]
      have hins : ∀ T ∈ P.powersetCard n, ∏ p ∈ insert a T, f p = f a * ∏ p ∈ T, f p := by
        intro T hT
        have : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
        exact Finset.prod_insert this
      rw [Finset.sum_congr rfl hins, ← Finset.mul_sum]
      have h1 := ih hfP (n + 1)
      have h0 := ih hfP n
      have hS : 0 ≤ ∑ p ∈ P, f p := Finset.sum_nonneg hfP
      have hB := bernoulli_aux (∑ p ∈ P, f p) (f a) hS hfa n
      rw [Nat.factorial_succ] at h1 ⊢
      push_cast at h1 ⊢
      have h2 : ((n : ℝ) + 1) * f a * ((∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (n.factorial : ℝ))
          ≤ ((n : ℝ) + 1) * f a * (∑ p ∈ P, f p) ^ n :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
      calc ((∑ T ∈ P.powersetCard (n + 1), ∏ p ∈ T, f p) +
            f a * ∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (((n : ℝ) + 1) * (n.factorial : ℝ))
          = (∑ T ∈ P.powersetCard (n + 1), ∏ p ∈ T, f p) * (((n : ℝ) + 1) * (n.factorial : ℝ)) +
            ((n : ℝ) + 1) * f a * ((∑ T ∈ P.powersetCard n, ∏ p ∈ T, f p) * (n.factorial : ℝ)) := by
            ring
        _ ≤ (∑ p ∈ P, f p) ^ (n + 1) + ((n : ℝ) + 1) * f a * (∑ p ∈ P, f p) ^ n := add_le_add h1 h2
        _ ≤ (∑ p ∈ P, f p + f a) ^ (n + 1) := hB
        _ = (f a + ∑ p ∈ P, f p) ^ (n + 1) := by ring

/-! ## Clause (a) -/

theorem clauseA_core (beta D z L : ℝ) (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hg : admissibleDensity g z) (P : Finset ℕ) (hP : ∀ p, p ∈ P ↔ p ∈ primesLT z ∧ L ≤ (p : ℝ)) :
    VnCut beta g D z L n ≤ V g L * (∑ p ∈ P, g p) ^ n / (n.factorial : ℝ) := by
  unfold VnCut
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  -- facts about each T in the filtered family
  have hmem : ∀ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
      T ∈ P.powersetCard n ∧ L ≤ (primeAt T n : ℝ) ∧ (primeAt T n : ℝ) < z ∧ T.card = n ∧
        T ⊆ primesLT z := by
    intro T hT
    rw [Finset.mem_filter] at hT
    obtain ⟨hTf, hL⟩ := hT
    unfold failures at hTf
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hTf
    obtain ⟨⟨hsub, hcard⟩, _⟩ := hTf
    obtain ⟨hin, hmin⟩ := primeAt_spec T n hn hcard
    have hz : (primeAt T n : ℝ) < z := (mem_primesLT.mp (hsub hin)).2
    refine ⟨?_, hL, hz, hcard, hsub⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hcard⟩
    intro p hp
    rw [hP]
    exact ⟨hsub hp, le_trans hL (by exact_mod_cast hmin p hp)⟩
  rcases lt_or_ge L z with hLz | hzL
  · -- `L < z`: the main chain
    have hVL : 0 < V g L := V_pos hg hLz.le
    have hterm : ∀ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
        term g T ≤ V g L * ∏ p ∈ T, g p := by
      intro T hT
      obtain ⟨_, hL, hz, hcard, hsub⟩ := hmem T hT
      unfold term
      rw [hcard]
      have hprod : 0 ≤ ∏ p ∈ T, g p := Finset.prod_nonneg (fun p hp => (hg p (hsub hp)).1)
      have hV : V g (primeAt T n) ≤ V g L := V_anti hg hL hz.le
      calc (∏ p ∈ T, g p) * V g (primeAt T n) ≤ (∏ p ∈ T, g p) * V g L :=
            mul_le_mul_of_nonneg_left hV hprod
        _ = V g L * ∏ p ∈ T, g p := mul_comm _ _
    have hgP : ∀ p ∈ P, 0 ≤ g p := fun p hp => (hg p ((hP p).mp hp).1).1
    have hsubset : (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)) ⊆
        P.powersetCard n := fun T hT => (hmem T hT).1
    have hnonneg : ∀ T ∈ P.powersetCard n,
        T ∉ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)) →
          0 ≤ ∏ p ∈ T, g p := by
      intro T hT _
      exact Finset.prod_nonneg (fun p hp => hgP p ((Finset.mem_powersetCard.mp hT).1 hp))
    have hes := esymm_le g P hgP n
    have hes' : ∑ T ∈ P.powersetCard n, ∏ p ∈ T, g p ≤ (∑ p ∈ P, g p) ^ n / (n.factorial : ℝ) := by
      rw [le_div_iff₀ hfact]
      exact hes
    calc ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)), term g T
        ≤ ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
            V g L * ∏ p ∈ T, g p := Finset.sum_le_sum hterm
      _ = V g L * ∑ T ∈ (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)),
            ∏ p ∈ T, g p := by rw [Finset.mul_sum]
      _ ≤ V g L * ∑ T ∈ P.powersetCard n, ∏ p ∈ T, g p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg) hVL.le
      _ ≤ V g L * ((∑ p ∈ P, g p) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hes' hVL.le
      _ = V g L * (∑ p ∈ P, g p) ^ n / (n.factorial : ℝ) := by ring
  · -- `z ≤ L`: both sides vanish
    have hempty : (failures beta D z n).filter (fun T => L ≤ (primeAt T n : ℝ)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T hT
      obtain ⟨_, hL, hz, _, _⟩ := hmem T hT
      linarith
    have hPempty : P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp1, hp2⟩ := (hP p).mp hp
      have := (mem_primesLT.mp hp1).2
      linarith
    rw [hempty, hPempty, Finset.sum_empty, Finset.sum_empty, zero_pow (Nat.pos_iff_ne_zero.mp hn),
      mul_zero, zero_div]

theorem clauseA (beta D z L : ℝ) (g : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hg : admissibleDensity g z) :
    VnCut beta g D z L n ≤ V g L * primeSum g z L ^ n / (n.factorial : ℝ) := by
  unfold primeSum
  exact clauseA_core beta D z L g n hn hg _ (fun p => Finset.mem_filter)

/-! ## Clause (b) -/

theorem clauseB_core (z L : ℝ) (g : ℕ → ℝ) (hLz : L ≤ z) (hg : admissibleDensity g z)
    (P : Finset ℕ) (hP : ∀ p, p ∈ P ↔ p ∈ primesLT z ∧ L ≤ (p : ℝ)) :
    ∑ p ∈ P, g p ≤ Real.log (V g L / V g z) := by
  have hsplit := V_split g hLz P hP
  have hVL := V_pos hg hLz
  have hfac : ∀ p ∈ P, 0 < 1 - g p := by
    intro p hp
    have := (hg p ((hP p).mp hp).1).2
    linarith
  have hQpos : 0 < ∏ p ∈ P, (1 - g p) := Finset.prod_pos hfac
  have hdiv : V g L / V g z = (∏ p ∈ P, (1 - g p))⁻¹ := by
    rw [hsplit]
    field_simp
  rw [hdiv, Real.log_inv, Real.log_prod (fun p hp => (hfac p hp).ne'), ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have := Real.log_le_sub_one_of_pos (hfac p hp)
  linarith

theorem clauseB (z L : ℝ) (g : ℕ → ℝ) (hLz : L ≤ z) (hg : admissibleDensity g z) :
    primeSum g z L ≤ Real.log (V g L / V g z) := by
  unfold primeSum
  exact clauseB_core z L g hLz hg _ (fun p => Finset.mem_filter)

/-! ## Clause (c) -/

theorem rho_props (kappa : ℝ) (hk : 0 < kappa) :
    0 < rho (9 * kappa + 1) ∧ rho (9 * kappa + 1) < 1 := by
  unfold rho
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]
    linarith

theorem neg_log_rho_le (kappa : ℝ) (hk : 0 < kappa) :
    -Real.log (rho (9 * kappa + 1)) ≤ 2 / (9 * kappa) := by
  have hr := rho_props kappa hk
  rw [← Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr.1)
  have e : (rho (9 * kappa + 1))⁻¹ - 1 = 2 / (9 * kappa) := by
    unfold rho
    have h1 : (9 * kappa + 1 - 1) ≠ 0 := by linarith
    have h2 : (9 * kappa + 1 + 1) ≠ 0 := by linarith
    field_simp
    ring
  linarith

theorem zn_facts (kappa z : ℝ) (n : ℕ) (hk : 0 < kappa) (hz : 1 < z) :
    1 < zn (9 * kappa + 1) z n ∧ zn (9 * kappa + 1) z n ≤ z ∧
      Real.log (zn (9 * kappa + 1) z n) =
        rho (9 * kappa + 1) ^ ((n : ℝ) / 2) * Real.log z := by
  have hr := rho_props kappa hk
  have hpos : 0 < rho (9 * kappa + 1) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hr.1 _
  have hle : rho (9 * kappa + 1) ^ ((n : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one hr.1.le hr.2.le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · unfold zn
    exact Real.one_lt_rpow hz hpos
  · unfold zn
    calc z ^ (rho (9 * kappa + 1) ^ ((n : ℝ) / 2)) ≤ z ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz.le hle
      _ = z := Real.rpow_one z
  · unfold zn
    exact Real.log_rpow (by linarith) _

/-- For `z_n ≤ w`: `(log z / log w)^κ ≤ exp(n/9)`. -/
theorem ratio_bound (kappa z w : ℝ) (n : ℕ) (hk : 0 < kappa) (hz : 1 < z)
    (hw : zn (9 * kappa + 1) z n ≤ w) :
    (Real.log z / Real.log w) ^ kappa ≤ Real.exp ((n : ℝ) / 9) := by
  have hr := rho_props kappa hk
  obtain ⟨hzn1, _, hlogzn⟩ := zn_facts kappa z n hk hz
  have hr0 : 0 < rho (9 * kappa + 1) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hr.1 _
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hlogzn_pos : 0 < Real.log (zn (9 * kappa + 1) z n) := Real.log_pos hzn1
  have hlogw : Real.log (zn (9 * kappa + 1) z n) ≤ Real.log w :=
    Real.log_le_log (by linarith) hw
  have hlogw_pos : 0 < Real.log w := lt_of_lt_of_le hlogzn_pos hlogw
  have hq : Real.log z / Real.log w ≤ 1 / rho (9 * kappa + 1) ^ ((n : ℝ) / 2) := by
    rw [div_le_div_iff₀ hlogw_pos hr0]
    rw [hlogzn] at hlogw
    linarith
  have hq0 : 0 ≤ Real.log z / Real.log w := div_nonneg hlogz.le hlogw_pos.le
  have hlog_inv : Real.log (1 / rho (9 * kappa + 1) ^ ((n : ℝ) / 2)) =
      ((n : ℝ) / 2) * (-Real.log (rho (9 * kappa + 1))) := by
    rw [one_div, Real.log_inv, Real.log_rpow hr.1]
    ring
  calc (Real.log z / Real.log w) ^ kappa ≤ (1 / rho (9 * kappa + 1) ^ ((n : ℝ) / 2)) ^ kappa :=
        Real.rpow_le_rpow hq0 hq hk.le
    _ = Real.exp (kappa * ((n : ℝ) / 2) * (-Real.log (rho (9 * kappa + 1)))) := by
        rw [Real.rpow_def_of_pos (by positivity), hlog_inv]
        ring_nf
    _ ≤ Real.exp ((n : ℝ) / 9) := by
        apply Real.exp_le_exp.mpr
        have h := neg_log_rho_le kappa hk
        calc kappa * ((n : ℝ) / 2) * (-Real.log (rho (9 * kappa + 1)))
            ≤ kappa * ((n : ℝ) / 2) * (2 / (9 * kappa)) := by
              apply mul_le_mul_of_nonneg_left h
              positivity
          _ = (n : ℝ) / 9 := by
              field_simp

theorem clauseC (kappa K z : ℝ) (g : ℕ → ℝ) (n : ℕ) (hk : 0 < kappa) (hK : 1 ≤ K) (hz : 2 ≤ z)
    (hg : admissibleDensity g z) (hdim : Dim g kappa K z) :
    V g (zn (9 * kappa + 1) z n) ≤ V g z * K * Real.exp ((n : ℝ) / 9) := by
  have hVz : 0 < V g z := V_pos hg le_rfl
  have hexp : 1 ≤ Real.exp ((n : ℝ) / 9) := Real.one_le_exp (by positivity)
  have hKexp : 1 ≤ K * Real.exp ((n : ℝ) / 9) := by nlinarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨_, hzn_le, _⟩ := zn_facts kappa z n hk (by linarith)
  rcases lt_or_eq_of_le hzn_le with hlt | heq
  · by_cases h2 : 2 ≤ zn (9 * kappa + 1) z n
    · have hD := hdim _ h2 hlt
      have hb := ratio_bound kappa z (zn (9 * kappa + 1) z n) n hk (by linarith) le_rfl
      calc V g (zn (9 * kappa + 1) z n)
          ≤ K * (Real.log z / Real.log (zn (9 * kappa + 1) z n)) ^ kappa * V g z := hD
        _ ≤ K * Real.exp ((n : ℝ) / 9) * V g z := by
            apply mul_le_mul_of_nonneg_right _ hVz.le
            exact mul_le_mul_of_nonneg_left hb hK0
        _ = V g z * K * Real.exp ((n : ℝ) / 9) := by ring
    · replace h2 := not_le.mp h2
      rw [V_eq_one g h2.le]
      rcases lt_or_eq_of_le hz with hz2 | hz2
      · have hD := hdim 2 le_rfl hz2
        rw [V_eq_one g le_rfl] at hD
        have hb := ratio_bound kappa z 2 n hk (by linarith) h2.le
        calc (1 : ℝ) ≤ K * (Real.log z / Real.log 2) ^ kappa * V g z := hD
          _ ≤ K * Real.exp ((n : ℝ) / 9) * V g z := by
              apply mul_le_mul_of_nonneg_right _ hVz.le
              exact mul_le_mul_of_nonneg_left hb hK0
          _ = V g z * K * Real.exp ((n : ℝ) / 9) := by ring
      · rw [← hz2, V_eq_one g le_rfl]
        linarith
  · rw [heq]
    calc V g z = V g z * 1 := (mul_one _).symm
      _ ≤ V g z * (K * Real.exp ((n : ℝ) / 9)) := mul_le_mul_of_nonneg_left hKexp hVz.le
      _ = V g z * K * Real.exp ((n : ℝ) / 9) := by ring

/-! ## Clause (d) -/

theorem scalar_bound (Vz K : ℝ) (n : ℕ) (hVz : 0 ≤ Vz) (hK : 1 ≤ K) (hn : 0 < n) :
    (Vz * K * Real.exp ((n : ℝ) / 9)) * (Real.log K + (n : ℝ) / 9) ^ n / (n.factorial : ℝ) ≤
      Vz * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) := by
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : Real.log K + (n : ℝ) / 9 ≤ ((n : ℝ) / 9) * Real.exp (9 * Real.log K / n) := by
    have hx := Real.add_one_le_exp (9 * Real.log K / n)
    have e : ((n : ℝ) / 9) * (9 * Real.log K / n + 1) = Real.log K + (n : ℝ) / 9 := by
      field_simp
    calc Real.log K + (n : ℝ) / 9 = ((n : ℝ) / 9) * (9 * Real.log K / n + 1) := e.symm
      _ ≤ ((n : ℝ) / 9) * Real.exp (9 * Real.log K / n) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
  have h2 : (Real.exp (9 * Real.log K / n)) ^ n = K ^ 9 := by
    rw [← Real.exp_nat_mul]
    have e : (n : ℝ) * (9 * Real.log K / n) = ((9 : ℕ) : ℝ) * Real.log K := by
      field_simp
      push_cast
      ring
    rw [e, Real.exp_nat_mul, Real.exp_log hK0]
  have h3 : (Real.log K + (n : ℝ) / 9) ^ n ≤ ((n : ℝ) / 9) ^ n * K ^ 9 := by
    calc (Real.log K + (n : ℝ) / 9) ^ n ≤ (((n : ℝ) / 9) * Real.exp (9 * Real.log K / n)) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
      _ = ((n : ℝ) / 9) ^ n * K ^ 9 := by rw [mul_pow, h2]
  have h4 : (n : ℝ) * decay / Real.exp 1 = ((n : ℝ) / 9) * Real.exp (1 / 9) := by
    unfold decay
    have e : Real.exp (10 / 9) = Real.exp (1 / 9) * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [e]
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
  have h5 : (Real.exp (1 / 9)) ^ n = Real.exp ((n : ℝ) / 9) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h4, mul_pow, h5]
  calc Vz * K * Real.exp ((n : ℝ) / 9) * (Real.log K + (n : ℝ) / 9) ^ n / (n.factorial : ℝ)
      ≤ Vz * K * Real.exp ((n : ℝ) / 9) * (((n : ℝ) / 9) ^ n * K ^ 9) / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfact.le
        apply mul_le_mul_of_nonneg_left h3
        positivity
    _ = Vz * K ^ 10 * (((n : ℝ) / 9) ^ n * Real.exp ((n : ℝ) / 9) / (n.factorial : ℝ)) := by
        ring

theorem clauseD (hloc : Localisation) (kappa K D z : ℝ) (g : ℕ → ℝ) (n : ℕ) (hk : 0 < kappa)
    (hK : 1 ≤ K) (hD : 0 < D) (hz : 2 ≤ z) (hn : 0 < n) (hg : admissibleDensity g z)
    (hdim : Dim g kappa K z) (hpar : parityRange (9 * kappa + 1) D z n) :
    Vn (9 * kappa + 1) g D z n ≤
      V g z * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) := by
  have hβ : 1 < 9 * kappa + 1 := by linarith
  have hVn : Vn (9 * kappa + 1) g D z n =
      VnCut (9 * kappa + 1) g D z (zn (9 * kappa + 1) z n) n := by
    unfold Vn VnCut
    rw [Finset.filter_true_of_mem]
    intro T hT
    exact (hloc.1 _ D z n T hβ hD hz hT).2.2 hpar
  rw [hVn]
  obtain ⟨_, hLz, _⟩ := zn_facts kappa z n hk (by linarith)
  have hA := clauseA (9 * kappa + 1) D z (zn (9 * kappa + 1) z n) g n hn hg
  have hB := clauseB z (zn (9 * kappa + 1) z n) g hLz hg
  have hC := clauseC kappa K z g n hk hK hz hg hdim
  have hG0 : 0 ≤ primeSum g z (zn (9 * kappa + 1) z n) := by
    unfold primeSum
    exact Finset.sum_nonneg (fun p hp => (hg p (Finset.mem_filter.mp hp).1).1)
  have hVz := V_pos hg (le_refl z)
  have hVL := V_pos hg hLz
  have hK0 : 0 < K := by linarith
  have hratio : V g (zn (9 * kappa + 1) z n) / V g z ≤ K * Real.exp ((n : ℝ) / 9) := by
    rw [div_le_iff₀ hVz]
    linarith
  have hGle : primeSum g z (zn (9 * kappa + 1) z n) ≤ Real.log K + (n : ℝ) / 9 := by
    calc primeSum g z (zn (9 * kappa + 1) z n)
        ≤ Real.log (V g (zn (9 * kappa + 1) z n) / V g z) := hB
      _ ≤ Real.log (K * Real.exp ((n : ℝ) / 9)) := Real.log_le_log (div_pos hVL hVz) hratio
      _ = Real.log K + (n : ℝ) / 9 := by
          rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc VnCut (9 * kappa + 1) g D z (zn (9 * kappa + 1) z n) n
      ≤ V g (zn (9 * kappa + 1) z n) * primeSum g z (zn (9 * kappa + 1) z n) ^ n /
          (n.factorial : ℝ) := hA
    _ ≤ (V g z * K * Real.exp ((n : ℝ) / 9)) * (Real.log K + (n : ℝ) / 9) ^ n /
          (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfact.le
        exact mul_le_mul hC (pow_le_pow_left₀ hG0 hGle n) (pow_nonneg hG0 n) (by positivity)
    _ ≤ V g z * K ^ 10 * (((n : ℝ) * decay / Real.exp 1) ^ n / (n.factorial : ℝ)) :=
        scalar_bound (V g z) K n hVz.le hK hn

/-! ## The frozen statement -/

theorem oneDepthBound (hloc : Localisation) : OneDepthBound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro beta D z L g n hn hg
    exact clauseA beta D z L g n hn hg
  · intro z L g hLz hg
    exact clauseB z L g hLz hg
  · intro kappa K z g n hk hK hz hg hdim
    exact clauseC kappa K z g n hk hK hz hg hdim
  · intro kappa K D z g n hk hK hD hz hn hg hdim hpar
    exact clauseD hloc kappa K D z g n hk hK hD hz hn hg hdim hpar

end ODBProof1484

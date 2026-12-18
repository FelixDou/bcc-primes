import EngineBParts

/-!
Proof of the frozen helper `EngineBParts.ProductCount` (node n63), stated in
`EngineBParts.lean` (sha256 f5bc97fe...f696a2). The only hypothesis is the frozen statement
`EngineBParts.OmissionCount` (node n57, closed), passed to the gate with `--uses n57`.
Nothing here restates a frozen definition.

Conjunct 3, the count. With m = max I, w_i ≥ Cflat log L ≥ 0 for every band, and U5:
 card (products X G I m) ≤ card (omissions X G) * card (ZTuples X I m)
 ≤ (J+1)^K0 * ∏_{i ∈ I \ {m}} ⌊e^{c w_i}⌋₊
 ≤ e^{w_m/30} * e^{c ∑_{i ∈ I \ {m}} w_i}
 ≤ e^{w_m/30} * e^{w_m/7} ≤ e^{w_m/5}.
* 7 c ∑_{i ∈ s} w_i ≤ w_m for every s whose elements are all < m: induction on s from its
 maximum a, using 7 c w_a + w_a ≤ 8 c w_a ≤ w_{a+1} ≤ w_m (U5, c ≥ 2, w ≥ 0, monotonicity).
* (J+1)^K0 ≤ (e L^κ)^K0 = e^{K0 + K0 κ log L} ≤ e^{w_m/30}, from (30 κ K0 + 1) log L ≤ w_m and
 log L ≥ 30 K0.
* band i ⊆ [1, ⌊e^{c w_i}⌋₊] because its elements are primes below ⌊e^{c w_i}⌋₊ + 1.
-/

namespace EngineBProof416

open scoped BigOperators
open Dirty Engine EngineBParts

/-- The tuples of the empty list: only the constant tuple 1. -/
theorem ztuples_empty (X : Data) (m : Fin X.K) : ZTuples X ∅ m = {fun _ => 1} := by
  ext y
  simp only [ZTuples, Fintype.mem_piFinset, Finset.notMem_empty, false_and, ite_false,
    Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h i => by rw [h]⟩

/-- Conjunct 1: at the empty list the products are the omission products. -/
theorem products_empty (X : Data) (G : Finset (Site X)) (m : Fin X.K) :
    products X G ∅ m = omissions X G := by
  classical
  ext a
  simp only [products, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product,
    ztuples_empty, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨d, y, ⟨hd, rfl⟩, rfl⟩
    simpa using hd
  · intro ha
    exact ⟨a, fun _ => 1, ⟨ha, rfl⟩, by simp⟩

/-- Conjunct 2: membership in the products. -/
theorem products_mem (hO : OmissionCount) (X : Data) (G : Finset (Site X))
    (I : Finset (Fin X.K)) (m : Fin X.K) (a : ℕ) :
    a ∈ products X G I m ↔
      ∃ d : ℕ, IsOmission X G d ∧ ∃ y ∈ ZTuples X I m, a = d * ∏ i, y i := by
  classical
  simp only [products, Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨d, y, ⟨hd, hy⟩, rfl⟩
    exact ⟨d, ((hO.1 X G).1 d).1 hd, y, hy, rfl⟩
  · rintro ⟨d, hd, y, hy, rfl⟩
    exact ⟨d, y, ⟨((hO.1 X G).1 d).2 hd, hy⟩, rfl⟩

/-- Conjunct 3: the start is nonnegative and least, and the count. -/
theorem count (hO : OmissionCount) : ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ Cflat cY L : ℝ),
    2 ≤ c → 0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    Real.exp (30 * (K0 : ℝ)) ≤ L →
    ∀ (X : Data) (hX : X.K = K0) (k : Kern) (G : Finset (Site X)),
      Reg.IsG (setup X) G → BHyp K0 hK0 c κ Cflat cY L X hX k →
      0 ≤ Real.log (BFirst K0 hK0 X hX) ∧
      (∀ i : Fin X.K, Real.log (BFirst K0 hK0 X hX) ≤ X.w i) ∧
      ∀ (I : Finset (Fin X.K)) (hI : I.Nonempty),
        ((products X G I (I.max' hI)).card : ℝ) ≤ Real.exp (X.w (I.max' hI) / 5) := by
  intro K0 hK0 c κ Cflat cY L hc hκ hC _hcY hL X hX k G hG hB
  obtain ⟨hband, hU5, hstart, hJ, -, -⟩ := hB
  -- scalar facts
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlogL : 30 * (K0 : ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have hCpos : 0 ≤ Cflat := by nlinarith
  have hw0 : ∀ i, 0 ≤ X.w i := fun i => le_trans (mul_nonneg hCpos hlogL0) (hstart i)
  -- w is monotone along Fin X.K
  have hstep : ∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → X.w i ≤ X.w j := by
    intro i j hij
    have h1 := hU5 i j hij
    have h2 := hw0 i
    nlinarith
  have hmono : ∀ i j : Fin X.K, i ≤ j → X.w i ≤ X.w j := by
    have key : ∀ (n : ℕ) (i j : Fin X.K), (j : ℕ) = (i : ℕ) + n → X.w i ≤ X.w j := by
      intro n
      induction n with
      | zero =>
        intro i j h
        have hij : i = j := Fin.ext (by omega)
        rw [hij]
      | succ n ih =>
        intro i j h
        have hj := j.isLt
        have hlt : (i : ℕ) + n < X.K := by omega
        exact le_trans (ih i ⟨(i : ℕ) + n, hlt⟩ rfl)
          (hstep _ j (by show (i : ℕ) + n + 1 = (j : ℕ); omega))
    intro i j hij
    have hv : (i : ℕ) ≤ (j : ℕ) := Fin.le_iff_val_le_val.mp hij
    exact key ((j : ℕ) - (i : ℕ)) i j (by omega)
  -- the first band's start
  have hBF : Real.log (BFirst K0 hK0 X hX) = X.w ⟨0, by omega⟩ := by
    rw [show BFirst K0 hK0 X hX = Real.exp (X.w ⟨0, by omega⟩) from rfl, Real.log_exp]
  refine ⟨?_, ?_, ?_⟩
  · rw [hBF]; exact hw0 _
  · intro i
    rw [hBF]
    exact hmono _ _ (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  · intro I hI
    -- 7 c ∑_{i ∈ s} w_i ≤ w_m whenever every element of s is below m
    have hgeo : ∀ s : Finset (Fin X.K), ∀ m : Fin X.K, (∀ i ∈ s, i < m) →
        7 * c * ∑ i ∈ s, X.w i ≤ X.w m := by
      intro s
      induction s using Finset.induction_on_max with
      | empty =>
        intro m _
        simp only [Finset.sum_empty, mul_zero]
        exact hw0 m
      | insert a s ha ih =>
        intro m hm
        have ham : a < m := hm a (Finset.mem_insert_self a s)
        have has : a ∉ s := fun h => lt_irrefl a (ha a h)
        rw [Finset.sum_insert has]
        have h1 := ih a ha
        have hamv : (a : ℕ) < (m : ℕ) := Fin.lt_def.mp ham
        have hmK := m.isLt
        have hsucc : (a : ℕ) + 1 < X.K := by omega
        have h2 := hU5 a ⟨(a : ℕ) + 1, hsucc⟩ rfl
        have h3 := hmono ⟨(a : ℕ) + 1, hsucc⟩ m
          (Fin.le_iff_val_le_val.mpr (by show (a : ℕ) + 1 ≤ (m : ℕ); omega))
        have h4 := hw0 a
        have h5 : 0 ≤ (c - 2) * X.w a := mul_nonneg (by linarith) h4
        nlinarith
    have hm_lt : ∀ i ∈ I.erase (I.max' hI), i < I.max' hI := fun i hi =>
      lt_of_le_of_ne (I.le_max' i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    have hSc : c * ∑ i ∈ I.erase (I.max' hI), X.w i ≤ X.w (I.max' hI) / 7 := by
      have h := hgeo (I.erase (I.max' hI)) (I.max' hI) hm_lt
      linarith
    -- each band has at most ⌊e^{c w_i}⌋₊ ≤ e^{c w_i} primes
    have hPcard : ∀ i : Fin X.K, ((P X i).card : ℝ) ≤ Real.exp (c * X.w i) := by
      intro i
      have hsub : P X i ⊆ Finset.Icc 1 ⌊Real.exp (c * X.w i)⌋₊ := by
        intro p hp
        simp only [P, Finset.mem_filter] at hp
        have hp2 := hp.1
        rw [hband i] at hp2
        simp only [Finset.mem_filter, Finset.mem_range] at hp2
        rw [Finset.mem_Icc]
        exact ⟨hp.2.one_lt.le, Nat.lt_add_one_iff.mp hp2.1⟩
      have h1 : (P X i).card ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
        have h := Finset.card_le_card hsub
        simpa using h
      calc ((P X i).card : ℝ) ≤ ((⌊Real.exp (c * X.w i)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ Real.exp (c * X.w i) := Nat.floor_le (Real.exp_pos _).le
    -- the tuples of I \ {m}
    have hZ : ((ZTuples X I (I.max' hI)).card : ℝ) ≤
        Real.exp (c * ∑ i ∈ I.erase (I.max' hI), X.w i) := by
      have hfilter : (Finset.univ.filter (fun i : Fin X.K => i ∈ I ∧ i ≠ I.max' hI)) =
          I.erase (I.max' hI) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact and_comm
      have hsum : c * ∑ i ∈ I.erase (I.max' hI), X.w i =
          ∑ i : Fin X.K, (if i ∈ I ∧ i ≠ I.max' hI then c * X.w i else 0) := by
        rw [Finset.mul_sum, ← hfilter, Finset.sum_filter]
      rw [hsum, Real.exp_sum]
      unfold ZTuples
      rw [Fintype.card_piFinset, Nat.cast_prod]
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        split_ifs with h
        · exact hPcard i
        · simp
    -- (J+1)^K0 ≤ e^{w_m/30}
    have hJK : ((X.J : ℝ) + 1) ^ K0 ≤ Real.exp (X.w (I.max' hI) / 30) := by
      have hw := hstart (I.max' hI)
      have h1 : (30 * κ * (K0 : ℝ) + 1) * Real.log L ≤ Cflat * Real.log L :=
        mul_le_mul_of_nonneg_right hC hlogL0
      have hexp : (K0 : ℝ) * 1 + (K0 : ℝ) * (Real.log L * κ) ≤ X.w (I.max' hI) / 30 := by
        nlinarith
      have hLk : L ^ κ = Real.exp (Real.log L * κ) := Real.rpow_def_of_pos hLpos κ
      have hLk1 : 1 ≤ L ^ κ := by
        rw [hLk]; exact Real.one_le_exp (mul_nonneg hlogL0 hκ.le)
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hJ1 : (X.J : ℝ) + 1 ≤ Real.exp 1 * Real.exp (Real.log L * κ) := by
        rw [← hLk]
        nlinarith [mul_le_mul_of_nonneg_right he2 (by linarith : (0 : ℝ) ≤ L ^ κ)]
      calc ((X.J : ℝ) + 1) ^ K0 ≤ (Real.exp 1 * Real.exp (Real.log L * κ)) ^ K0 :=
            pow_le_pow_left₀ (by positivity) hJ1 K0
        _ = Real.exp ((K0 : ℝ) * 1 + (K0 : ℝ) * (Real.log L * κ)) := by
            rw [mul_pow, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
        _ ≤ Real.exp (X.w (I.max' hI) / 30) := Real.exp_le_exp.mpr hexp
    -- the omission products
    have hom : ((omissions X G).card : ℝ) ≤ ((X.J : ℝ) + 1) ^ K0 := by
      have h := (hO.1 X G).2.2 hG
      rw [hX] at h
      exact_mod_cast h
    have hprod : (products X G I (I.max' hI)).card ≤
        (omissions X G).card * (ZTuples X I (I.max' hI)).card := by
      classical
      unfold products
      exact Finset.card_image_le.trans (Finset.card_product _ _).le
    have hwm := hw0 (I.max' hI)
    calc ((products X G I (I.max' hI)).card : ℝ)
        ≤ ((omissions X G).card : ℝ) * ((ZTuples X I (I.max' hI)).card : ℝ) := by
          exact_mod_cast hprod
      _ ≤ ((X.J : ℝ) + 1) ^ K0 * Real.exp (c * ∑ i ∈ I.erase (I.max' hI), X.w i) :=
          mul_le_mul hom hZ (by positivity) (by positivity)
      _ ≤ Real.exp (X.w (I.max' hI) / 30) * Real.exp (X.w (I.max' hI) / 7) :=
          mul_le_mul hJK (Real.exp_le_exp.mpr hSc) (by positivity) (by positivity)
      _ = Real.exp (X.w (I.max' hI) / 30 + X.w (I.max' hI) / 7) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (X.w (I.max' hI) / 5) := Real.exp_le_exp.mpr (by linarith)

/-- The frozen helper, exactly as stated, from `OmissionCount` (node n57). -/
theorem productCount (hO : OmissionCount) : ProductCount :=
  ⟨products_empty, products_mem hO, count hO⟩

end EngineBProof416

import RootHypFacts479
import V1Chain

/-!
unit: proof of the frozen `RootDecomp479.HypFacts` (node n75).

Constants: `v0 = 1/32`, `L0 = exp ((16 + log (|ν| + 1)) / Cflat)`.
* band lower bound: the Chebyshev chain of Mertens (V1, copied in HF516Cheb/Interval/Chain);
 under `BHyp` the Finset `P X i` is exactly the band Finset of `Band.Vsum c (X.w i)`.
* primes `q ∈ X.band i` satisfy `exp (w_i) < q ≤ exp (c w_i) ≤ exp (L^θ)`, and `exp w_i ≥ |ν| + 1`.
* disjointness: `c w_i ≤ w_j` for `i < j` by the spacing `8 c w_i ≤ w_{i+1}` and `w ≥ 0`.
* omission: `|G \ im o| = K (J+1) - K = K J`, each value is a prime `≤ exp (L^θ)`.
-/

namespace HF516

open Reg Count Dirty Engine EngineRoot RootDecomp479 V1Proto

/-- The binding band Finset is the set of primes in `(⌊e^w⌋₊, ⌊e^{cw}⌋₊]` (any real `c`, `w`). -/
lemma band_eq' (c w : ℝ) :
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
      (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
    Nat.floor_lt (Real.exp_pos w).le]
  tauto

lemma exp16' : (3794948 : ℝ) ≤ Real.exp 16 := by
  have h := Real.exp_one_gt_d9
  have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h16]
  have : (2.7182818283 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) h.le 16
  have h2 : (3794948 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
  linarith

/-- The band bound (Mertens V1, explicit form): for `c ≥ 2`, `w ≥ 16`,
`1/32 ≤ ∑_{e^w < p ≤ e^{cw}, p prime} 1/p`. -/
theorem band_bound (c : ℝ) (hc : 2 ≤ c) (w : ℝ) (hw : 16 ≤ w) :
    (1 : ℝ) / 32 ≤ ∑ p ∈ (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), (1 : ℝ) / p := by
  rw [band_eq' c w]
  set A := ⌊Real.exp w⌋₊ with hAdef
  set B := ⌊Real.exp (c * w)⌋₊ with hBdef
  set K := ⌊w / Real.log 4⌋₊ with hKdef
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hexpw : (3794948 : ℝ) ≤ Real.exp w :=
    exp16'.trans (Real.exp_le_exp.mpr hw)
  have hA : 3794948 ≤ A := Nat.le_floor (by exact_mod_cast hexpw)
  have hAreal : (A : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
  have hA1 : (1 : ℝ) ≤ A := by
    have : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hKle : (K : ℝ) * Real.log 4 ≤ w := by
    have := Nat.floor_le (div_nonneg hw0 hlog4.le)
    rw [← hKdef] at this
    rwa [le_div_iff₀ hlog4] at this
  have hKgt : w / Real.log 4 < K + 1 := by
    have := Nat.lt_floor_add_one (w / Real.log 4)
    rwa [← hKdef] at this
  have h4K : (4 : ℝ) ^ K ≤ Real.exp w := by
    have : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr hKle
  have hprod : (A : ℝ) * 4 ^ K ≤ Real.exp (2 * w) := by
    calc (A : ℝ) * 4 ^ K ≤ Real.exp w * Real.exp w :=
          mul_le_mul hAreal h4K (by positivity) (Real.exp_pos w).le
      _ = Real.exp (2 * w) := by rw [← Real.exp_add]; ring_nf
  have hprodc : (A : ℝ) * 4 ^ K ≤ Real.exp (c * w) :=
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hnat : A * 4 ^ K ≤ B := Nat.le_floor (by push_cast; exact hprodc)
  have hlogL : Real.log ((A : ℝ) * 4 ^ K) ≤ 2 * w := by
    calc Real.log ((A : ℝ) * 4 ^ K) ≤ Real.log (Real.exp (2 * w)) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * w := Real.log_exp _
  have hchain := chain A K hA (2 * w) hlogL
  have hmono : S A (A * 4 ^ K) ≤ S A B :=
    S_mono_right (Nat.le_mul_of_pos_right A (by positivity)) hnat
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
  have hK2 : w < (K + 1) * (2 * Real.log 2) := by
    rw [div_lt_iff₀ hlog4, hl4] at hKgt
    linarith
  have hfinal : (1 : ℝ) / 32 ≤ (K : ℝ) * (Real.log 2 / 4 / (2 * w)) := by
    have hw' : 0 < w := by linarith
    rw [show (K : ℝ) * (Real.log 2 / 4 / (2 * w)) = (K * Real.log 2) / (8 * w) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  show (1 : ℝ) / 32 ≤ S A B
  linarith

/-- Spacing to ordering: with `w ≥ 0`, `c ≥ 2` and `8 c w_i ≤ w_{i+1}`, one has `c w_i ≤ w_j`
for all `i < j`. -/
lemma spacing_lt (K : ℕ) (w : Fin K → ℝ) (c : ℝ) (hc : 2 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (hsp : ∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) :
    ∀ n : ℕ, ∀ i j : Fin K, (j : ℕ) = (i : ℕ) + 1 + n → c * w i ≤ w j := by
  intro n
  induction n with
  | zero =>
    intro i j hij
    have h1 := hsp i j (by omega)
    have h2 := hw i
    nlinarith
  | succ n ih =>
    intro i j hij
    have hj : (j : ℕ) - 1 < K := by omega
    set j' : Fin K := ⟨(j : ℕ) - 1, hj⟩ with hj'
    have h1 := ih i j' (by simp [hj']; omega)
    have h2 := hsp j' j (by simp [hj']; omega)
    have h3 := hw j'
    nlinarith

theorem hypFacts : RootDecomp479.HypFacts := by
  intro ν K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hν hc hκ hθ hCflat hcθ
  set H0 : ℝ := 16 + Real.log (|(ν : ℝ)| + 1) with hH0
  have hlogν : 0 ≤ Real.log (|(ν : ℝ)| + 1) :=
    Real.log_nonneg (by linarith [abs_nonneg (ν : ℝ)])
  refine ⟨1 / 32, Real.exp (H0 / Cflat), by norm_num, ?_⟩
  intro L hL X hX k hRH
  obtain ⟨⟨hband, hspace, hstart, hJ, hY1, _hfirst⟩, hcw, hlogY, _hcmp, _heta, _hetas, _hpsi⟩ :=
    hRH
  -- L is large: Cflat * log L ≥ H0
  have hL0 : 0 < Real.exp (H0 / Cflat) := Real.exp_pos _
  have hLpos : 0 < L := lt_of_lt_of_le hL0 hL
  have hlogL : H0 / Cflat ≤ Real.log L := by
    have := Real.log_le_log hL0 hL
    rwa [Real.log_exp] at this
  have hCL : H0 ≤ Cflat * Real.log L := by
    rw [div_le_iff₀ hCflat] at hlogL
    linarith
  have hw : ∀ i : Fin X.K, H0 ≤ X.w i := fun i => hCL.trans (hstart i)
  have hw16 : ∀ i : Fin X.K, 16 ≤ X.w i := fun i => by linarith [hw i]
  have hw0 : ∀ i : Fin X.K, 0 ≤ X.w i := fun i => by linarith [hw16 i]
  have hexpw : ∀ i : Fin X.K, |(ν : ℝ)| + 1 ≤ Real.exp (X.w i) := by
    intro i
    have h1 : Real.log (|(ν : ℝ)| + 1) ≤ X.w i := by linarith [hw i]
    calc |(ν : ℝ)| + 1 = Real.exp (Real.log (|(ν : ℝ)| + 1)) :=
          (Real.exp_log (by linarith [abs_nonneg (ν : ℝ)])).symm
      _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr h1
  -- band membership
  have hmem : ∀ i : Fin X.K, ∀ q ∈ X.band i,
      q.Prime ∧ Real.exp (X.w i) < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i q hq
    rw [hband i] at hq
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    exact ⟨hq2, hq3, (Nat.le_floor_iff (Real.exp_pos _).le).mp hq1⟩
  have hA : ∀ i, ∀ q ∈ X.band i, q.Prime ∧ (q : ℝ) ≤ Real.exp (L ^ θ) ∧ ¬ (q : ℤ) ∣ ν := by
    intro i q hq
    obtain ⟨hp, hlo, hhi⟩ := hmem i q hq
    refine ⟨hp, hhi.trans (Real.exp_le_exp.mpr (hcw i)), ?_⟩
    intro hdvd
    have h1 : q ∣ ν.natAbs := Int.natCast_dvd.mp hdvd
    have h2 : q ≤ ν.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hν) h1
    have h3 : (q : ℝ) ≤ (ν.natAbs : ℝ) := by exact_mod_cast h2
    have h4 : ((ν.natAbs : ℕ) : ℝ) = |(ν : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h5 := hexpw i
    linarith
  -- disjointness
  have hord : ∀ i j : Fin X.K, i < j → c * X.w i ≤ X.w j := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    exact spacing_lt X.K X.w c hc hw0 hspace ((j : ℕ) - (i : ℕ) - 1) i j (by omega)
  have hB : ∀ i j, i ≠ j → Disjoint (X.band i) (X.band j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro q hqi hqj
    obtain ⟨_, hloi, hhii⟩ := hmem i q hqi
    obtain ⟨_, hloj, hhij⟩ := hmem j q hqj
    rcases lt_or_gt_of_ne hij with h | h
    · have := Real.exp_le_exp.mpr (hord i j h)
      linarith
    · have := Real.exp_le_exp.mpr (hord j i h)
      linarith
  -- Vb
  have hC : ∀ i, (1 : ℝ) / 32 ≤ Vb X i := by
    intro i
    have hP : P X i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ)) := by
      unfold P
      rw [hband i, Finset.filter_filter]
      apply Finset.filter_congr
      intro p _
      tauto
    unfold Vb
    rw [hP]
    exact band_bound c hc (X.w i) (hw16 i)
  -- Y and J
  have hYpos : 0 < k.Y := lt_of_lt_of_le one_pos hY1
  have hYle : k.Y ≤ Real.exp (cθ * L ^ θ) := (Real.log_le_iff_le_exp hYpos).mp hlogY
  refine ⟨hA, hB, hC, hY1, hYle, hJ, ?_⟩
  -- active omission window
  rintro ⟨G, hG, Dd, hOm, hlo, hhi⟩
  obtain ⟨o, ho, hDd⟩ := hOm
  classical
  -- cardinality of G
  have hGcard : G.card = X.K * (X.J + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Site X => q.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    have : ∀ i ∈ (Finset.univ : Finset (Fin X.K)),
        (G.filter (fun q : Site X => q.1 = i)).card = X.J + 1 := fun i _ => hG i
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hoinj : Function.Injective o := by
    intro i j hij
    have h1 := (ho i).2
    have h2 := (ho j).2
    rw [← h1, ← h2, hij]
  have himcard : (Finset.univ.image o).card = X.K := by
    rw [Finset.card_image_of_injective _ hoinj, Finset.card_univ, Fintype.card_fin]
  have himsub : Finset.univ.image o ⊆ G := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (ho i).1
  have hcard : (G \ Finset.univ.image o).card = X.K * X.J := by
    rw [Finset.card_sdiff_of_subset himsub, hGcard, himcard, Nat.mul_succ, Nat.add_sub_cancel]
  -- each remaining value is a prime at most exp (L^θ)
  have hval : ∀ q : Site X, 1 ≤ (val q : ℝ) ∧ (val q : ℝ) ≤ Real.exp (L ^ θ) := by
    intro q
    have hq : q.2.1 ∈ P X q.1 := q.2.2
    unfold P at hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqb, hqp⟩ := hq
    refine ⟨?_, (hA q.1 q.2.1 hqb).2.1⟩
    exact_mod_cast hqp.one_lt.le
  have hDdreal : (Dd : ℝ) = ∏ q ∈ G \ Finset.univ.image o, (val q : ℝ) := by
    rw [hDd, Nat.cast_prod]
  have hDd1 : (1 : ℝ) ≤ Dd := by
    rw [hDdreal]
    exact Finset.one_le_prod₀ (fun q _ => (hval q).1)
  have hDdle : (Dd : ℝ) ≤ Real.exp (L ^ θ) ^ (K0 * X.J) := by
    rw [hDdreal]
    calc ∏ q ∈ G \ Finset.univ.image o, (val q : ℝ)
        ≤ ∏ _q ∈ G \ Finset.univ.image o, Real.exp (L ^ θ) := by
          gcongr with q hq
          exact (hval q).2
      _ = Real.exp (L ^ θ) ^ (K0 * X.J) := by
          rw [Finset.prod_const, hcard, hX]
  constructor
  · linarith
  · exact hlo.trans hDdle

end HF516

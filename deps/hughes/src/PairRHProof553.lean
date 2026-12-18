import PairRH

namespace EnginePairPlan
open Reg Count Dirty Engine EngineRoot

lemma rh_prime {X : Data} (q : Site X) : (val q).Prime :=
  (Finset.mem_filter.mp q.2.property).2

lemma rh_bounds {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ}
    {X : Data} {hX : X.K = K0} {k : Kern}
    (h : BHyp K0 hK0 c κ Cflat cY L X hX k) (q : Site X) :
    Real.exp (X.w q.1) < (val q : ℝ) ∧
      (val q : ℝ) ≤ Real.exp (c * X.w q.1) := by
  have hm := (Finset.mem_filter.mp q.2.property).1
  change val q ∈ X.band q.1 at hm
  rw [h.1 q.1] at hm
  obtain ⟨hr, hp, hl⟩ := Finset.mem_filter.mp hm
  refine ⟨hl, ?_⟩
  have hn : val q ≤ ⌊Real.exp (c * X.w q.1)⌋₊ := by
    have := Finset.mem_range.mp hr
    omega
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le)

lemma rh_mono {n : ℕ} {w : Fin n → ℝ}
    (h : ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) → w i ≤ w j) : Monotone w := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact h i.castSucc i.succ rfl

lemma rh_card {X : Data} {G : Finset (Site X)} (hG : IsG (setup X) G) :
    G.card = X.K * (X.J + 1) := by
  classical
  calc
    G.card = ∑ i : Fin X.K, (G.filter (fun q => q.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ _i : Fin X.K, (X.J + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hG i
    _ = X.K * (X.J + 1) := by simp

theorem rh_main : RH := by
  classical
  intro K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k h
  have hb := h.1
  constructor
  · intro hc hC hL
    have hw : ∀ i : Fin X.K, 0 < X.w i := by
      intro i
      exact lt_of_lt_of_le (mul_pos hC (Real.log_pos hL)) (hb.2.2.1 i)
    have hm : Monotone X.w := rh_mono (fun i j hij => by
      have hs := hb.2.1 i j hij
      have hi := hw i
      nlinarith)
    have hsep : ∀ i j : Fin X.K, i < j → c * X.w i ≤ X.w j := by
      intro i j hij
      let t : Fin X.K := ⟨i.val + 1, by have := j.isLt; exact lt_of_le_of_lt hij this⟩
      have hs := hb.2.1 i t rfl
      have ht : t ≤ j := hij
      have hm' := hm ht
      have hi := hw i
      have hcw : 0 ≤ c * X.w i := mul_nonneg (by linarith) hi.le
      linarith
    intro q q' heq
    have hq := rh_bounds hb q
    have hq' := rh_bounds hb q'
    have hi : q.1 = q'.1 := by
      rcases lt_trichotomy q.1 q'.1 with hlt | he | hgt
      · have hs := Real.exp_le_exp.mpr (hsep q.1 q'.1 hlt)
        have hv : (val q : ℝ) = (val q' : ℝ) := congrArg Nat.cast heq
        linarith
      · exact he
      · have hs := Real.exp_le_exp.mpr (hsep q'.1 q.1 hgt)
        have hv : (val q : ℝ) = (val q' : ℝ) := congrArg Nat.cast heq
        linarith
    rcases q with ⟨i, p⟩
    rcases q' with ⟨j, p'⟩
    dsimp at hi
    subst j
    have hp : p = p' := Subtype.ext heq
    exact congrArg (Sigma.mk i) hp
  · intro G hG Dd ho
    obtain ⟨o, ho, rfl⟩ := ho
    have hv : ∀ q : Site X, 1 ≤ val q := fun q => (rh_prime q).one_le
    constructor
    · exact Finset.one_le_prod (fun q _ => hv q)
    · have hsub : G \ Finset.univ.image o ⊆ G := Finset.sdiff_subset
      have hprod : (∏ q ∈ G \ Finset.univ.image o, (val q : ℝ)) ≤
          ∏ q ∈ G, (val q : ℝ) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hsub
          (fun q _ => Nat.cast_nonneg _) (fun q _ _ => by exact_mod_cast hv q)
      have hbnd : ∀ q : Site X, (val q : ℝ) ≤ Real.exp (L ^ θ) := by
        intro q
        exact (rh_bounds hb q).2.trans (Real.exp_le_exp.mpr (h.2.1 q.1))
      have hprod' : (∏ q ∈ G, (val q : ℝ)) ≤ Real.exp (L ^ θ) ^ G.card := by
        calc
          _ ≤ ∏ _q ∈ G, Real.exp (L ^ θ) :=
            Finset.prod_le_prod₀ (fun q _ => Nat.cast_nonneg _) (fun q _ => hbnd q)
          _ = _ := by simp
      push_cast
      calc
        _ ≤ Real.exp (L ^ θ) ^ G.card := hprod.trans hprod'
        _ = Real.exp ((X.K : ℝ) * ((X.J : ℝ) + 1) * L ^ θ) := by
          rw [← Real.exp_nat_mul, rh_card hG]
          push_cast
          rfl

end EnginePairPlan

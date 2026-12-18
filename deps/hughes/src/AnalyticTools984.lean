import ClassErrorTools984
noncomputable section
open Classical Finset Dirty EngineEnd CofTypeI959 CofTypeICoarse959 CofTypeIAssembly972
namespace CofAnalyticTools984

theorem prime_condition {X : Data} {x θ f : ℝ} {fa : ℕ} {ν : ℤ}
    (hfa : 1 ≤ fa) (hν : ν ≠ 0) (hb : TypeI.Bands X x θ f)
    (hB : (badModulus fa ν : ℝ) ≤ f) :
    ∀ i : Fin X.K, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν := by
  intro i p hp hd
  obtain ⟨k,hk⟩ := hd
  have hdN : p ∣ ν.natAbs := ⟨k.natAbs, by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hk⟩
  have hpM : (p : ℝ) ≤ ν.natAbs := by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hν) hdN
  have hfaR : (1 : ℝ) ≤ fa := by exact_mod_cast hfa
  have hMB : (ν.natAbs : ℝ) ≤ (badModulus fa ν : ℝ) := by
    simp only [badModulus, Nat.cast_mul]
    nlinarith [(Nat.cast_nonneg ν.natAbs : (0 : ℝ) ≤ ν.natAbs)]
  have hlt := (hb.2.2 i p hp).1
  linarith

theorem progression (hAp : TypeI.ApBody) (K0 : ℕ) (θ : ℝ) (fa : ℕ) (v1 : ℝ) (ν : ℤ)
    (hK : 1 ≤ K0) (hθ : 0 < θ) (hθ1 : θ < 1) (hfa : 1 ≤ fa) (hν : ν ≠ 0) :
    ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x → ∀ (X : Data), X.K = K0 →
      ∀ (f : ℝ) (ξ γ : ℕ → ℂ) (q : ℕ),
        TypeI.Bands X x θ f → (∀ i : Fin X.K, Vb X i ≤ v1) →
        (badModulus fa ν : ℝ) ≤ f → (∀ n, ‖ξ n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
        1 ≤ q → (q : ℝ) ≤ x^(9/20 : ℝ) →
        (∑ N ∈ (Icc (lower x fa ν) (upper x fa ν)).filter
          (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (q : ℤ)]), ‖TypeI.Fb X ξ γ N‖) ≤ C*x/q := by
  obtain ⟨Ca,xa,ha⟩ := hAp K0 θ (4*(fa : ℝ)) v1 ν hK hθ hθ1 (by positivity) hν
  refine ⟨max Ca 0, max xa (max (Real.exp 1) ((ν.natAbs : ℝ)+2)), le_max_right _ _, ?_⟩
  intro x hx X hX f ξ γ q hBands hV hB hξ hγ hq hqPow
  have hxa : xa ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hx
  have hxν : (ν.natAbs : ℝ)+2 ≤ x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlohi := CofClassError984.endpoints x fa ν hfa hxν
  have hh := ha x hxa X hX f ξ γ q hBands hV (prime_condition hfa hν hBands hB) hξ hγ hq hqPow
  have hsub : (Icc (lower x fa ν) (upper x fa ν)).filter
      (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (q : ℤ)]) ⊆
      (Icc 1 ⌊4*(fa : ℝ)*x⌋₊).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (q : ℤ)]) := by
    intro N hN
    obtain ⟨hNi,hNc⟩ := mem_filter.mp hN
    have hNl := (mem_Icc.mp hNi).1
    have hNu := (mem_Icc.mp hNi).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlohi.1.trans hNl,
      Nat.le_floor ((by exact_mod_cast hNu : (N : ℝ) ≤ upper x fa ν).trans hlohi.2)⟩,hNc⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ => norm_nonneg _)).trans (hh.trans ?_)
  apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ q)
  exact mul_le_mul_of_nonneg_right (le_max_left Ca 0) hxpos.le

theorem growth (κ H : ℝ) (B : ℕ) (hκ : κ < 1) (hH : 1 ≤ H) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 2 ≤ Rough.Zc x κ ∧
        (B : ℝ) ≤ Rough.Zc x κ ∧ Real.log x^H ≤ Rough.Zc x κ := by
  have hHp : 0 < H := by linarith
  have hsmall := (isLittleO_log_rpow_atTop (by linarith : 0 < 1-κ)).bound
    (by positivity : (0 : ℝ) < 1/H)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hsmall
  let M : ℝ := max T (max 2 (B : ℝ))
  refine ⟨Real.exp M, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLM : M ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hL2 : 2 ≤ Real.log x := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hLM
  have hBL : (B : ℝ) ≤ Real.log x := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hLM
  have hL1 : 1 ≤ Real.log x := by linarith
  have hLp : 0 < Real.log x := by linarith
  have ht := hT (Real.log x) ((le_max_left _ _).trans hLM)
  have hlog : Real.log (Real.log x) ≤ Real.log x^(1-κ)/H := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg hLp.le _), div_eq_mul_inv, mul_comm, mul_one] using ht
  have hprod := (le_div_iff₀ hHp).mp hlog
  have hpower : Real.log x^H ≤ Rough.Zc x κ := by
    rw [Real.rpow_def_of_pos hLp, Rough.Zc]
    exact Real.exp_le_exp.mpr hprod
  have hLpow : Real.log x ≤ Real.log x^H := by
    calc
      _ = Real.log x^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 hH
  have hM0 : 0 ≤ M := by
    have hh : (2 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  exact ⟨(Real.one_le_exp hM0).trans hx, hL1,
    hL2.trans (hLpow.trans hpower), hBL.trans (hLpow.trans hpower), hpower⟩

end CofAnalyticTools984

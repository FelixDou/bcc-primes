import MvPlan

/-!
# Proof of `ArcsMVPlan.Sob` (MeanValue, the paper line 1111)

`|F(t)|² ≤ ∫_{t-1/2}^{t+1/2} (|F(s)|² + 2 |F(s)| |G(s)|) ds` for `F = dpoly N a` and
`G = dpoly N (fun n => a n * (i log n))`.

Argument.
1. `F` is differentiable with `F' = G` (termwise: `d/dx n^{ix} = n^{ix} (i log n)` for `n ≥ 1`).
2. `φ = |F|²` has `φ' = 2 ⟪F, G⟫_ℝ`, so `|φ'| ≤ 2 |F| |G|`.
3. For `s ∈ [t - 1/2, t + 1/2]`, the fundamental theorem of calculus gives
 `φ(t) - φ(s) = ∫_s^t φ' ≤ ∫_{t-1/2}^{t+1/2} |φ'| =: C`.
4. Integrate `φ(t) ≤ φ(s) + C` over `s ∈ [t - 1/2, t + 1/2]` (length `1`):
 `φ(t) ≤ ∫ φ + C ≤ ∫ φ + ∫ 2 |F| |G| = ∫ (φ + 2 |F| |G|)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SobGate663

open Complex ArcsMV MeasureTheory

/-- `d/dx n^{ix} = n^{ix} (i log n)` for `n ≥ 1`. -/
theorem cpow_hasDerivAt (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (n : ℂ) ^ ((x : ℂ) * I))
      ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ))) t := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h := (((hasDerivAt_id (t : ℂ)).mul_const I).const_cpow (Or.inl hn0)).comp_ofReal
  have e : (n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ)) =
      (n : ℂ) ^ (id (t : ℂ) * I) * Complex.log (n : ℂ) * (1 * I) := by
    rw [← Complex.natCast_log]
    simp only [id_eq, one_mul]
    ring
  rw [e]
  exact h

/-- The explicit form of `dpoly N a` as a function. -/
theorem dpoly_eq_fun (N : ℕ) (a : ℕ → ℂ) :
    dpoly N a = fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I) := by
  funext s
  rfl

/-- `F = dpoly N a` is differentiable, with derivative `dpoly N (fun n => a n * (i log n))`. -/
theorem dpoly_hasDerivAt (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (dpoly N a)
      (dpoly N (fun n => a n * (I * (Real.log (n : ℝ) : ℂ))) t) t := by
  have h : HasDerivAt (fun s : ℝ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ ((s : ℂ) * I))
      (∑ n ∈ Finset.Icc 1 N,
        a n * ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ)))) t :=
    HasDerivAt.fun_sum (fun n hn =>
      (cpow_hasDerivAt n (Finset.mem_Icc.mp hn).1 t).const_mul (a n))
  have e : dpoly N (fun n => a n * (I * (Real.log (n : ℝ) : ℂ))) t =
      ∑ n ∈ Finset.Icc 1 N,
        a n * ((n : ℂ) ^ ((t : ℂ) * I) * (I * (Real.log (n : ℝ) : ℂ))) := by
    unfold dpoly
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [dpoly_eq_fun N a, e]
  exact h

/-- Every `dpoly N a` is continuous in `t`. -/
theorem dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) :=
  continuous_iff_continuousAt.2 fun t => (dpoly_hasDerivAt N a t).continuousAt

/-- The pointwise Sobolev bound for any `F : ℝ → ℂ` with continuous derivative `G`. -/
theorem sob_general (F G : ℝ → ℂ) (hF : ∀ s, HasDerivAt F (G s) s) (hGc : Continuous G)
    (t : ℝ) :
    ‖F t‖ ^ 2 ≤ ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖F s‖ ^ 2 + 2 * ‖F s‖ * ‖G s‖) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  -- `φ = ‖F‖ ^ 2` and its derivative `φ' = 2 ⟪F, G⟫_ℝ`
  have hφ : ∀ s, HasDerivAt (fun x => ‖F x‖ ^ 2) (2 * inner ℝ (F s) (G s)) s :=
    fun s => (hF s).norm_sq
  have hφ'c : Continuous (fun s => 2 * inner ℝ (F s) (G s)) :=
    continuous_const.mul (hFc.inner hGc)
  have hφ'le : ∀ s, ‖2 * inner ℝ (F s) (G s)‖ ≤ 2 * ‖F s‖ * ‖G s‖ := by
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (F s) (G s)) (by norm_num)
  have hAB : t - 1 / 2 ≤ t + 1 / 2 := by linarith
  have hBA : t + 1 / 2 - (t - 1 / 2) = 1 := by ring
  -- `C = ∫ |φ'|` over the whole interval
  have hC : ∀ s ∈ Set.Icc (t - 1 / 2) (t + 1 / 2),
      ‖F t‖ ^ 2 - ‖F s‖ ^ 2 ≤
        ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
    intro s hs
    have ht : t ∈ Set.Icc (t - 1 / 2) (t + 1 / 2) := ⟨by linarith, by linarith⟩
    have hftc : ∫ u in s..t, 2 * inner ℝ (F u) (G u) = ‖F t‖ ^ 2 - ‖F s‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x)
        (hφ'c.intervalIntegrable s t)
    have hsub : Set.uIoc s t ⊆ Set.Ioc (t - 1 / 2) (t + 1 / 2) := by
      intro x hx
      rw [Set.mem_uIoc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_le_of_lt hs.1 h1, le_trans h2 ht.2⟩
      · exact ⟨lt_of_le_of_lt ht.1 h1, le_trans h2 hs.2⟩
    have h1 : ‖∫ u in s..t, 2 * inner ℝ (F u) (G u)‖ ≤
        ∫ u in Set.uIoc s t, ‖2 * inner ℝ (F u) (G u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    have h2 : ∫ u in Set.uIoc s t, ‖2 * inner ℝ (F u) (G u)‖ ≤
        ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
      apply setIntegral_mono_set
      · exact (hφ'c.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      · exact Filter.Eventually.of_forall (fun u => norm_nonneg _)
      · exact hsub.eventuallyLE
    have h3 : ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ =
        ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ :=
      (intervalIntegral.integral_of_le hAB).symm
    rw [← hftc]
    calc ∫ u in s..t, 2 * inner ℝ (F u) (G u)
        ≤ ‖∫ u in s..t, 2 * inner ℝ (F u) (G u)‖ := Real.le_norm_self _
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
  have hint1 : IntervalIntegrable (fun s => ‖F s‖ ^ 2) volume (t - 1 / 2) (t + 1 / 2) :=
    (hFc.norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s => 2 * ‖F s‖ * ‖G s‖) volume
      (t - 1 / 2) (t + 1 / 2) :=
    ((continuous_const.mul hFc.norm).mul hGc.norm).intervalIntegrable _ _
  have hintC : IntervalIntegrable (fun s => ‖2 * inner ℝ (F s) (G s)‖) volume
      (t - 1 / 2) (t + 1 / 2) :=
    hφ'c.norm.intervalIntegrable _ _
  -- integrate `φ(t) ≤ φ(s) + C` over `s`
  have step2 : ‖F t‖ ^ 2 ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
      ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := by
    have h := intervalIntegral.integral_mono_on hAB
      (intervalIntegrable_const (c := ‖F t‖ ^ 2))
      (hint1.add (intervalIntegrable_const
        (c := ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖)))
      (fun s hs => by have := hC s hs; linarith)
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint1 intervalIntegrable_const,
      intervalIntegral.integral_const, hBA, one_smul, one_smul] at h
    exact h
  have step3 : ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ ≤
      ∫ s in (t - 1 / 2)..(t + 1 / 2), 2 * ‖F s‖ * ‖G s‖ :=
    intervalIntegral.integral_mono_on hAB hintC hint2 (fun s _ => hφ'le s)
  calc ‖F t‖ ^ 2
      ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
          ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖2 * inner ℝ (F u) (G u)‖ := step2
    _ ≤ (∫ s in (t - 1 / 2)..(t + 1 / 2), ‖F s‖ ^ 2) +
          ∫ s in (t - 1 / 2)..(t + 1 / 2), 2 * ‖F s‖ * ‖G s‖ := by linarith
    _ = ∫ s in (t - 1 / 2)..(t + 1 / 2), (‖F s‖ ^ 2 + 2 * ‖F s‖ * ‖G s‖) :=
        (intervalIntegral.integral_add hint1 hint2).symm

/-- **Sob** (the paper line 1111), the frozen statement `ArcsMVPlan.Sob` of MvPlan.lean. -/
theorem sob : ArcsMVPlan.Sob := by
  unfold ArcsMVPlan.Sob
  intro N a t
  exact sob_general (dpoly N a) (dpoly N (fun n => a n * (Complex.I * (Real.log (n : ℝ) : ℂ))))
    (dpoly_hasDerivAt N a) (dpoly_continuous N _) t

end SobGate663

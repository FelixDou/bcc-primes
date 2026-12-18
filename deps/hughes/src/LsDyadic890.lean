import LsIntervals890

namespace Price890

open Classical Finset

lemma primitive_product_bound (hLS : TypeIPlan.LargeSieve) {Q : ℕ} (hQ : 1 ≤ Q) (M N L H : ℕ)
    (A B : Finset ℕ) (hA : A ⊆ Ioc M (M + N)) (hB : B ⊆ Ioc L (L + H))
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ∑ j ∈ range Q, ((j + 1 : ℕ) : ℝ) / (j + 1).totient *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun ψ => ψ.IsPrimitive),
        ‖∑ n ∈ A, a n * ψ (n : ZMod (j + 1))‖ *
        ‖∑ n ∈ B, b n * ψ (n : ZMod (j + 1))‖ ≤
      Real.sqrt (((N : ℝ) + 2 * (Q : ℝ) ^ 2) * N) *
      Real.sqrt (((H : ℝ) + 2 * (Q : ℝ) ^ 2) * H) := by
  classical
  let w : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ :=
    fun i => ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient
  let f : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ :=
    fun i => ‖∑ n ∈ A, a n * i.2 (n : ZMod (i.1 + 1))‖
  let g : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ :=
    fun i => ‖∑ n ∈ B, b n * i.2 (n : ZMod (i.1 + 1))‖
  have hw : ∀ i ∈ primitiveIndices Q, 0 ≤ w i := fun i _ => by dsimp [w]; positivity
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (primitiveIndices Q)
    (fun i => Real.sqrt (w i) * f i) (fun i => Real.sqrt (w i) * g i)
  have heq : ∀ i ∈ primitiveIndices Q,
      (Real.sqrt (w i) * f i) * (Real.sqrt (w i) * g i) = w i * (f i * g i) := by
    intro i hi
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi)]
  have hsquare : ∀ (u : (Σ j : ℕ, DirichletCharacter ℂ (j + 1)) → ℝ),
      ∀ i ∈ primitiveIndices Q, (Real.sqrt (w i) * u i) ^ 2 = w i * u i ^ 2 := by
    intro u i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [sum_congr rfl heq, sum_congr rfl (hsquare f), sum_congr rfl (hsquare g)] at hcs
  have hfirst := mlsSubset hLS hQ M N A hA a ha
  have hsecond := mlsSubset hLS hQ L H B hB b hb
  have hsqrt := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hfirst)
    (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simpa [primitiveIndices, w, f, g, sum_sigma, mul_sum] using hsqrt

lemma window_weight (R : ℝ) (hR : 0 < R) (q : ℕ) (hq : R ≤ (q : ℝ)) :
    1 / (q.totient : ℝ) ≤ R⁻¹ * ((q : ℝ) / q.totient) := by
  have hh : (1 : ℝ) ≤ R⁻¹ * (q : ℝ) := by
    rw [inv_mul_eq_div, le_div_iff₀ hR]
    simpa using hq
  calc
    _ ≤ (R⁻¹ * (q : ℝ)) / q.totient :=
      div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
    _ = _ := by ring

theorem lsDyadic_of (hLS : TypeIPlan.LargeSieve) : TypeIPlan.LsDyadic := by
  classical
  intro R Y H d A α β hR hY hd hA hα hβ
  let Q : ℕ := ⌊2 * R⌋₊
  let a : ℕ → ℂ := fun n => if Nat.Coprime n d then α n else 0
  let b : ℕ → ℂ := fun n => if Nat.Coprime n d then β n else 0
  have ha : ∀ n, ‖a n‖ ≤ 1 := by
    intro n
    dsimp [a]
    split_ifs
    · exact hα n
    · simp
  have hb : ∀ n, ‖b n‖ ≤ 1 := by
    intro n
    dsimp [b]
    split_ifs
    · exact hβ n
    · simp
  have hQ : 1 ≤ Q := by
    apply (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * R)).mpr
    norm_num
    linarith
  have hAI : A ⊆ Ioc Y (Y + Y) := by simpa [two_mul] using hA
  have hBI : Icc 1 H ⊆ Ioc 0 (0 + H) := by
    intro n hn
    simp only [mem_Icc, mem_Ioc, zero_add] at hn ⊢
    omega
  let v : ℕ → ℝ := fun j =>
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
        (fun ψ => ψ.IsPrimitive),
      ‖∑ n ∈ A, a n * ψ (n : ZMod (j + 1))‖ *
      ‖∑ n ∈ Icc 1 H, b n * ψ (n : ZMod (j + 1))‖
  have hv : ∀ j, 0 ≤ v j := by
    intro j
    exact sum_nonneg (fun ψ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hprod := primitive_product_bound hLS hQ Y Y 0 H A (Icc 1 H) hAI hBI a b ha hb
  have hmain :
      ∑ j ∈ (range Q).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
        (1 / ((j + 1).totient : ℝ)) * v j ≤
      R⁻¹ * Real.sqrt (((Y : ℝ) + 2 * (Q : ℝ) ^ 2) * Y) *
        Real.sqrt (((H : ℝ) + 2 * (Q : ℝ) ^ 2) * H) := by
    calc
      _ ≤ ∑ j ∈ (range Q).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
          (R⁻¹ * (((j + 1 : ℕ) : ℝ) / (j + 1).totient)) * v j := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right
          (window_weight R (by linarith) (j + 1) (mem_filter.mp hj).2.le) (hv j)
      _ = R⁻¹ * ∑ j ∈ (range Q).filter (fun j => R < ((j + 1 : ℕ) : ℝ)),
          (((j + 1 : ℕ) : ℝ) / (j + 1).totient) * v j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
      _ ≤ R⁻¹ * ∑ j ∈ range Q,
          (((j + 1 : ℕ) : ℝ) / (j + 1).totient) * v j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro j hj hj'
        exact mul_nonneg (by positivity) (hv j)
      _ ≤ _ := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ R⁻¹)
  simpa [Q, v, a, b, ite_mul] using hmain

end Price890

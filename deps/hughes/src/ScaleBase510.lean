import RootEdgeScaleFacts487

namespace ScaleBase510
open Reg Count Dirty Engine EngineRoot RootEdge487

lemma geometric_sum (n : ℕ) (a : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i j : Fin (n+1), (i:ℕ)+1 = (j:ℕ) → 16 * a i ≤ a j) :
    (∑ i, a i) ≤ (16/15:ℝ) * a (Fin.last n) := by
  induction n with
  | zero =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.sum_univ_zero, add_zero, Fin.last_zero]
      nlinarith [ha 0]
  | succ n ih =>
      have hprev := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
        (fun i j h => hstep i.castSucc j.castSucc h)
      rw [Fin.sum_univ_castSucc]
      have hlast := hstep (Fin.last n).castSucc (Fin.last (n+1)) (by simp)
      nlinarith

lemma geometric_cap (n : ℕ) (a : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i j : Fin n, (i:ℕ)+1 = (j:ℕ) → 16 * a i ≤ a j)
    (hcap : ∀ i, a i ≤ M) : (∑ i, a i) ≤ (16/15:ℝ) * M := by
  cases n with
  | zero => simp; positivity
  | succ n =>
      exact le_trans (geometric_sum n a ha hstep)
        (mul_le_mul_of_nonneg_left (hcap _) (by norm_num))

lemma band_cap (X : Data) (K0 : ℕ) (hK0 : 1 ≤ K0) (hX : X.K = K0)
    (c κ Cflat cY L : ℝ) (k : Kern) (hb : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) : (p : ℝ) ≤ Real.exp (c * X.w i) := by
  have hm := (Finset.mem_filter.mp hp).1
  rw [hb.1 i] at hm
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  have hn : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by omega
  exact le_trans (by exact_mod_cast hn) (Nat.floor_le (Real.exp_pos _).le)

lemma ratio_cap (X : Data) (K0 : ℕ) (hK0 : 1 ≤ K0) (hX : X.K = K0)
    (c κ Cflat cY L : ℝ) (k : Kern) (hb : BHyp K0 hK0 c κ Cflat cY L X hX k)
    (i : Fin X.K) : ((P X i).card : ℝ) / Vb X i ≤ Real.exp (c * X.w i) := by
  have hV : 0 ≤ Vb X i := by unfold Vb; positivity
  by_cases hz : Vb X i = 0
  · rw [hz, div_zero]
    exact (Real.exp_pos _).le
  have hpV : 0 < Vb X i := lt_of_le_of_ne hV (Ne.symm hz)
  apply (div_le_iff₀ hpV).mpr
  calc ((P X i).card : ℝ) = ∑ p ∈ P X i, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ P X i, Real.exp (c * X.w i) * (1 / (p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2.pos
      have hpr : (0:ℝ) < p := by exact_mod_cast hpp
      have hcap := band_cap X K0 hK0 hX c κ Cflat cY L k hb i p hp
      rw [mul_one_div, le_div_iff₀ hpr]
      simpa using hcap
    _ = Real.exp (c * X.w i) * Vb X i := by rw [Vb, Finset.mul_sum]

lemma omission_bound (X : Data) (G : Finset (Site X)) (D : ℕ) (c : ℝ)
    (hG : IsG (setup X) G) (hD : IsOmission X G D)
    (hcap : ∀ q : Site X, (val q : ℝ) ≤ Real.exp (c * X.w q.1)) :
    1 ≤ D ∧ (D:ℝ) ≤ Real.exp ((X.J:ℝ) * H X c) := by
  classical
  obtain ⟨o, ho, rfl⟩ := hD
  let T : Finset (Site X) := G \ Finset.univ.image o
  have heq (i : Fin X.K) : T.filter (fun q => q.1 = i) =
      (G.filter (fun q => q.1 = i)).erase (o i) := by
    ext q
    simp only [T, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hqG, hqo⟩, hqi⟩
      exact ⟨fun h => hqo ⟨i, h.symm⟩, hqG, hqi⟩
    · rintro ⟨hqne, hqG, hqi⟩
      refine ⟨⟨hqG, ?_⟩, hqi⟩
      rintro ⟨j, hj⟩
      have hji : j = i := by rw [← (ho j).2, hj, hqi]
      subst j
      exact hqne hj.symm
  have hcard (i : Fin X.K) : (T.filter (fun q => q.1 = i)).card = X.J := by
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr (ho i))]
    have hg : (G.filter (fun q => q.1 = i)).card = X.J+1 := hG i
    omega
  have hpos : 1 ≤ ∏ q ∈ T, val q := by
    apply Finset.one_le_prod
    intro q hq
    exact (Finset.mem_filter.mp q.2.2).2.one_le
  refine ⟨hpos, ?_⟩
  change ((∏ q ∈ T, val q : ℕ):ℝ) ≤ _
  push_cast
  calc (∏ q ∈ T, (val q:ℝ)) =
      ∏ i : Fin X.K, ∏ q ∈ T.filter (fun q => q.1 = i), (val q:ℝ) :=
        (Finset.prod_fiberwise T (fun q => q.1) (fun q => (val q:ℝ))).symm
    _ ≤ ∏ i : Fin X.K, Real.exp (c * X.w i) ^ X.J := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Finset.prod_nonneg (fun q hq => Nat.cast_nonneg _)
      · intro i hi
        calc (∏ q ∈ T.filter (fun q => q.1 = i), (val q:ℝ)) ≤
              ∏ q ∈ T.filter (fun q => q.1 = i), Real.exp (c * X.w i) := by
                apply Finset.prod_le_prod₀
                · intro q hq; exact Nat.cast_nonneg _
                · intro q hq
                  have hqi := (Finset.mem_filter.mp hq).2
                  simpa only [hqi] using hcap q
          _ = Real.exp (c * X.w i) ^ X.J := by rw [Finset.prod_const, hcard]
    _ = Real.exp ((X.J:ℝ) * H X c) := by
      simp_rw [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      congr 1
      rw [H, Finset.mul_sum]

end ScaleBase510

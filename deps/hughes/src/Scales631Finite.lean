import HeadPlan602

namespace Scales631
open Reg Dirty Engine EngineRoot Finset

lemma group_card {X : Data} {G : Finset (Site X)} (hG : IsG (setup X) G) :
    G.card = X.K * (X.J + 1) := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun q : Site X => q.1) (s := G) (t := Finset.univ) (by simp)
  calc
    G.card = ∑ i : Fin X.K, (G.filter (fun q => q.1 = i)).card := h
    _ = ∑ _i : Fin X.K, (X.J + 1) := Finset.sum_congr rfl (fun i _ => hG i)
    _ = X.K * (X.J + 1) := by simp

lemma prime_cap {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ θ A0 Cflat cY cθ ηm L : ℝ}
    {ψ : ℝ → ℝ} {X : Data} {hX : X.K = K0} {k : Kern}
    (h : RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k)
    (i : Fin X.K) (p : ℕ) (hp : p ∈ P X i) :
    (p : ℝ) ≤ Real.exp (L ^ θ) := by
  have hb : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  rw [h.1.1 i] at hb
  have hpN : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  calc
    (p : ℝ) ≤ (⌊Real.exp (c * X.w i)⌋₊ : ℕ) := by exact_mod_cast hpN
    _ ≤ Real.exp (c * X.w i) := Nat.floor_le (le_of_lt (Real.exp_pos _))
    _ ≤ Real.exp (L ^ θ) := Real.exp_le_exp.mpr (h.2.1 i)

lemma omission_cap {X : Data} {G : Finset (Site X)} (hG : IsG (setup X) G)
    {B : ℝ} (hB : ∀ q : Site X, (val q : ℝ) ≤ Real.exp B)
    {D : ℕ} (hD : IsOmission X G D) :
    (D : ℝ) ≤ Real.exp ((X.K : ℝ) * (X.J + 1) * B) := by
  classical
  rcases hD with ⟨o, ho, rfl⟩
  have hsub : ∏ q ∈ G \ Finset.univ.image o, val q ≤ ∏ q ∈ G, val q := by
    apply Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
    intro q _ _
    exact (Finset.mem_filter.mp q.2.2).2.one_lt.le
  calc
    ((∏ q ∈ G \ Finset.univ.image o, val q : ℕ) : ℝ) ≤
        ((∏ q ∈ G, val q : ℕ) : ℝ) := by exact_mod_cast hsub
    _ = ∏ q ∈ G, (val q : ℝ) := by simp only [Nat.cast_prod]
    _ ≤ ∏ _q ∈ G, Real.exp B := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun q _ => hB q)
    _ = Real.exp B ^ G.card := by rw [Finset.prod_const]
    _ = Real.exp ((G.card : ℝ) * B) := (Real.exp_nat_mul B G.card).symm
    _ = Real.exp ((X.K : ℝ) * (X.J + 1) * B) := by rw [group_card hG]; push_cast; rfl

end Scales631

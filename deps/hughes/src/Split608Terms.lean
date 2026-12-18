import Split608Arithmetic

namespace Split608
open Dirty EngineEnd EngineHead Classical

lemma term_difference (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ) (m kk r s : ℤ)
    (ha : 0 < a) (hab : Nat.Coprime a b)
    (hM : 0 < M) (hN : 0 < N) (hν : |(ν : ℝ)| < M * N)
    (hα : ∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ))
    (hβ : ∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ)) :
    (if rawQ ν a b m kk r s then
      α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0) -
      α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
        Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b =
      Dterm k L A0 ν α β a b m kk r s := by
  classical
  by_cases hm : α m = 0
  · simp [hm, Dterm]
  by_cases hk : β kk = 0
  · simp [hk, Dterm]
  have hp := supported_positive ν M N m kk hM hN hν (hα m hm) (hβ kk hk)
  rw [raw_iff_cross ν a b m kk r s ha hab hp]
  unfold Dterm
  split_ifs <;> ring

lemma full_difference (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ)
    (α β : ℤ → ℂ) (a b : ℕ)
    (ha : 0 < a) (hab : Nat.Coprime a b)
    (hM : 0 < M) (hN : 0 < N) (hν : |(ν : ℝ)| < M * N)
    (hα : ∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ))
    (hβ : ∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ)) :
    ((k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
      ((∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          if rawQ ν a b m kk r s then
            α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0) -
       ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) *
            Hnu k L A0 ν ((b : ℤ) * m * kk - (a : ℤ) * r * s) a b) =
      Dfull k L A0 ν α β M N a b := by
  classical
  unfold Dfull
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _hm
  apply Finset.sum_congr rfl
  intro kk _hk
  apply Finset.sum_congr rfl
  intro r _hr
  apply Finset.sum_congr rfl
  intro s _hs
  exact term_difference k L A0 ν M N α β a b m kk r s ha hab hM hN hν hα hβ

end Split608

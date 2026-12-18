import MajFoldPlan

namespace ArcPointGate839.Split
open ArcsFold.ArcsMJ

noncomputable def parts (q B : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q)

theorem split_filter (hsplit : S0Split) (q B n : ℕ) (hq : 1 ≤ q)
    (hn : 1 ≤ n) (hnB : n ≤ B) (f : ℕ → ℂ) :
    (∑ d ∈ parts q B, if d ∣ n ∧ Nat.Coprime (n / d) q then f d else 0) =
      f (s0Part q n) := by
  classical
  obtain ⟨hs, hsdvd, hsprime, hscop, hsquot, hsmul, hunique⟩ := (hsplit q hq).1 n hn
  have hmem : s0Part q n ∈ parts q B := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hs, (Nat.le_of_dvd (by omega) hsdvd).trans hnB⟩, hsprime⟩
  rw [Finset.sum_eq_single (s0Part q n)]
  · exact if_pos ⟨hsdvd, hscop⟩
  · intro d hd hds
    by_cases hm : d ∣ n ∧ Nat.Coprime (n / d) q
    · have heq := hunique d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 hm.1
        (Finset.mem_filter.mp hd).2 hm.2
      exact (hds heq).elim
    · simp only [hm, ite_false]
  · exact fun hnot => (hnot hmem).elim

theorem split_sum {ι : Type*} (I : Finset ι) (n : ι → ℕ) (f : ℕ → ι → ℂ)
    (hsplit : S0Split) (q B : ℕ) (hq : 1 ≤ q)
    (hn : ∀ i ∈ I, 1 ≤ n i) (hB : ∀ i ∈ I, n i ≤ B) :
    (∑ i ∈ I, f (s0Part q (n i)) i) =
      ∑ d ∈ parts q B, ∑ i ∈ I,
        if d ∣ n i ∧ Nat.Coprime (n i / d) q then f d i else 0 := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ d ∈ parts q B,
        if d ∣ n i ∧ Nat.Coprime (n i / d) q then f d i else 0 :=
      Finset.sum_congr rfl (fun i hi => (split_filter hsplit q B (n i) hq (hn i hi) (hB i hi) (fun d => f d i)).symm)
    _ = _ := Finset.sum_comm

theorem integer_range (M : ℝ) (hM : 0 ≤ M) (m : ℤ)
    (hm : m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋) :
    1 ≤ m.toNat ∧ m.toNat ≤ ⌊2 * M⌋₊ := by
  have hm' := Finset.mem_Icc.mp hm
  constructor
  · omega
  · apply (Nat.le_floor_iff (by positivity : 0 ≤ 2 * M)).mpr
    have heq : (m.toNat : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    rw [heq]
    exact (by exact_mod_cast hm'.2 : (m : ℝ) ≤ (⌊2 * M⌋ : ℤ)).trans (Int.floor_le _)

end ArcPointGate839.Split

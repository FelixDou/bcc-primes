import APPhase839
import APSplit839

namespace ArcPointGate839.Finite
open ArcsFold.ArcsMJ Complex
noncomputable section

theorem sum_exchange {ι κ : Type*} (I : Finset ι) (D E : Finset ℕ)
    (S : ℕ → ℕ → Finset κ) (f : ℕ → ℕ → κ → ι → ℂ) :
    (∑ d ∈ D, ∑ e ∈ E, ∑ χ ∈ S d e, ∑ i ∈ I, f d e χ i) =
      ∑ i ∈ I, ∑ d ∈ D, ∑ e ∈ E, ∑ χ ∈ S d e, f d e χ i := by
  classical
  calc
    _ = ∑ d ∈ D, ∑ e ∈ E, ∑ i ∈ I, ∑ χ ∈ S d e, f d e χ i :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_comm))
    _ = ∑ d ∈ D, ∑ i ∈ I, ∑ e ∈ E, ∑ χ ∈ S d e, f d e χ i :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem reconstruct_finite (hce : CharExpand) (hsplit : S0Split)
    {ι : Type*} (I : Finset ι) (q B : ℕ) (hq : 1 ≤ q) (h' ν : ℤ)
    (n r : ι → ℕ) (z : ℕ → ℕ → ι → Fin 6 → ℤ) (W : ι → ℂ)
    (hn : ∀ i ∈ I, 1 ≤ n i ∧ n i ≤ B) (hr : ∀ i ∈ I, 1 ≤ r i ∧ r i ≤ B)
    (hu : ∀ i ∈ I, W i ≠ 0 → ∀ j : Fin 6,
      IsUnit (z (s0Part q (n i)) (s0Part q (r i)) i j : ZMod q)) :
    ∃ (S : ℕ → ℕ → Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      (∀ d e, (S d e).card ≤ q^6) ∧ (∀ d e, ∀ χ ∈ S d e, ‖c d e χ‖ ≤ 1) ∧
      (∑ i ∈ I, W i *
        Complex.exp (2 * Real.pi * Complex.I *
          (((ArcPointGate839.Char.integerPhase h' ν (s0Part q (n i)) (s0Part q (r i))
            (z (s0Part q (n i)) (s0Part q (r i)) i) : ℤ) : ℝ) / q : ℝ))) =
        ∑ d ∈ ArcPointGate839.Split.parts q B, ∑ e ∈ ArcPointGate839.Split.parts q B,
        ∑ χ ∈ S d e, c d e χ *
          ∑ i ∈ I, if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧
              (e ∣ r i ∧ Nat.Coprime (r i / e) q) then
            W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0 := by
  classical
  choose S c hcard hc he using fun d e => ArcPointGate839.Phase.phase_expansion hce q hq h' ν d e
  refine ⟨S, c, hcard, hc, ?_⟩
  let D := ArcPointGate839.Split.parts q B
  have hinner (i : ι) (d e : ℕ) :
      (∑ χ ∈ S d e, c d e χ *
        (if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
          then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0)) =
      if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        (if e ∣ r i ∧ Nat.Coprime (r i / e) q then
          W i * ∑ χ ∈ S d e, c d e χ * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) else 0 := by
    by_cases hd : d ∣ n i ∧ Nat.Coprime (n i / d) q
    · by_cases he : e ∣ r i ∧ Nat.Coprime (r i / e) q
      · have hde : (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q) := ⟨hd, he⟩
        simp only [ite_eq_left hd, ite_eq_left he, ite_eq_left hde, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        ring
      · have hde : ¬ ((d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)) := fun h => he h.2
        simp only [ite_eq_right hde, mul_zero, Finset.sum_const_zero, ite_eq_left hd, ite_eq_right he]
    · have hde : ¬ ((d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)) := fun h => hd h.1
      simp only [ite_eq_right hde, mul_zero, Finset.sum_const_zero, ite_eq_right hd]
  rw [show (∑ d ∈ D, ∑ e ∈ D, ∑ χ ∈ S d e, c d e χ *
      ∑ i ∈ I, if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
        then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) =
      ∑ i ∈ I, ∑ d ∈ D, ∑ e ∈ D, ∑ χ ∈ S d e, c d e χ *
        (if (d ∣ n i ∧ Nat.Coprime (n i / d) q) ∧ (e ∣ r i ∧ Nat.Coprime (r i / e) q)
          then W i * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) from by
    simp only [Finset.mul_sum]
    exact sum_exchange I D D S _]
  apply Finset.sum_congr rfl
  intro i hi
  symm
  simp_rw [hinner]
  have heCollapse (d : ℕ) :
      (∑ e ∈ D, if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        (if e ∣ r i ∧ Nat.Coprime (r i / e) q then
          W i * ∑ χ ∈ S d e, c d e χ * ∏ j : Fin 6, χ j (z d e i j : ZMod q) else 0) else 0) =
      if d ∣ n i ∧ Nat.Coprime (n i / d) q then
        W i * ∑ χ ∈ S d (s0Part q (r i)), c d (s0Part q (r i)) χ *
          ∏ j : Fin 6, χ j (z d (s0Part q (r i)) i j : ZMod q) else 0 := by
    by_cases hd : d ∣ n i ∧ Nat.Coprime (n i / d) q
    · simp only [ite_eq_left hd]
      exact ArcPointGate839.Split.split_filter hsplit q B (r i) hq (hr i hi).1 (hr i hi).2 _
    · simp only [ite_eq_right hd, Finset.sum_const_zero]
  simp_rw [heCollapse]
  rw [ArcPointGate839.Split.split_filter hsplit q B (n i) hq (hn i hi).1 (hn i hi).2]
  by_cases hW : W i = 0
  · simp [hW]
  · exact congrArg (fun v : ℂ => W i * v)
      (he (s0Part q (n i)) (s0Part q (r i)) (z (s0Part q (n i)) (s0Part q (r i)) i) (hu i hi hW)).symm

end
end ArcPointGate839.Finite

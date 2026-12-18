import MajFoldPlan
import APChar839

namespace ArcPointGate839.Phase
open Complex ArcsFold.ArcsMJ

theorem phase_expansion (hce : CharExpand) (q : ℕ) (hq : 1 ≤ q)
    (h' ν : ℤ) (d d' : ℕ) :
    ∃ (S : Finset (Fin 6 → DirichletCharacter ℂ q))
      (c : (Fin 6 → DirichletCharacter ℂ q) → ℂ),
      S.card ≤ q^6 ∧ (∀ χ ∈ S, ‖c χ‖ ≤ 1) ∧
      ∀ z : Fin 6 → ℤ, (∀ i, IsUnit (z i : ZMod q)) →
        Complex.exp (2 * Real.pi * I *
          (((h' * (z 1 * d * z 2 * z 3 - z 0 * d' * z 4 * z 5 -
            ν * (z 0 - z 1)) : ℤ) : ℝ) / q : ℝ)) =
          ∑ χ ∈ S, c χ * ∏ i : Fin 6, χ i (z i : ZMod q) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨S, c, hcard, hc, hexp⟩ := hce q hq (ArcPointGate839.Char.phase q h' ν d d')
    (fun u => (ArcPointGate839.Char.phase_norm q h' ν d d' u).le)
  refine ⟨S, c, hcard, hc, fun z hz => ?_⟩
  let u : Fin 6 → (ZMod q)ˣ := fun i => (hz i).unit
  have hu (i : Fin 6) : (z i : ZMod q) = (u i : ZMod q) := (hz i).unit_spec.symm
  have hp := ArcPointGate839.Char.phase_lift q h' ν d d' u z hu
  have hcast : Complex.exp (2 * Real.pi * I *
          (((h' * (z 1 * d * z 2 * z 3 - z 0 * d' * z 4 * z 5 -
            ν * (z 0 - z 1)) : ℤ) : ℝ) / q : ℝ)) =
      Complex.exp (2 * Real.pi * I * (ArcPointGate839.Char.integerPhase h' ν d d' z : ℂ) / (q : ℂ)) := by
    congr 1
    unfold ArcPointGate839.Char.integerPhase
    push_cast
    ring
  rw [hcast, ← hp, hexp u]
  simp only [hu]

theorem prod_six (q : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q) (z : Fin 6 → ℤ) :
    (∏ i : Fin 6, χ i (z i : ZMod q)) =
      χ 0 (z 0 : ZMod q) * χ 1 (z 1 : ZMod q) * χ 2 (z 2 : ZMod q) *
      χ 3 (z 3 : ZMod q) * χ 4 (z 4 : ZMod q) * χ 5 (z 5 : ZMod q) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  norm_num
  <;> ring

end ArcPointGate839.Phase

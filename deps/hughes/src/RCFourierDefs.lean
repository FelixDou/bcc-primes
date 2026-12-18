import RootcountDefs

namespace RootcountCPlan
open scoped BigOperators

noncomputable def cycInterval {m : ℕ} [NeZero m] (a : ZMod m) (L : ℕ) : Finset (ZMod m) := by
  classical
  exact (Finset.range L).image (fun j => a + (j : ZMod m))

noncomputable def cycIndicator {m : ℕ} [NeZero m] (s : Finset (ZMod m)) : ZMod m → ℂ :=
  fun x => if x ∈ s then 1 else 0

noncomputable def normalizedDFT {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (h : ZMod m) : ℂ :=
  (m : ℂ)⁻¹ * ZMod.dft f h

noncomputable def cycExp {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (h k : ZMod m) : ℂ :=
  ∑ i, ZMod.stdAddChar (h*(p i).1 + k*(p i).2)

noncomputable def cycCount {m M : ℕ} [NeZero m]
    (p : Fin M → ZMod m × ZMod m) (s t : Finset (ZMod m)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => (p i).1 ∈ s ∧ (p i).2 ∈ t)).card

def FourierPins : Prop :=
  cycInterval (0 : ZMod 1) 0 = ∅ ∧
  cycInterval (0 : ZMod 1) 1 = {0} ∧
  cycInterval (0 : ZMod 1) 2 = {0} ∧
  normalizedDFT (cycIndicator (cycInterval (0 : ZMod 1) 0)) 0 = 0 ∧
  normalizedDFT (cycIndicator (cycInterval (0 : ZMod 1) 1)) 0 = 1 ∧
  cycInterval (0 : ZMod 2) 2 = Finset.univ ∧
  normalizedDFT (fun _ : ZMod 2 => (1 : ℂ)) 0 = 1 ∧
  normalizedDFT (fun _ : ZMod 2 => (1 : ℂ)) 1 = 0 ∧
  cycExp (fun _ : Fin 1 => ((0 : ZMod 1),0)) 0 0 = 1 ∧
  cycCount (fun _ : Fin 1 => ((0 : ZMod 2),0)) {0} {0} = 1 ∧
  cycCount (fun _ : Fin 1 => ((0 : ZMod 1),0)) ∅ {0} = 0 ∧
  (∀ h k : ℤ, 0 < max |h| |k| → max |h| |k| ≤ 0 → False) ∧
  |(1 : ℝ) - 1*(1/2)*(1/2)| = 3/4 ∧
  (1 : ℂ) ≠ (2 : ℂ)/(1 : ℂ)


end RootcountCPlan

import BCCQuantitative

/-! Direct comparison of elaborated terms, followed by checks of the actual
transitive axioms. This file is run after the proof has been compiled. -/

open Filter

def BCC.LowerBound : Prop :=
    ∃ k : ℕ, 2 ≤ k ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ x : ℝ in atTop,
      d * x / (Real.log x)^2 ≤ ((BCC.Counting.family k x).card : ℝ)

open Lean Elab Command

run_cmd do
  let .defnInfo goal ← getConstInfo ``BCC.Target | throwError "Expected a proposition definition"
  let .thmInfo result ← getConstInfo ``OMA.solution | throwError "Expected a proof"
  unless goal.value == result.type do
    throwError "The solution type differs from the independently elaborated expression"
  logInfo "EXACT TARGET MATCH"
  let .defnInfo bound ← getConstInfo ``BCC.LowerBound | throwError "Missing lower bound"
  let .thmInfo lower ← getConstInfo ``BCC.squarefree_lower_bound | throwError "Missing lower bound proof"
  unless bound.value == lower.type do
    throwError "The squarefree bound has a different type"
  logInfo "EXACT QUANTITATIVE MATCH"
  for n in [``OMA.solution, ``BCC.exact_target, ``BCC.squarefree_lower_bound,
            ``BCC.band_estimate, ``LFunction_ne_zero_of_half_lt_re] do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"{n} uses {axioms.toList}"

#print BCC.Target
#print OMA.solution
#print BCC.Counting.family
#check BCC.squarefree_lower_bound
#print BCC.Transfer.Estimate
#check BCC.band_estimate


import PortedReduction
import BCCInfinitude

namespace BCC.Platform

set_option maxHeartbeats 2000000 in
theorem matches1 : H1 = OMA.R_arxiv_2401_00270_R2.H1 := rfl

set_option maxHeartbeats 2000000 in
theorem matches2 : H2 = OMA.R_arxiv_2401_00270_R2.H2 := rfl

theorem matches3 : H3 = OMA.R_arxiv_2401_00270_R2.H3 := rfl

set_option maxHeartbeats 2000000 in
theorem proof1 : H1 :=
  BCC.Cofactor.h1 (BCC.comparison LFunction_ne_zero_of_half_lt_re)

theorem proof2 : H2 := BCC.Progressions.h2

theorem proof3 : H3 := BCC.Band.h3

theorem result : BCC.Target := main proof1 proof2 proof3

end BCC.Platform

open Lean Elab Command

run_cmd do
  let orig := [``OMA.R_arxiv_2401_00270_R2.H1, ``OMA.R_arxiv_2401_00270_R2.H2,
               ``OMA.R_arxiv_2401_00270_R2.H3]
  let curr := [``BCC.Platform.H1, ``BCC.Platform.H2, ``BCC.Platform.H3]
  for a in orig, b in curr do
    let .defnInfo src ← getConstInfo a | throwError "No definition {a}"
    let .defnInfo dst ← getConstInfo b | throwError "No definition {b}"
    -- Independent elaboration gives the local auxiliary proofs different names.
    let aligned := dst.value.replace fun e =>
      match e with
      | .const n ls =>
        if `BCC.Platform.H1 |>.isPrefixOf n then
          some (.const (n.replacePrefix `BCC.Platform.H1 `OMA.R_arxiv_2401_00270_R2.H1) ls)
        else none
      | _ => none
    unless aligned == src.value do
      throwError "Expression differs after aligning local auxiliary names for {a}"
    logInfo m!"HYPOTHESIS MATCH BY RFL AND ALIGNED EXPRESSION {a} and {b}"
  for n in [``BCC.Platform.matches1, ``BCC.Platform.matches2, ``BCC.Platform.matches3,
            ``BCC.Platform.proof1, ``BCC.Platform.proof2,
            ``BCC.Platform.proof3, ``BCC.Platform.result] do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"{n} uses {axioms.toList}"

#print BCC.Target
#print BCC.Platform.result

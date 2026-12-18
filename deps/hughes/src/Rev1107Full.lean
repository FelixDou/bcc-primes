import Nonvacuity1107Draft
import Rev1107Rec

/-! proof module review check: n154's conditional transfer + the record constructor gives the frozen
statement. -/

theorem Rev1107.nonvacuity : Cof2Live1063.Nonvacuity :=
  BandWitness1107.nonvacuity_of_realizes Rev1107.realizes


import BZeroProof
import Frequency412
import Omission412
import Test1Proof414
import ProductCount416
import EngineBTuple413
import EngineBMarkov413
import EngineBArith411
import EngineBRoot403

/-! Unconditional composition of the closed EngineDet proofs.
All imported source files, including the frozen EngineBParts, are byte-identical copies.
No additional hypothesis and no frozen definition is introduced here. -/
namespace EngineBRoot499

theorem target : Engine.B :=
  EngineBParts.root_of
    BZeroProof.pins
    (EngineBProof414.test1Bound
      EngineBProof412.oneFrequency EngineBProof412.omissionCount)
    (EngineBProof416.productCount EngineBProof412.omissionCount)
    (EngineBMarkov413.main
      EngineBProof412.oneFrequency EngineBProof412.omissionCount EngineBTuple413.main)
    EngineBArith411.arithmetic

end EngineBRoot499

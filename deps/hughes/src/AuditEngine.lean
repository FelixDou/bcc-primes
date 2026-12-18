import Root399
import P2Algebra
import NonVac399
import EngineGRoot401
import EngineGNonVac401
import EngineGPins401
import EngineHRootProof
import EngineHNonVacProof
import EngineBRoot403
import BNonVacMain
import BZeroProof
import EnginePinsProof
import PartI399
import PartII399
import EnginePosIIIProof
import EnginePosIVProof
import EngineGVac401
import EngineGSector401
import EngineGSplit401
import EngineGSubmult401
import RegLiftNormProof
import RegNormProof249
import EngineHMomentProof
import Trace394
import Test1Proof414
import ProductRoot415
import EngineBMarkov413
import EngineBArith411
import RegSplitProof
import RegRaiseProof
import RegLiftProof
import RegGradingProof
import Frequency412
import Omission412
import EngineBTuple413

/-! Outside audit of EngineDet: the closed proofs applied in their recorded `--uses` order.
Nothing is assumed. -/
namespace AuditEngine

theorem defsPins : Engine.DefsPins := EnginePinsProof.pins
theorem p1 : EnginePos.P1 :=
  EnginePosProof399.p1 EnginePosProof399.partI EnginePosProof399.partII
    EnginePosIIIProof.partIII EnginePosIVProof.partIV
theorem p2 : EnginePos.P2 := P2Algebra.main defsPins
theorem pNonVac : EnginePos.PNonVac := EnginePosProof399.nonvac

theorem liftNorm : Reg.LiftNorm := Reg.liftnorm_main Reg.lift_main Reg.grading_main
theorem submultSector : EngineGParts.SubmultSector :=
  EngineGSubmult401.submultSector Reg.split_proof Reg.raise_proof
theorem g : EngineG.G :=
  EngineGRoot401.g_of EngineGVac401.vacG EngineGSector401.sectorG EngineGSplit401.splitG
    submultSector liftNorm Reg.Norm249.vacuumNorm
theorem gNonVac : EngineG.GNonVac := EngineGNonVac401.gNonVac
theorem gPins : EngineG.GPins := EngineGPins401.gPins

theorem h : Engine.H := Engine.h_of Engine.h_moment Engine.Trace394.main
theorem hNonVac : Engine.HNonVac := Engine.h_nonvac

theorem test1Bound : EngineBParts.Test1Bound :=
  EngineBProof414.test1Bound EngineBProof412.oneFrequency EngineBProof412.omissionCount
theorem b : Engine.B :=
  EngineBParts.root_of BZeroProof.pins test1Bound
    (ProductProof415.productCount EngineBProof412.omissionCount)
    (EngineBMarkov413.main EngineBProof412.oneFrequency EngineBProof412.omissionCount
      EngineBTuple413.main)
    EngineBArith411.arithmetic
theorem bNonVac : Engine.BNonVac := BNonVacProof.main BZeroProof.control

end AuditEngine

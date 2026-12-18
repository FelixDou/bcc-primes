import T12CL1100
import T12WR1100
import T12WT1100
import Cof2T12KRoot

/-!
# unit: n49 `Cof2Plan.T12TypeI` in one packet (lead 16:25Z)

Fresh module `T12N49P1100`, fresh namespace `Cof2T12N49P1100`. The four pieces are proved inside the packet
(`T12CL1100`: T12Classes n93, T12Log n106; `T12WR1100`: T12Wrap n88; `T12WT1100`: T12Weights n110 from
PrimeBounds) and composed by the parent `Cof2T12KRoot.t12typeI` (n110's attached file, unchanged). The only
premise is n54's frozen statement `Cof2Plan.PrimeBounds` (gate: `--uses n54`; n54 is closed).
-/

namespace Cof2T12N49P1100

/-- n49: `Cof2Plan.T12TypeI` from n54 `Cof2Plan.PrimeBounds`. -/
theorem t12typeI (hPB : Cof2Plan.PrimeBounds) : Cof2Plan.T12TypeI :=
  Cof2T12KRoot.t12typeI Cof2T12W1100.t12Wrap Cof2T12P1100.t12Classes Cof2T12P1100.t12Log
    (Cof2T12WT1100.t12Weights hPB)

end Cof2T12N49P1100

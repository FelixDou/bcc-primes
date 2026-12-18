import Cof2T3Root
import T3SplitProof
import T3RectProof
import T3CountProof
import T3Tau1099
import T3Strip1099

namespace CofT3Packet1104

theorem t3engine : Cof2Plan.T3Engine :=
  Cof2T3Root.t3engine
    Cof2T3SplitProof.t3split
    Cof2T3RectProof.t3rect
    Cof2T3CountProof.t3count
    (CofT3Strip1099.strip CofT3Tau1099.tau)

end CofT3Packet1104

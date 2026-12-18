import MvRows659
import MvProof659
import MvDefsReg
import SobProof663
import CoefProof664
import MVptsRoot666
import SparseProof667
import PinsProof668
import SparseRoot672
import SparseMVRoot671
import NonVacB673

/-!
Outside audit of MeanValue. Each theorem is the gate's declaration for one node, applied to the audit
theorems of the nodes in its `uses` (latest pass), in the order of the gate's `hypotheses`.
n20, n13, n12 are first registrations of the statements of n36, n29, n28 with the same proof declaration.
-/
namespace AuditMV

theorem n3 : True := MvDefsReg.registered
theorem n36 : ArcsMVPlan.OffDiag := MV659Rows.off_diagonal
theorem n4 : ArcsMV.MV := MV659.main n36
theorem n29 : ArcsMVPlan.Sob := SobGate663.sob
theorem n28 : ArcsMVPlan.Coef := CoefProof664.coef_frozen
theorem n5 : ArcsMV.MVpts := MVptsProof666.main n4 n29
theorem n38 : ArcsMVPlan.SparseArith := SparseArith667.sparse_arith
theorem n30 : ArcsMVPlan.PinDpoly := PinsProof668.pinDpoly
theorem n31 : ArcsMVPlan.PinCpow := PinsProof668.pinCpow
theorem n32 : ArcsMVPlan.PinPs := PinsProof668.pinPs
theorem n33 : ArcsMVPlan.PinInt := PinsProof668.pinInt
theorem n34 : ArcsMVPlan.NonVacA := PinsProof668.nonVacA
theorem n35 : ArcsMVPlan.NonVacB := NVB673.nonVacB
theorem n37 : ArcsMVPlan.SparseMV := SparseMV671.main n5 n28
theorem n6 : ArcsMV.SparseCount := SparseCount672.sparse_count n37 n38

end AuditMV

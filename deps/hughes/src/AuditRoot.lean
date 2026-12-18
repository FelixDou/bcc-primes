import RootFoundationProof
import RootEdgesProof461
import RootPinsProof
import RootNonvacProof
import RootEmptyProof461
import RootANonvacProof
import RootHypProof461
import RootZProof
import RootAProof
import AltPathProof484
import PathBoundProof483
import ModelPathProof484
import RootDecompPinsProof492
import Rev489ImZero
import ArithPathProof496
import RootPathClassMapProof503
import VMeasProof505
import MIRev498
import ClassAlgebraProof504
import ClassPartitionProof504
import RootcountLean507_4
import ClassEstimateFrom504
import GoodConstProof505
import SandwichProof505
import SlabProof506
import PathMassProof513
import HF516Main
import P523Main
import RootRProof494
import RootDecompDefsProof500
import EngineBRoot499
import RootcountPinsProof
import CountClassesProof504
import BadSplitProof509
import EmptyEdgesProof509
import BadRegProof514
import Pullback528
import Integral528
import KernelSumsProof532
import ListMassProof524
import ModelMajorantProof533
import ModelBound528
import ScaleFactsProof510
import StartFactsProof529
import GeometryEnvelopeProof535
import MassEnvelopeProof535
import EnvelopesProof522
import AE519Main
import BadBoundaryProof524
import RG534Main
import Rv526Region
import ErrorAbsorptionProof510
import EdgeComparisonProof522
import RootEdgeAssembly507
import RootEdgeImplication507
import ZFibresProof509
import RootEdgeDefsProof514
import JN530Main

/-! Outside audit of Root: the closed proofs applied in `uses` order. -/
namespace AuditRoot

theorem n6 : Engine.DefsPins := EnginePinsProof.pins
theorem n18 : EngineRoot.AnalyticEdgePins461 := EngineRoot.analyticEdges461
theorem n9 : EngineRoot.Pins := RootPinsProof.pins
theorem n19 : EngineRoot.EmptyScalePin461 := EngineRoot.emptyScale461
theorem n13 : EngineRoot.ZNonvac := RootNonvacProof.z n9
theorem n20 : EngineRoot.EmptyWindow461 := EngineRoot.emptyWindow461
theorem n14 : EngineRoot.ANonvac := RootANonvacProof.a
theorem n8 : EngineRoot.RootHypExact := EngineRoot.rootHypCertificate461
theorem n10 : EngineRoot.Z := RootZProof.target
theorem n12 : EngineRoot.A := RootAProof.A_holds
theorem n57 : RootDecomp479.AltPath := ModelPath484.altPath
theorem n58 : RootDecomp479.PathBound := PathProof483.pathBound
theorem n59 : RootDecomp479.ModelPath := ModelPath484.modelPath n57
theorem n111 : RootDecompPins492.Pins := RootDecompPinsProof492.pins
theorem n74 : RootDecomp479.ImZero := Rev489.imZero
theorem n61 : RootDecomp479.ArithPath := ArithPathProof496.arithPath n57
theorem n63 : RootDecomp479.PathClassMap := RootPathClassMap503.target
theorem n70 : RootDecomp479.VMeas := VMeasProof505.vmeas
theorem n72 : RootDecomp479.ModelIntegral := RV498.main n59 n70
theorem n64 : RootDecomp479.ClassAlgebra := ClassAlgebraProof504.algebra
theorem n65 : RootDecomp479.ClassPartition := ClassPartitionProof504.partition
theorem n103 : Rootcount.C := RootcountCopies507.target
theorem n66 : RootDecomp479.ClassEstimate := ClassEstimateFrom504.estimate n64 n65 n103
theorem n68 : RootDecomp479.GoodConst := GoodConstProof505.goodConst
theorem n69 : RootDecomp479.Sandwich := SandwichProof505.sandwich
theorem n71 : RootDecomp479.SlabEstimate := SlabProof506.slabEstimate n63 n66 n68 n69 n70
theorem n73 : RootDecomp479.PathMass := PathMassProof513.pathMass
theorem n75 : RootDecomp479.HypFacts := HF516.hypFacts
theorem n76 : RootDecomp479.Param := P523.param
theorem n15 : EngineRoot.R := RootR494.target n58 n61 n63 n72 n71 n73 n74 n75 n76 n20
theorem n127 : RootDecompPins492.Pins := RootDecompPinsProof492.pins
theorem n49 : RootDecomp479.DefsPins := RootDecompDefsProof500.pins
theorem n7 : Engine.B := EngineBRoot499.target
theorem n51 : Rootcount.BindingPins := Rootcount.binding_pins
theorem n67 : RootDecomp479.CountClasses := CountClassesProof504.countClasses n63 n64 n65 n66
theorem n94 : RootEdge487.BadSplit := RootEdgeProof509.badSplit
theorem n95 : RootEdge487.EmptyEdges := RootEdgeProof509.emptyEdges
theorem n96 : RootEdge487.BadRegularity := BadRegProof514.badRegularity
theorem n97 : RootEdge487.BadPullback := Pullback528.badPullback n96
theorem n106 : RootEdge487.ModelIntegralFormula := Integral528.n106_of_n96 n96
theorem n101 : RootEdge487.KernelSums := KernelSumsProof532.kernelSums
theorem n104 : RootEdge487.ListMass := ListProof524.listMass
theorem n107 : RootEdge487.ModelMajorant := ModelMajorantProof533.majorant n10 n101 n104
theorem n108 : RootEdge487.ModelBound := ModelBound528.n108_of_parts n7 n97 n106 n107 n104
theorem n114 : RootEdge487.ScaleFacts := ScaleFactsProof510.scaleFacts
theorem n115 : RootEdge487.StartFacts := StartFactsProof529.startFacts n114
theorem n116 : RootEdge487.GeometryEnvelopes := GeometryEnvelopeProof535.geometryEnvelopes n114
theorem n117 : RootEdge487.MassEnvelope := MassEnvelopeProof535.massEnvelope n114
theorem n119 : RootEdge487.Envelopes := EnvelopesProof522.envelopes n115 n116 n117
theorem n109 : RootEdge487.ArithmeticExpansion := AE519Main.arithmeticExpansion
theorem n110 : RootEdge487.BadBoundary := BoundaryProof524.badBoundary
theorem n112 : RootEdge487.RegionGrid := RG534.regionGrid
theorem n113 : RootEdge487.RegionCount := Rv526.regionCount_of n110 n112 n66
theorem n120 : RootEdge487.ErrorAbsorption := ErrorAbsorptionProof510.errorAbsorption
theorem n122 : RootEdge487.EdgeComparison := EdgeComparisonProof522.edgeComparison n109 n106 n113 n119 n120
theorem n16 : EngineRoot.E := RootEdgeAssembly507.target n94 n95 n108 n119 n122
theorem n123 : RootEdge487.EFromParts := RootEdgeAssembly507.assembly
theorem n99 : RootEdge487.ZFibres := RootEdgeProof509.zFibres n10
theorem n93 : RootEdge487.DefsPins := RootEdgeDefsProof514.pins
theorem n21 : EngineRoot.JointNonvac461 := JointNonvac530.main

end AuditRoot

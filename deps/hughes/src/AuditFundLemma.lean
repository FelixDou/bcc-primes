import FundLemmaRoot
import FundLemmaSequence
import FundLemmaSupport
import FundLemmaWeight
import MTIAnth
import ODBProof1484
import FundLemmaLocAstra
import OwnerFundLemmaPins

/-! Audit of FundLemma: one term for each target, built from the recorded files only. -/

namespace AuditFundLemma

theorem sieveSupport : FundLemmaPlan.SieveSupport := FundLemmaSupport.sieveSupport
theorem sequenceBounds : FundLemmaPlan.SequenceBounds := FundLemmaSequence.sequenceBounds sieveSupport
theorem mainTermIdentity : FundLemmaPlan.MainTermIdentity := MTIAnth.mainTermIdentity
theorem localisation : FundLemmaPlan.Localisation := FundLemmaLocAstra.localisation
theorem oneDepthBound : FundLemmaPlan.OneDepthBound := ODBProof1484.oneDepthBound localisation
theorem lowerWeight : FundLemmaPlan.LowerWeight := FundLemmaWeight.lower_of mainTermIdentity localisation oneDepthBound
theorem upperWeight : FundLemmaPlan.UpperWeight := FundLemmaWeight.upper_of mainTermIdentity localisation oneDepthBound

/-- The lower bound of the Fundamental Lemma (Opera de Cribro, Theorem 6.9, (6.79)), no hypothesis. -/
theorem lower : FundLemma.Lower := FundLemmaPlanRoot.lower_of sequenceBounds lowerWeight

/-- The upper bound (6.78), for `D ≥ z^(9κ+2)`, no hypothesis. -/
theorem upper : FundLemma.Upper := FundLemmaPlanRoot.upper_of sequenceBounds upperWeight

theorem primesPin : FundLemma.PrimesPin := OwnerFundLemmaPins.primesPin
theorem vPin : FundLemma.VPin := OwnerFundLemmaPins.vPin
theorem lvlPin : FundLemma.LvlPin := OwnerFundLemmaPins.lvlPin
theorem siftPin : FundLemma.SiftPin := OwnerFundLemmaPins.siftPin
theorem dimPin : FundLemma.DimPin := OwnerFundLemmaPins.dimPin

/-- Supplementary pin (audit pin): the level cut is STRICT. Statement audit observed that the frozen
`LvlPin` would also pass with `d ≤ D`; this identity separates the two readings (`6 < 6` is false). -/
theorem lvlStrict : FundLemma.lvl 4 6 = {1, 2, 3} := by
  calc
    FundLemma.lvl 4 6 = (Finset.range 6).filter
        (fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, p < 4) := by
      simpa only [Nat.cast_ofNat] using (OwnerFundLemmaPins.lvl_nat 4 6)
    _ = {1, 2, 3} := by decide +kernel

end AuditFundLemma

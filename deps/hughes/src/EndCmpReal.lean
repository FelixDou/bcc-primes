import EndDefs

/-!
# Reality of the comparison integral (the paper lines 889, 930, 1031)

Imports the module's frozen `EndDefs` by name. Statement only; no proof.

`Engine.cmpNu L A0 Y ν n = ∫_{M_ν} e(θ n) dθ` (line 889, frozen in `EngineDefs`). `pairStar` conjugates the
kernel entry `𝒦((P,G),(Q,G'))` (line 930), while `Hnu` in `Dterm` carries `cmpNu` unconjugated (line 891), so
the identity of line 1031 needs `conj (cmpNu …) = cmpNu …`. It holds for every real `L, A0, Y` and every
integer `ν, n`, with no hypothesis: `M_ν ∩ (0,1)` is invariant under `θ ↦ 1 - θ` (since `M_1 ∩ (0,1)` is,
with the witness `(kk, -h)`), and `θ ↦ 1 - θ` preserves Lebesgue measure.
-/

namespace EngineEnd

/-- `conj (cmpNu L A0 Y ν n) = cmpNu L A0 Y ν n` for all real `L, A0, Y` and all integers `ν, n`. -/
def CmpNuReal : Prop :=
  ∀ (L A0 Y : ℝ) (ν n : ℤ), (starRingEnd ℂ) (Engine.cmpNu L A0 Y ν n) = Engine.cmpNu L A0 Y ν n

end EngineEnd

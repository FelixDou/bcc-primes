import N20Bound

/-!
# n20: `MertensV3.PartialSummation` from `CorePins` (n3) and `Band.VsumPins` (n5)

The First premise gives `C0 ≥ 0` with `|primeLogSum x - log x| ≤ C0` for real `x ≥ 2`;
the constant is `C = 2 * C0`.
-/

namespace MertensV3.Transfer

theorem partialSummation (h3 : MertensV3.CorePins) (h5 : Band.VsumPins) :
    MertensV3.PartialSummation := by
  refine ⟨h5, h3, ?_⟩
  rintro ⟨_, C0, hC0, hF⟩
  exact ⟨2 * C0, by positivity, fun c hc w hw => band_bound C0 hF c w hc hw⟩

end MertensV3.Transfer

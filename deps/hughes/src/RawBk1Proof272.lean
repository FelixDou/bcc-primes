import DirtyT3
import RawMirrorLift272

namespace Dirty.RawMirror272

open Reg Count

/-- The only premise is the frozen forward bound, supplied through --uses n20. -/
theorem rawBk1_of_rawF1 (hF : Dirty.RawF1) : Dirty.RawBk1 := by
  intro X k f v0 ηm ψm good hB hv0 hV hf hw hη hψ hg St I hSt B q
  rw [row_eq_col]
  exact hF X (reflect k) f v0 ηm ψm good hB hv0 hV hf hw
    (reflect_eta_bound k ηm hη) (reflect_psi_bound k ψm hψ) hg I St hSt B q

end Dirty.RawMirror272

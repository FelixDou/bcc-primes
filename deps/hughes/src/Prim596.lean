import EndBijRemaining577

/-! Proof of `EngineEndPlan.Prim` (paper line 947), node n85. proof module, unit.
`gcd(d·m, s) = 1 ↔ gcd(d, s) = 1 ∧ gcd(m, s) = 1`, through `IsCoprime` over `ℤ`. -/

namespace Fable596Prim
open EngineEndPlan

theorem prim : EngineEndPlan.Prim := by
  intro d m s hd
  have hd' : IsCoprime (d : ℤ) s := Int.isCoprime_iff_gcd_eq_one.mpr hd
  constructor
  · intro h
    have h' : IsCoprime ((d : ℤ) * m) s := Int.isCoprime_iff_gcd_eq_one.mpr h
    exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left_iff.mp h').2
  · intro h
    have h' : IsCoprime m s := Int.isCoprime_iff_gcd_eq_one.mpr h
    exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left hd' h')

end Fable596Prim

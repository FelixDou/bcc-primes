import AuditMV
import AuditZS

/-!
Composition of the audits of MeanValue and ZetaSum.

* `s2body`: the second claim of lem:sparse, from the audited first claim (`AuditMV.n6`), with no hypothesis
 other than the constants of lem:zetasum it is stated for.
* `zbody_of_ford`: lem:zetasum from Ford's Theorem 1 (`FordZeta`, the named input).
* `sparse_of_ford`: from `FordZeta`, constants `cz > 0`, `Cz`, `x1` with `ZAt (1/6) 2 cz Cz x1`, which are what
 `s2body` takes. So lem:sparse holds in full modulo Ford.
-/

namespace AuditArcs

theorem s2body : ArcsZS.S2Body := AuditZS.n10 AuditMV.n6

theorem zbody_of_ford : ArcsZS.FordZeta → ArcsZS.ZBody := AuditZS.n8

theorem sparse_of_ford (hF : ArcsZS.FordZeta) :
    ∃ cz Cz x1 : ℝ, 0 < cz ∧ ArcsZS.ZAt (1 / 6) 2 cz Cz x1 := by
  obtain ⟨c, C, x0, hc, h⟩ := zbody_of_ford hF (1 / 6) 2 (by norm_num) (by norm_num)
  exact ⟨c, C, x0, hc, h⟩

end AuditArcs

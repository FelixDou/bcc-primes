import CompMirror274
import BoxB2

/-!
`BoxB2.B2Row` (n24) from `BoxB2.B2Col` (n23) by the mirror (the paper line 784,
"the sum for Bk is the mirror image"). Reuses, unchanged, Dirty's `CompMirror274.lean`
(sha256 359b203c..., the proof file of its CompBk0 node): `reverse k` keeps `Y`, `d0`, `η` and sets
`ψ1(x) := ψ1(-x)`, `cmp(j) := cmp(-j)`, so `PsiComp (reverse k) z z' D a b = PsiComp k z' z D b a`, and
`M^{I,St}_{reverse k}(t, s) = M^{St,I}_k(s, t)`. The row sum at `s` of `M^{St,I}_k` is then the column sum at
`s` of `M^{I,St}_{reverse k}`, and every hypothesis of B2Col transfers to `reverse k` (the first test reads
only `Y` and `d0`, which `reverse` keeps).
-/

namespace B2Pieces
namespace RowMirror

open Reg Count Dirty BoxB2 Dirty.CompMirror274

theorem b2Row (hC : B2Col) : B2Row := by
  intro X k f v0 L A0 Cc Ct good hBand hv0 hV hf hw hgood hY hCt hnorm hsupp B St I hSt s
  have hn : ∀ (z z' : Vec) (D a b : ℕ),
      ‖PsiComp (reverse k) z z' D a b‖ ≤ Cc * L ^ (3 * A0) / (reverse k).Y := by
    intro z z' D a b
    rw [psi_reverse]
    exact hnorm z' z D b a
  have ht : ∀ (z z' : Vec) (D a b : ℕ),
      PsiComp (reverse k) z z' D a b ≠ 0 →
        |((det z z' / D : ℤ) : ℝ)| ≤ Ct * (reverse k).Y := by
    intro z z' D a b hh
    have hd : (D : ℤ) ∣ det z z' := by
      by_contra hd
      exact hh (by simp [PsiComp, env, hd])
    rw [psi_reverse] at hh
    have h := hsupp z' z D b a hh
    simpa only [det_reverse z z', Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg, reverse] using h
  have hg : ∀ s, good s → Test1 X (reverse k) s := fun s hs => hgood s hs
  have hb := hC X (reverse k) f v0 L A0 Cc Ct good hBand hv0 hV hf hw hg hY hCt hn ht B I St hSt s
  have he : colW (setup X)
      (MB (setup X) (AAAof (setup X) good (kComp X (reverse k))) I St B) s =
      rowW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) s := by
    unfold colW rowW
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun v : ℂ => ‖v‖ * (gw (setup X) t.1 / gw (setup X) s.1))
      (reverse_MB X k good St I B s t)
  rw [he] at hb
  exact hb

end RowMirror
end B2Pieces

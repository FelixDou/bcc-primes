import EngineG
import EngineGParts
import RegChain
import RegVacuum
import RegBound

/-!
# Root of target G (EngineDet, the paper line 1008) from its pieces

`EngineG.G` from the frozen pieces `EngineGParts.VacG` (n25), `EngineGParts.SectorG` (n27),
`EngineGParts.SplitG` (n28), `EngineGParts.SubmultSector` (n32) and Core's `Reg.LiftNorm`
(n43) and `Reg.VacuumNorm` (n45), in that order.

* the pin is `SplitG` (first part);
* (a) is `VacG`;
* (b): `(A A^*)^R = W W^*` (`W = (A A^*)^m` or `(A A^*)^m A`), so `⟨u,(A A^*)^R u⟩ = ‖W^* u‖²`;
* (c): `LiftNorm` turns the bounds of `M_B^{St,I}` into bounds of `Π_B A^{St,I} Π_B`,
 `SubmultSector` (ii) adds them to a bound `c'` of `Π_B A Π_B`, and (i) with `SectorG` gives
 `Re M_R^{(G)} ≤ |M_R^{(G)}| ≤ ‖u_G‖² c'^{2R}`; summing with `SplitG` (second part) and
 `VacuumNorm` (`‖u‖² ≤ 1`) gives `≤ c'^{2R}`.
-/

namespace EngineGRoot401

open Reg Matrix Engine

/-- `⟨u, (M M^*)^R u⟩` is a nonnegative real. -/
theorem psd_moment {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (u : ι → ℂ)
    (R : ℕ) :
    (star u ⬝ᵥ ((M * Mᴴ) ^ R *ᵥ u)).im = 0 ∧ 0 ≤ (star u ⬝ᵥ ((M * Mᴴ) ^ R *ᵥ u)).re := by
  have hX : (M * Mᴴ)ᴴ = M * Mᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' R
  · have e : (M * Mᴴ) ^ (2 * m) = (M * Mᴴ) ^ m * ((M * Mᴴ) ^ m)ᴴ := by
      rw [Matrix.conjTranspose_pow, hX, two_mul, pow_add]
    rw [e, dot_QQh]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact normSq_nonneg' _⟩
  · have e : (M * Mᴴ) ^ (2 * m + 1) = ((M * Mᴴ) ^ m * M) * ((M * Mᴴ) ^ m * M)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
        show 2 * m + 1 = m + (m + 1) by ring, pow_add, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [e, dot_QQh]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact normSq_nonneg' _⟩

/-- **Root of G** from `VacG`, `SectorG`, `SplitG`, `SubmultSector`, `LiftNorm`, `VacuumNorm`. -/
theorem g_of (hVac : EngineGParts.VacG) (hSec : EngineGParts.SectorG)
    (hSplit : EngineGParts.SplitG) (hSub : EngineGParts.SubmultSector)
    (hLN : Reg.LiftNorm) (hVN : Reg.VacuumNorm) : EngineG.G := by
  intro D
  refine ⟨(hSplit D).1, ?_⟩
  intro AAA hLA hJS hV hnu R c hc
  have ha : ∀ G : Finset D.S,
      momentG D AAA R G = star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G) :=
    fun G => hVac D AAA hLA R G
  refine ⟨ha, fun G => ?_, ?_⟩
  · rw [ha G]
    exact psd_moment _ _ _
  · have hB : IsBound (PiB D (D.K * R) * bA D AAA * PiB D (D.K * R)) (∑ St, ∑ I, c St I) :=
      (hSub D AAA hJS R (D.K * R) le_rfl).2 c
        (fun St I => hLN D AAA St I (D.K * R) (c St I) (hc St I))
    have hG : ∀ G : Finset D.S,
        (momentG D AAA R G).re ≤ normSq (uG D G) * (∑ St, ∑ I, c St I) ^ (2 * R) := by
      intro G
      calc (momentG D AAA R G).re ≤ ‖momentG D AAA R G‖ := Complex.re_le_norm _
        _ = ‖star (uG D G) ⬝ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ R *ᵥ uG D G)‖ := by rw [ha G]
        _ ≤ normSq (uG D G) * (∑ St, ∑ I, c St I) ^ (2 * R) :=
          (hSub D AAA hJS R (D.K * R) le_rfl).1 (uG D G) (hSec D G) _ hB
    have hnorm : normSq (bu D) ≤ 1 := (hVN D hV hnu).2.2.2
    have hpow : 0 ≤ (∑ St, ∑ I, c St I) ^ (2 * R) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    calc (∑ G ∈ Finset.univ.filter (IsG D), (momentG D AAA R G).re)
        ≤ ∑ G ∈ Finset.univ.filter (IsG D), normSq (uG D G) * (∑ St, ∑ I, c St I) ^ (2 * R) :=
          Finset.sum_le_sum (fun G _ => hG G)
      _ = normSq (bu D) * (∑ St, ∑ I, c St I) ^ (2 * R) := by
          rw [← Finset.sum_mul, (hSplit D).2]
      _ ≤ 1 * (∑ St, ∑ I, c St I) ^ (2 * R) := mul_le_mul_of_nonneg_right hnorm hpow
      _ = (∑ St, ∑ I, c St I) ^ (2 * R) := one_mul _

end EngineGRoot401

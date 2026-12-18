import EngineGThree401

/-!
# Proof of `EngineG.GNonVac` (n22)

Witness: `D = three`, `AAA = i • Aoff`, `R = 1`, `c St I` the Frobenius norm of `M_B^{St,I}`,
`G = G01`. `K = J = 1`, `V = 3 > 0`; the lines agree (one line per site); distinct lists of `three`
are joined (kernel evaluation) and `AAA` vanishes on the diagonal; `ν = (3 · 1)⁻¹` on each of the
three sites, so `∑ ν = 1`; every matrix is bounded by its Frobenius norm; `M_1^{(G01)} = 4/9 ≠ 0`.
-/

namespace EngineGNonVac401

open Reg Matrix Engine EngineG EngineGThree401

theorem js_three : JoinedSupport three (Complex.I • Aoff) := by
  intro s t h
  apply joined_three
  intro e
  apply h
  rw [e]
  simp [Aoff]

theorem nu_three : ∀ i : Fin three.K,
    ∑ p ∈ Finset.univ.filter (fun p => three.band p = i), nu three p ≤ 1 := by
  intro i
  have hf : Finset.univ.filter (fun p : three.S => three.band p = i) = Finset.univ :=
    Finset.filter_true_of_mem (fun p _ => fin1_eq _ _)
  have hn : ∀ p : three.S, nu three p = 1 / 3 := by
    intro p
    unfold nu
    rw [n_three p]
    show ((3 : ℝ) * ((1 : ℕ) : ℝ))⁻¹ = 1 / 3
    norm_num
  rw [hf, Finset.sum_congr rfl (fun p _ => hn p), Finset.sum_const, Finset.card_univ, card_S_three]
  norm_num [nsmul_eq_mul]

theorem gNonVac : EngineG.GNonVac := by
  refine ⟨three, Complex.I • Aoff, 1,
    fun St I => Real.sqrt (∑ i, ∑ j, ‖MB three (Complex.I • Aoff) St I (three.K * 1) i j‖ ^ 2),
    G01, ?_, ?_, ?_, ?_, js_three, ?_, nu_three, le_refl 1, fun St I => isBound_frob _, isG_G01,
    ?_⟩
  · show 1 ≤ 1
    exact le_refl 1
  · show 1 ≤ 1
    exact le_refl 1
  · intro i
    show (0 : ℝ) < 3
    norm_num
  · intro s t _ p _
    rfl
  · intro i
    show (0 : ℝ) ≤ 3
    norm_num
  · rw [momentG_value]
    norm_num

end EngineGNonVac401

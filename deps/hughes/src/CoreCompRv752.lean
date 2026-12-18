import MsChain

/-!
# Verification review: kernel check of the written composition n88

`CoreMC` (n68) from the nine frozen pieces n52, n55, n56, n57, n58, n59, n61, n63, n65, with the witnesses
`K = K_P`, `X1 = max X0 X_P` of the written composition (P1 of n88). Fresh namespace; nothing frozen is restated.
-/

namespace CoreCompRv752

open ArcsMS ArcsMSCore ArcsMSChain Complex

/-- The final triangle inequality of P5: `P = (P - S) + (S - c Va) + c (Vs + I H)`. -/
theorem assemble (P S c Va Vs H : ℂ) (r e1 e3 e5 e6 : ℝ) (hc : ‖c‖ = r)
    (h1 : ‖P - S‖ ≤ e1) (h3 : ‖S - c * Va‖ ≤ e3) (h4 : Va = Vs + I * H)
    (h5 : ‖Vs‖ ≤ e5) (h6 : ‖H‖ ≤ e6) :
    ‖P‖ ≤ e1 + e3 + r * (e5 + e6) := by
  have hr : 0 ≤ r := hc ▸ norm_nonneg c
  have decomp : P = (P - S) + (S - c * Va) + c * (Vs + I * H) := by rw [← h4]; ring
  have hVH : ‖Vs + I * H‖ ≤ e5 + e6 := by
    calc ‖Vs + I * H‖ ≤ ‖Vs‖ + ‖I * H‖ := norm_add_le _ _
      _ = ‖Vs‖ + ‖H‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ e5 + e6 := add_le_add h5 h6
  calc ‖P‖ = ‖(P - S) + (S - c * Va) + c * (Vs + I * H)‖ := by rw [← decomp]
    _ ≤ ‖(P - S) + (S - c * Va)‖ + ‖c * (Vs + I * H)‖ := norm_add_le _ _
    _ ≤ (‖P - S‖ + ‖S - c * Va‖) + ‖c * (Vs + I * H)‖ := by
        gcongr; exact norm_add_le _ _
    _ = ‖P - S‖ + ‖S - c * Va‖ + r * ‖Vs + I * H‖ := by rw [norm_mul, hc]
    _ ≤ e1 + e3 + r * (e5 + e6) := by
        gcongr

/-- `CoreMC` from the nine frozen pieces, in the order of n68's `--uses` list. -/
theorem coreMC_of (hSm : SmoothErrMC) (hEx : ExactMC) (hRL : RightLineMC) (hTr : TruncG)
    (hSh : ShiftG) (hHo : HoloInvL) (hLB : LeftBoundG) (hHB : HorizBoundG) (hPa : ParamsMS) :
    CoreMC := by
  intro A α0 C1 C X0 hA hα0 hα01 hC1 hC hInv
  obtain ⟨K, XP, hP⟩ := hPa A α0 C1 C hA hα0 hα01 hC1 hC
  refine ⟨K, max X0 XP, ?_⟩
  intro X hX q hqNZ χ hq t ht1 ht2 y hy1 hy2
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hXP : XP ≤ X := le_trans (le_max_right _ _) hX
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨_hX3, _hXa, hy1', hh0, hh1, hT0, hTX, hTT1, hα1, hα2, hσ34, hσ1, herr⟩ :=
    hP X hXP q hq1 hq y hy1 hy2
  have hy0 : 0 < y := by linarith
  have hσα : sig1 q X ≤ alp y := by linarith
  have hσpos : 0 < sig1 q X := by linarith
  -- P3: every height of the closed rectangle stays in `11 ≤ |v + t| ≤ 2X`.
  have height : ∀ v : ℝ, |v| ≤ Tp A C1 X → 11 ≤ |v + t| ∧ |v + t| ≤ 2 * X := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := abs_le.mp hv
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht1 ht2
      have hpos : 0 ≤ v + t := by linarith
      rw [abs_of_nonneg hpos]
      constructor <;> linarith
    · rw [abs_of_neg ht0] at ht1 ht2
      have hneg : v + t ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      constructor <;> linarith
  -- P3: the `InvLAt` bound at every point of the rectangle.
  have bnd : ∀ u v : ℝ, sig1 q X ≤ u → |v| ≤ Tp A C1 X →
      ‖invL χ t ((u : ℂ) + (v : ℂ) * I)‖ ≤ C * Real.log X ^ C1 := by
    intro u v hu hv
    obtain ⟨hlo, hhi⟩ := height v hv
    have key := hInv X hX0 q χ hq u (v + t) hu hlo hhi
    have e : (u : ℂ) + (v : ℂ) * I + (t : ℂ) * I = (u : ℂ) + ((v + t : ℝ) : ℂ) * I := by
      push_cast; ring
    unfold invL
    rw [e]
    exact key.2
  -- P3: membership in the closed rectangle.
  have hRect : ∀ s ∈ (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)),
      sig1 q X ≤ s.re ∧ |s.im| ≤ Tp A C1 X := by
    intro s hs
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hσα, Set.uIcc_of_le (by linarith)] at hs
    exact ⟨hs.1.1, abs_le.mpr hs.2⟩
  -- P3 / n59: holomorphy on the rectangle (nonvanishing from InvLAt, pole excluded by height).
  have hDiff : DifferentiableOn ℂ (invL χ t)
      (Set.uIcc (sig1 q X) (alp y) ×ℂ Set.uIcc (-(Tp A C1 X)) (Tp A C1 X)) := by
    apply hHo q χ t
    intro s hs
    obtain ⟨hre, him⟩ := hRect s hs
    obtain ⟨hlo, hhi⟩ := height s.im him
    have key := hInv X hX0 q χ hq s.re (s.im + t) hre hlo hhi
    have e : s + (t : ℂ) * I = (s.re : ℂ) + ((s.im + t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e]
    refine ⟨Or.inl ?_, key.1⟩
    intro h1
    have h2 : s.im + t = 0 := by
      have h3 := congrArg Complex.im h1
      simpa using h3
    rw [h2, abs_zero] at hlo
    norm_num at hlo
  -- P4: the nine applications.
  obtain ⟨hcont, hM⟩ := hRL q χ t (alp y) hα1
  have e1 := hSm q χ t (hp A X) y hh0 hy0
  have e2 := hEx q χ t (alp y) (hp A X) y hα1 hα2 hh0 hh1 hy0
  have e3 := hTr (invL χ t) (alp y) (hp A X) y (Tp A C1 X) (1 + 1 / (alp y - 1))
    (by linarith) hα2 hh0 hh1 hy0 hT0 hcont hM
  have e4 := hSh (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) hσpos hσα hh0 hy0 hT0.le hDiff
  have e5 := hLB (invL χ t) (sig1 q X) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 (by linarith) hh0 hh1 hy0 hT0.le
    (fun v hv1 hv2 => bnd (sig1 q X) v le_rfl (abs_le.mpr ⟨hv1, hv2⟩))
  have e6 := hHB (invL χ t) (sig1 q X) (alp y) (hp A X) y (Tp A C1 X) (C * Real.log X ^ C1)
    hσ34 hσα hα2 hh0 hh1 hy1'
    (fun x hx1 _ => ⟨bnd x (-(Tp A C1 X)) hx1 (by rw [abs_neg, abs_of_pos hT0]),
                     bnd x (Tp A C1 X) hx1 (by rw [abs_of_pos hT0])⟩)
  rw [← e2] at e3
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- P5: the four error terms sum to `err` exactly (by definition of `err`).
  have hfin : ‖pre χ t y‖ ≤
      err (hp A X) (Tp A C1 X) (alp y) (sig1 q X) (C * Real.log X ^ C1) y :=
    assemble _ _ _ _ _ _ _ _ _ _ _ hc e1 e3 e4 e5 e6
  -- P6.
  exact hfin.trans herr

end CoreCompRv752

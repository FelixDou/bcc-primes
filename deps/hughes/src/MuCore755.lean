import MsChain
namespace MuCore755
open ArcsMS ArcsMSCore ArcsMSChain Complex Finset

/-- Composition at q=1, t=0, with exactly the nine frozen inputs in graph order. -/
theorem main (hSmooth : SmoothErrMC) (hExact : ExactMu) (hRight : RightLineZ)
    (hTrunc : TruncG) (hShift : ShiftMu) (hLeft : LeftBoundG) (hHoriz : HorizBoundG)
    (hSplit : SplitMu) (hParams : ParamsMu) : MuCore := by
  intro A C1 C X0 hA hC1 hC hInv hBox
  obtain ⟨δ0, hδ, hδhalf, C0, hbox⟩ := hBox
  have hC0 : 0 ≤ C0 := (norm_nonneg (invZ 1)).trans
    (hbox 1 (by simp; linarith) (by norm_num) (by norm_num)).2
  obtain ⟨K, XP, HP⟩ := hParams A C1 C δ0 C0 hA hC1 hC hδ hC0
  refine ⟨K, max X0 XP, ?_⟩
  intro X hX
  have hXX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hXXP : XP ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3,hq,hh,hh1,hT,hTX,ha,ha2,hs,hsδ,hs1,herr⟩ := HP X hXXP
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hsa : sig1 1 X ≤ alp X := by linarith
  have hT0 : 0 ≤ Tp A C1 X := hT.le
  have hrect := hSplit A C1 C X0 δ0 C0 hInv hbox X hXX0 hq
    (sig1 1 X) (alp X) (Tp A C1 X) hsδ (le_refl _) hsa ha2 hT0 (by linarith)
  have memrect (u v : ℝ) (hu : sig1 1 X ≤ u) (hua : u ≤ alp X)
      (hv : -Tp A C1 X ≤ v) (hvT : v ≤ Tp A C1 X) :
      (u:ℂ)+(v:ℂ)*I ∈ Set.uIcc (sig1 1 X) (alp X) ×ℂ
        Set.uIcc (-Tp A C1 X) (Tp A C1 X) := by
    rw [Complex.mem_reProdIm, Set.uIcc_of_le hsa,
      Set.uIcc_of_le (by linarith : -Tp A C1 X ≤ Tp A C1 X)]
    simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      zero_mul, sub_self, add_zero, add_im, mul_im, mul_one, zero_add] using
      (show u ∈ Set.Icc (sig1 1 X) (alp X) ∧
        v ∈ Set.Icc (-Tp A C1 X) (Tp A C1 X) from ⟨⟨hu,hua⟩,⟨hv,hvT⟩⟩)
  have hshift := hShift (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)
    (by linarith) hsa hh hX0 hT0 (fun s hs => (hrect s hs).1)
  let B := max C0 (C*Real.log X^C1)
  have hleft := hLeft invZ (sig1 1 X) (hp A X) X (Tp A C1 X) B
    hs (by linarith) hh hh1 hX0 hT0 (fun v hv hvT =>
      (hrect _ (memrect _ _ (le_refl _) hsa hv hvT)).2)
  have hhoriz := hHoriz invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X) B
    hs hsa ha2 hh hh1 hX1 (fun u hu hua => ⟨
      (hrect _ (memrect u _ hu hua (le_refl _) (by linarith))).2,
      (hrect _ (memrect u _ hu hua (by linarith) (le_refl _))).2⟩)
  obtain ⟨hcont,hbound⟩ := hRight (alp X) ha
  have htrunc := hTrunc invZ (alp X) (hp A X) X (Tp A C1 X)
    (1+1/(alp X-1)) (by linarith) ha2 hh hh1 hX0 hT hcont hbound
  let χ : DirichletCharacter ℂ 1 := 1
  have hexact := hExact χ (alp X) (hp A X) X ha ha2 hh hh1 hX0
  rw [← hexact] at htrunc
  have hsmooth := hSmooth 1 χ 0 (hp A X) X hh hX0
  have hc : 0 ≤ 1/(2*Real.pi) := by positivity
  have hnorm : ‖((1/(2*Real.pi):ℝ):ℂ)‖ = 1/(2*Real.pi) := Complex.norm_of_nonneg hc
  have hside : ‖((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖ ≤
      1/(2*Real.pi)*(16*Real.pi*B*X^(sig1 1 X)/(hp A X)+
        32*(alp X-sig1 1 X)*B*X^(alp X)/(hp A X*(1+(Tp A C1 X)^2))) := by
    rw [norm_mul, hnorm, hshift]
    calc
      _ ≤ 1/(2*Real.pi)*(‖vertG invZ (sig1 1 X) (hp A X) X (Tp A C1 X)‖+
        ‖I*horizG invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hc
      _ = 1/(2*Real.pi)*(‖vertG invZ (sig1 1 X) (hp A X) X (Tp A C1 X)‖+
        ‖horizG invZ (sig1 1 X) (alp X) (hp A X) X (Tp A C1 X)‖) := by
          rw [norm_mul, norm_I, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hleft hhoriz) hc
  have hpre : ‖pre χ 0 X‖ ≤ err (hp A X) (Tp A C1 X) (alp X) (sig1 1 X) B X := by
    calc
      ‖pre χ 0 X‖ ≤ ‖pre χ 0 X-smo χ 0 (hp A X) X‖+‖smo χ 0 (hp A X) X‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (hp A X*X+1)+‖smo χ 0 (hp A X) X‖ := add_le_add hsmooth (le_refl _)
      _ ≤ (hp A X*X+1)+
          (‖smo χ 0 (hp A X) X-((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖+
           ‖((1/(2*Real.pi):ℝ):ℂ)*vertG invZ (alp X) (hp A X) X (Tp A C1 X)‖) :=
        add_le_add (le_refl _) (norm_le_norm_sub_add _ _)
      _ ≤ _ := by dsimp [err]; linarith
  have hχ (n : ℕ) : χ (n : ZMod 1) = 1 := by
    have hn : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hn, map_one]
  have hpre_eq : pre χ 0 X = ∑ n ∈ Icc 1 ⌊X⌋₊, ((ArithmeticFunction.moebius n:ℤ):ℂ) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mc, ofReal_zero, zero_mul, neg_zero, cpow_zero, mul_one, hχ]
  rw [← hpre_eq]
  exact hpre.trans herr
end MuCore755

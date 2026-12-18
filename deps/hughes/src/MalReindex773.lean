import MalBlocks773

namespace MalWork773
open ArcsAL Complex Finset

lemma reconstruct (Z : ℝ) (s0 m : ℕ) (hs0 : 0 < s0) (hm : 0 < m)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z) (hd : s0 ∣ m) :
    s0*(sPart Z m/s0) = sPart Z m ∧ 0 < sPart Z m/s0 ∧
      s0*(sPart Z m/s0)*rPart Z m = m := by
  have hdv := smooth_dvd_sPart Z s0 m hs0.ne' hm.ne' hS hd
  have he : s0*(sPart Z m/s0) = sPart Z m := Nat.mul_div_cancel' hdv
  exact ⟨he, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (sPart_ne_zero Z m)) hdv) hs0,
    by rw [he, srprod]⟩

lemma inner_nonzero_rough (Z w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ)
    (hne : innerTerm Z w q χ d ≠ 0) : ArcsMS.RZ Z d = 1 := by
  have hr : (ArcsMS.RZ Z d : ℂ) ≠ 0 := by
    intro h
    apply hne
    simp [innerTerm, h]
  unfold ArcsMS.RZ at hr ⊢
  by_cases h : ∀ p ∈ d.primeFactors, Z < (p : ℝ)
  · rw [if_pos h]
  · rw [if_neg h] at hr
    exact (hr (by rfl)).elim

lemma reindex_source (Z U M M1 M2 : ℝ) (s0 q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hM : 0 < M) (hM2 : M2 ≤ 2*M) (hU : 0 ≤ U) (hs0 : 0 < s0)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z) :
    ∑ m ∈ Icc 1 ⌊2*M⌋₊, sourceTerm Z U M1 M2 s0 q χ g w m =
      ∑ s ∈ smoothIndices Z ⌊2*M⌋₊ s0, outerTerm s0 q χ g w s *
        ∑ d ∈ block M1 M2 U (s0*s), innerTerm Z w q χ d := by
  classical
  let J : ℕ := ⌊2*M⌋₊
  let S := smoothIndices Z J s0
  let T := S.sigma (fun s => block M1 M2 U (s0*s))
  have hfwd (m : ℕ) (hm : m ∈ Icc 1 J)
      (hn : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
      (⟨sPart Z m/s0, rPart Z m⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ T := by
    have hc := source_nonzero Z U M1 M2 s0 q χ g w m hn
    have hmpos : 0 < m := (mem_Icc.mp hm).1
    obtain ⟨he, hsp, hem⟩ := reconstruct Z s0 m hs0 hmpos hS hc.1
    have hsle : sPart Z m/s0 ≤ J :=
      (Nat.div_le_self _ _).trans ((Nat.le_of_dvd hmpos (sPart_dvd Z m)).trans (mem_Icc.mp hm).2)
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨hsp, hsle⟩, ?_⟩
      rw [he]
      exact fixed_of_smooth Z _ (sPart_ne_zero Z m) (smooths Z m)
    · apply (mem_block M1 M2 U (s0*(sPart Z m/s0)) (rPart Z m)
        (Nat.mul_pos hs0 hsp) hU).mpr
      have hr : (s0 : ℝ)*((sPart Z m/s0 : ℕ) : ℝ)*(rPart Z m : ℝ) = (m : ℝ) := by exact_mod_cast hem
      simpa only [Nat.cast_mul, ← mul_assoc, hr] using hc.2
  trans ∑ p ∈ T, outerTerm s0 q χ g w p.1 * innerTerm Z w q χ p.2
  · apply sum_bij_ne_zero
      (fun m _ _ => (⟨sPart Z m/s0, rPart Z m⟩ : Sigma (fun _ : ℕ => ℕ)))
    · exact hfwd
    · intro m hm hn n hnm hnn heq
      have hmpos : 0 < m := (mem_Icc.mp hm).1
      have hnpos : 0 < n := (mem_Icc.mp hnm).1
      have hc := source_nonzero Z U M1 M2 s0 q χ g w m hn
      have hcn := source_nonzero Z U M1 M2 s0 q χ g w n hnn
      have hmrec := (reconstruct Z s0 m hs0 hmpos hS hc.1).2.2
      have hnrec := (reconstruct Z s0 n hs0 hnpos hS hcn.1).2.2
      have he1 : sPart Z m/s0 = sPart Z n/s0 := congrArg Sigma.fst heq
      have he2 : rPart Z m = rPart Z n := congrArg Sigma.snd heq
      rw [he1, he2, hnrec] at hmrec
      exact hmrec.symm
    · intro p hp hn
      obtain ⟨hsS, hdI⟩ := mem_sigma.mp hp
      obtain ⟨hsI, hsmooth⟩ := mem_filter.mp hsS
      have hspos : 0 < p.1 := (mem_Icc.mp hsI).1
      have hdpos := block_pos M1 M2 U (s0*p.1) p.2 hdI
      have hr := inner_nonzero_rough Z w q χ p.2 (right_ne_zero_of_mul hn)
      have hhpos := Nat.mul_pos hs0 hspos
      have hparts := split_parts Z (s0*p.1) p.2 hhpos.ne' hdpos.ne'
        (smooth_of_fixed Z _ hsmooth) hr
      have hb := (mem_block M1 M2 U (s0*p.1) p.2 hhpos hU).mp hdI
      have hmr : ((s0*p.1*p.2 : ℕ) : ℝ) ≤ 2*M := by
        simpa only [Nat.cast_mul] using hb.2.1.trans hM2
      have hmpos : 0 < s0*p.1*p.2 := Nat.mul_pos hhpos hdpos
      have hmI : s0*p.1*p.2 ∈ Icc 1 J :=
        mem_Icc.mpr ⟨hmpos, (Nat.le_floor_iff' hmpos.ne').mpr hmr⟩
      have hI : M1 < ((s0*p.1*p.2 : ℕ) : ℝ) ∧ ((s0*p.1*p.2 : ℕ) : ℝ) ≤ M2 ∧ U < (p.2 : ℝ) := by
        simpa only [Nat.cast_mul] using hb
      have heq := source_at_product Z U M1 M2 s0 p.1 p.2 q χ g w hs0 hspos hdpos hsmooth hr hI
      refine ⟨s0*p.1*p.2, hmI, heq.symm ▸ hn, ?_⟩
      apply Sigma.ext
      · rw [hparts.1, Nat.mul_div_cancel_left _ hs0]
      · simpa only [heq_iff_eq] using hparts.2
    · intro m hm hn
      exact source_eq_product Z U M1 M2 s0 q m χ g w hs0 (mem_Icc.mp hm).1 hS hn
  · change (∑ p ∈ S.sigma _, _) = _
    rw [← sum_sigma' S (fun s => block M1 M2 U (s0*s))
      (fun s d => outerTerm s0 q χ g w s * innerTerm Z w q χ d)]
    apply sum_congr rfl
    intro s hs
    exact (mul_sum _ _ _).symm

lemma mal_source (x κ M t : ℝ) (q s0 : ℕ) (χ : DirichletCharacter ℂ q) (α : ℤ → ℂ)
    (v M1 M2 : ℝ) (g : ℕ → ℂ) (hM : 0 < M) (hM1 : M ≤ M1)
    (hα : ∀ m : ℤ, α m = if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
      (m : ℂ)^((v : ℂ)*I) * g (sPart (Real.exp (Real.log x^(1-κ))) m.toNat) *
        ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x^(1-κ))) m.toNat) : ℤ) : ℂ) *
        (if x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m.toNat : ℝ) then 1 else 0)
      else 0) :
    Mal M q s0 χ α t = (M : ℂ)⁻¹ *
      ∑ m ∈ Icc 1 ⌊2*M⌋₊,
        sourceTerm (Real.exp (Real.log x^(1-κ))) (x^(1/5 : ℝ)) M1 M2 s0 q χ g (t+v) m := by
  classical
  unfold Mal ArcsMV.dpoly
  congr 1
  apply sum_congr rfl
  intro m hm
  dsimp only
  rw [drop_coprime]
  rw [hα (m : ℤ)]
  simp only [Int.cast_natCast, Int.toNat_natCast, sourceTerm]
  have hmpos : 0 < m := (mem_Icc.mp hm).1
  by_cases hd : s0 ∣ m
  · by_cases hI : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · by_cases hU : x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)
      · rw [if_pos hd, if_pos hI, if_pos hU, if_pos ⟨hd, hI.1, hI.2, hU⟩]
        simp only [mul_one]
        have hp := phase_add m hmpos v t
        calc
          _ = (g (sPart (Real.exp (Real.log x^(1-κ))) m) *
            ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x^(1-κ))) m) : ℤ) : ℂ) * χ (m/s0 : ℕ)) *
            ((m : ℂ)^((v : ℂ)*I) * (m : ℂ)^((t : ℂ)*I)) := by ring
          _ = _ := by rw [hp]
      · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
        rw [if_pos hd, if_pos hI, if_neg hU, if_neg hn]
        simp only [mul_zero, zero_mul]
    · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
      rw [if_pos hd, if_neg hI, if_neg hn]
      simp only [zero_mul]
  · have hn : ¬ (s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧
          x^(1/5 : ℝ) < (rPart (Real.exp (Real.log x^(1-κ))) m : ℝ)) := by tauto
    rw [if_neg hd, if_neg hn]
    simp only [zero_mul]

end MalWork773

import MalArithmetic773

namespace MalWork773
open ArcsAL Complex Finset

noncomputable def block (M1 M2 U : ℝ) (h : ℕ) : Finset ℕ :=
  Icc (⌊max (M1 / (h : ℝ)) U⌋₊ + 1) ⌊M2 / (h : ℝ)⌋₊

noncomputable def smoothIndices (Z : ℝ) (J s0 : ℕ) : Finset ℕ :=
  (Icc 1 J).filter (fun s => sPart Z (s0*s) = s0*s)

noncomputable def sourceTerm (Z U M1 M2 : ℝ) (s0 q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ) (m : ℕ) : ℂ :=
  if s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) then
    g (sPart Z m) * ((ArithmeticFunction.moebius (rPart Z m) : ℤ) : ℂ) *
      χ (m/s0 : ℕ) * (m : ℂ)^((w : ℂ)*I)
  else 0

noncomputable def innerTerm (Z w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (ArcsMS.RZ Z d : ℂ) * χ d * (d : ℂ)^((w : ℂ)*I)

noncomputable def outerTerm (s0 q : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (s : ℕ) : ℂ :=
  g (s0*s) * χ s * ((s0*s : ℕ) : ℂ)^((w : ℂ)*I)

lemma source_nonzero (Z U M1 M2 : ℝ) (s0 q : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (m : ℕ) (hne : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
    s0 ∣ m ∧ M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) := by
  unfold sourceTerm at hne
  split_ifs at hne with h
  · exact h
  · exact (hne rfl).elim

lemma block_pos (M1 M2 U : ℝ) (h d : ℕ) (hd : d ∈ block M1 M2 U h) : 0 < d := by
  have := (mem_Icc.mp hd).1
  omega

lemma mem_block (M1 M2 U : ℝ) (h d : ℕ) (hh : 0 < h) (hU : 0 ≤ U) :
    d ∈ block M1 M2 U h ↔ M1 < (h : ℝ)*(d : ℝ) ∧
      (h : ℝ)*(d : ℝ) ≤ M2 ∧ U < (d : ℝ) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ha : 0 ≤ max (M1/(h : ℝ)) U := hU.trans (le_max_right _ _)
  constructor
  · intro hd
    have hdp := block_pos M1 M2 U h d hd
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hd
    have hleft : max (M1/(h : ℝ)) U < (d : ℝ) :=
      (Nat.floor_lt ha).mp (by omega)
    have hright : (d : ℝ) ≤ M2/(h : ℝ) := (Nat.le_floor_iff' hdp.ne').mp hhi
    exact ⟨(div_lt_iff₀ hh').mp (lt_of_le_of_lt (le_max_left _ _) hleft) |>.trans_eq (mul_comm _ _),
      by nlinarith [(le_div_iff₀ hh').mp hright], lt_of_le_of_lt (le_max_right _ _) hleft⟩
  · rintro ⟨hleft, hright, hdu⟩
    have hdpos : 0 < d := by exact_mod_cast (lt_of_le_of_lt hU hdu)
    apply mem_Icc.mpr
    constructor
    · have hmax : max (M1/(h : ℝ)) U < (d : ℝ) :=
        max_lt ((div_lt_iff₀ hh').mpr (by nlinarith)) hdu
      have := (Nat.floor_lt ha).mpr hmax
      omega
    · exact (Nat.le_floor_iff' hdpos.ne').mpr ((le_div_iff₀ hh').mpr (by nlinarith))

lemma source_at_product (Z U M1 M2 : ℝ) (s0 s d q : ℕ)
    (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) (w : ℝ)
    (hs0 : 0 < s0) (hs : 0 < s) (hd : 0 < d)
    (hsm : sPart Z (s0*s) = s0*s) (hr : ArcsMS.RZ Z d = 1)
    (hI : M1 < ((s0*s*d : ℕ) : ℝ) ∧ ((s0*s*d : ℕ) : ℝ) ≤ M2 ∧ U < (d : ℝ)) :
    sourceTerm Z U M1 M2 s0 q χ g w (s0*s*d) =
      outerTerm s0 q χ g w s * innerTerm Z w q χ d := by
  have hp := split_parts Z (s0*s) d (Nat.mul_pos hs0 hs).ne' hd.ne'
    (smooth_of_fixed Z _ hsm) hr
  have hdiv : s0 ∣ s0*s*d := by exact ⟨s*d, by ring⟩
  have he : (s0*s*d)/s0 = s*d := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ hs0]
  unfold sourceTerm outerTerm innerTerm
  rw [hp.1, hp.2, if_pos ⟨hdiv, hI.1, hI.2.1, hI.2.2⟩, he]
  have hc : χ (s*d : ℕ) = χ s * χ d := by rw [Nat.cast_mul, map_mul]
  rw [hc, phase_mul, hr, Complex.ofReal_one]
  ring

lemma source_eq_product (Z U M1 M2 : ℝ) (s0 q m : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (w : ℝ) (hs0 : 0 < s0) (hm : 0 < m)
    (hS : ∀ p ∈ s0.primeFactors, (p : ℝ) ≤ Z)
    (hne : sourceTerm Z U M1 M2 s0 q χ g w m ≠ 0) :
    sourceTerm Z U M1 M2 s0 q χ g w m =
      outerTerm s0 q χ g w (sPart Z m/s0) * innerTerm Z w q χ (rPart Z m) := by
  have hc := source_nonzero Z U M1 M2 s0 q χ g w m hne
  have hdv := smooth_dvd_sPart Z s0 m hs0.ne' hm.ne' hS hc.1
  have he : s0*(sPart Z m/s0) = sPart Z m := Nat.mul_div_cancel' hdv
  have hem : s0*(sPart Z m/s0)*rPart Z m = m := by rw [he, srprod]
  have hs : 0 < sPart Z m/s0 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (sPart_ne_zero Z m)) hdv) hs0
  have hfixed : sPart Z (s0*(sPart Z m/s0)) = s0*(sPart Z m/s0) := by
    rw [he]; exact fixed_of_smooth Z _ (sPart_ne_zero Z m) (smooths Z m)
  have hI : M1 < ((s0*(sPart Z m/s0)*rPart Z m : ℕ) : ℝ) ∧
      ((s0*(sPart Z m/s0)*rPart Z m : ℕ) : ℝ) ≤ M2 ∧ U < (rPart Z m : ℝ) := by
    rw [hem]; exact hc.2
  have h := source_at_product Z U M1 M2 s0 (sPart Z m/s0) (rPart Z m) q χ g w hs0 hs
    (rough_pos Z m hm.ne') hfixed (roughr Z m) hI
  rwa [hem] at h

end MalWork773

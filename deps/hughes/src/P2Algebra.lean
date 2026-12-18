import EnginePos
import P2Measure

open Count Dirty Engine EnginePos
open scoped Classical

namespace P2Algebra

lemma det_gE (ν u c v d : ℤ) (hg : u*d-c*v=1) (z z' : Vec) :
    det (gE ν u c v d z) (gE ν u c v d z') = -ν * det z z' := by
  calc
    _ = -ν * (u*d-c*v) * det z z' := by dsimp [det, gE]; ring
    _ = _ := by rw [hg, mul_one]

lemma guard_iff (ν u c v d : ℤ) (hg : u*d-c*v=1) (z z' : Vec) (D : ℕ)
    (hc : Int.gcd D ν = 1) :
    (D:ℤ) ∣ det (gE ν u c v d z) (gE ν u c v d z') ↔ (D:ℤ) ∣ det z z' := by
  rw [det_gE _ _ _ _ _ hg, neg_mul, Int.dvd_neg]
  constructor
  · exact fun h => Int.dvd_of_dvd_mul_right_of_gcd_one h hc
  · exact fun h => dvd_mul_of_dvd_right h ν

lemma quotient (ν u c v d : ℤ) (hg : u*d-c*v=1) (z z' : Vec) (D : ℕ)
    (hD : (D:ℤ) ∣ det z z') :
    det (gE ν u c v d z) (gE ν u c v d z') / D = -ν * (det z z' / D) := by
  rw [det_gE _ _ _ _ _ hg]
  exact Int.mul_ediv_assoc _ hD

lemma env_eq (k : Kern) (ν u c v d : ℤ) (hν : ν ≠ 0) (hg : u*d-c*v=1)
    (z z' : Vec) (D a b : ℕ) (hc : Int.gcd D ν = 1) :
    envNu k ν (gE ν u c v d z) (gE ν u c v d z') D a b = env k z z' D a b := by
  have hguard := guard_iff ν u c v d hg z z' D hc
  by_cases hD : (D:ℤ) ∣ det z z'
  · simp only [envNu, env, if_pos hD, if_pos (hguard.mpr hD), quotient ν u c v d hg z z' D hD]
    have hνr : (ν:ℝ) ≠ 0 := by exact_mod_cast hν
    have harg : -(((↑(-ν * (det z z' / D)) : ℝ) / k.Y) / (ν:ℝ)) =
        (↑(det z z' / D) : ℝ) / k.Y := by
      push_cast
      calc
        _ = ((ν:ℝ)/(ν:ℝ))*((↑(det z z' / D):ℝ)/k.Y) := by ring
        _ = _ := by rw [div_self hνr, one_mul]
    rw [harg]
  · simp only [envNu, env, if_neg hD, if_neg (fun h => hD (hguard.mp h))]

lemma vanish (L A0 : ℝ) (k : Kern) (ν : ℤ) (hν : ν ≠ 0)
    (hM : MeasurableSet (M1nu L A0 k.Y ν)) (Q Q' : Vec) (D a b : ℕ)
    (hn : ¬ ν ∣ det Q Q') :
    PsiRawNu k ν Q Q' D a b = 0 ∧ PsiCompNu k L A0 ν Q Q' D a b = 0 ∧
      PsiNu k L A0 ν Q Q' D a b = 0 := by
  by_cases hD : (D:ℤ) ∣ det Q Q'
  · have hqt : ¬ ν ∣ det Q Q' / D := by
      intro h
      apply hn
      rw [← Int.ediv_mul_cancel hD]
      exact dvd_mul_of_dvd_left h _
    have hr : det Q Q' / D ≠ ν * ((a:ℤ)-b) := by
      intro h
      apply hqt
      exact ⟨(a:ℤ)-b,h⟩
    have hf : ¬ ν ∣ det Q Q' / D - ν*((a:ℤ)-b) := by
      intro h
      apply hqt
      have hh := dvd_add h (dvd_mul_right ν ((a:ℤ)-b))
      simpa only [sub_add_cancel] using hh
    have hraw : PsiRawNu k ν Q Q' D a b = 0 := by simp [PsiRawNu, hr]
    have hcomp : PsiCompNu k L A0 ν Q Q' D a b = 0 := by
      rw [PsiCompNu, P2Measure.cmpNu_zero L A0 k.Y ν _ hν hf hM, mul_zero]
    exact ⟨hraw,hcomp,by rw [PsiNu,hraw,hcomp,sub_self]⟩
  · have he : envNu k ν Q Q' D a b = 0 := by simp only [envNu, if_neg hD]
    simp only [PsiRawNu, PsiCompNu, PsiNu, he, Complex.ofReal_zero, zero_mul, sub_self,
      and_self]

lemma transport (L A0 : ℝ) (k : Kern) (hk : k.cmp = cmpM1 L A0 k.Y)
    (ν u c v d : ℤ) (hν : ν ≠ 0) (hg : u*d-c*v=1)
    (hM : MeasurableSet (M1 L A0 k.Y)) (hNu : MeasurableSet (M1nu L A0 k.Y ν))
    (z z' : Vec) (D a b : ℕ) (hc : Int.gcd D ν = 1) :
    PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') D a b = PsiRaw k z z' D a b ∧
    PsiCompNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') D a b = PsiComp k z z' D a b ∧
    PsiNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') D a b = Psi k z z' D a b := by
  have he := env_eq k ν u c v d hν hg z z' D a b hc
  by_cases hD : (D:ℤ) ∣ det z z'
  · have hq := quotient ν u c v d hg z z' D hD
    have hind : -ν*(det z z'/D) = ν*((a:ℤ)-b) ↔ det z z'/D = (b:ℤ)-a := by
      constructor
      · intro h
        apply mul_left_cancel₀ hν
        nlinarith [h]
      · intro h
        rw [h]
        ring
    have hraw : PsiRawNu k ν (gE ν u c v d z) (gE ν u c v d z') D a b =
        PsiRaw k z z' D a b := by
      simp only [PsiRawNu, PsiRaw, he, hq, hind]
    have hf : -ν * (det z z'/D) - ν*((a:ℤ)-b) = -ν*(det z z'/D-b+a) := by ring
    have hcomp : PsiCompNu k L A0 ν (gE ν u c v d z) (gE ν u c v d z') D a b =
        PsiComp k z z' D a b := by
      rw [PsiCompNu, PsiComp, he, hq, hf, P2Measure.cmpNu_mul L A0 k.Y ν _ hν hM hNu, hk]
    refine ⟨hraw,hcomp,?_⟩
    rw [PsiNu,hraw,hcomp]
    simp only [PsiRaw,PsiComp,Psi,mul_sub]
  · have he0 : env k z z' D a b = 0 := by simp only [env, if_neg hD]
    simp only [PsiRawNu,PsiRaw,PsiCompNu,PsiComp,PsiNu,Psi,he,he0,
      Complex.ofReal_zero,zero_mul,sub_self,and_self]

theorem main (hdefs : Engine.DefsPins) : EnginePos.P2 := by
  have hM : ∀ L A0 Y : ℝ, MeasurableSet (M1 L A0 Y) := by
    unfold Engine.DefsPins at hdefs
    tauto
  have hNu : ∀ (L A0 Y : ℝ) (ν : ℤ), MeasurableSet (M1nu L A0 Y ν) := by
    unfold Engine.DefsPins at hdefs
    tauto
  intro ν u c v d hhyp L A0 k hk D a b hc
  constructor
  · intro Q Q' _ _ hn
    exact vanish L A0 k ν hhyp.1 (hNu L A0 k.Y ν) Q Q' D a b hn
  · intro z z' _ _ _ _
    exact transport L A0 k hk ν u c v d hhyp.1 hhyp.2.2.2.2.2
      (hM L A0 k.Y) (hNu L A0 k.Y ν) z z' D a b hc

end P2Algebra

import APBase496

namespace APGood496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 APGeometry496 APBase496
lemma dZ_period (t : ℝ) (m : ℤ) : dZ (t + m) = dZ t := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma tests_period (X : Data) (k : Kern) (G : Finset (Site X)) (t : ℝ) (m : ℤ) :
    (Test1r X k G (t + m) ∧ Test2r X G (t + m)) ↔
      (Test1r X k G t ∧ Test2r X G t) := by
  have hn (a b : ℕ) : dZ ((a : ℝ) * b * (t + m)) = dZ ((a : ℝ) * b * t) := by
    convert dZ_period ((a : ℝ) * b * t) ((a : ℤ) * b * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  have hd (a b c : ℕ) : dZ (((a : ℝ) - b) * c * (t + m)) =
      dZ (((a : ℝ) - b) * c * t) := by
    convert dZ_period (((a : ℝ) - b) * c * t) (((a : ℤ) - b) * c * m) using 1 <;>
      push_cast <;> congr 1 <;> ring
  simp only [Test1r, Test2r, Int.cast_natCast, hn, hd]

lemma wc_det (z : Vec) (hz : Primitive z) : det z (wc z) = 1 := by
  dsimp [det, wc]
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [show Int.gcd z.1 z.2 = 1 from hz] at h
  norm_num only [Nat.cast_one] at h
  simpa only [mul_neg, sub_neg_eq_add] using h.symm

lemma slope_tests (X : Data) (k : Kern) (G : Finset (Site X))
    (ν : ℤ) (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (hz : Primitive z) (hU : 0 < (image ν Q z).1)
    (cU dU : ℤ) (hc : (image ν Q z).1*dU-(image ν Q z).2*cU=1) :
    (Test1r X k G (-(ν : ℝ)*cU/(image ν Q z).1) ∧
      Test2r X G (-(ν : ℝ)*cU/(image ν Q z).1)) ↔
    Test1r X k G (rhoR ν ((cOf Q : ℝ)/Q.1) z) ∧
      Test2r X G (rhoR ν ((cOf Q : ℝ)/Q.1) z) := by
  obtain ⟨m,hm⟩ := APGeometry496.ratio ν Q.1 (cOf Q) Q.2 (dRoot Q)
    (ne_of_gt hu) (canonical Q hQ hu).2.2 z (wc z) hU (wc_det z hz) cU dU hc
  have he : -(ν : ℝ)*cU/(image ν Q z).1 =
      rhoR ν ((cOf Q : ℝ)/Q.1) z + m := by
    dsimp [rhoR]
    simp only [image, mul_div_assoc] at hm ⊢
    linarith
  rw [he]
  exact tests_period X k G _ m

lemma good_image (X : Data) (k : Kern) (G : Finset (Site X))
    (ν : ℤ) (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (hz : Cnu ν z) (hU : 0 < (image ν Q z).1) :
    GoodA X k ν (image ν Q z) G ↔
      Test1r X k G (rhoR ν ((cOf Q : ℝ)/Q.1) z) ∧
        Test2r X G (rhoR ν ((cOf Q : ℝ)/Q.1) z) := by
  constructor
  · rintro ⟨cU,dU,hc,h1,h2⟩
    exact (slope_tests X k G ν Q z hQ hu hz.1 hU cU dU hc).mp ⟨h1,h2⟩
  · intro ht
    have hp := image_primitive ν Q z hQ hu hz
    have hc := (canonical (image ν Q z) hp hU).2.2
    have ht' := (slope_tests X k G ν Q z hQ hu hz.1 hU
      (cOf (image ν Q z)) (dRoot (image ν Q z)) (by simpa [mul_comm] using hc)).mpr ht
    exact ⟨cOf (image ν Q z),dRoot (image ν Q z),by simpa [mul_comm] using hc,ht'.1,ht'.2⟩

lemma image_line (X : Data) (ν : ℤ)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (hz : Primitive z) (q : Site X) :
    (val q : ℤ) ∣ (image ν Q z).1 ↔
      ellP (val q) ν Q.1 (cOf Q) = lineP (val q) z := by
  haveI : Fact (Nat.Prime (val q)) := ⟨site_prime q⟩
  rw [APGeometry496.divisibility ν Q.1 (cOf Q) Q.2 (dRoot Q)
    (canonical Q hQ hu).2.2 (val q) (hband q.1 q.2.1 q.2.2) z hz]
  exact eq_comm

lemma kernel_image (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ)
    (hν : ν ≠ 0) (hk : k.cmp = cmpM1 L A0 k.Y)
    (hband : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν)
    (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (z z' : Vec) (G H : Finset (Site X)) :
    (edgeC X : ℂ) * PsiNu k L A0 ν (image ν Q z) (image ν Q z')
      (DprodG X G H) (aprodG X G H) (bprodG X G H) = stepW X k z z' G H := by
  rw [(APKernel496.transport L A0 k hk ν Q.1 (cOf Q) Q.2 (dRoot Q) hν
    (canonical Q hQ hu).2.2 (APMeasure496.measurableSet_M1 L A0 k.Y)
    (APMeasure496.measurableSet_M1nu L A0 k.Y ν) z z' _ _ _
    (list_coprime X ν hband G H)).2.2]
  rfl

end APGood496

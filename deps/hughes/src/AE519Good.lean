import AE519Base

/-! Goodness of a source state at its canonical completion, and the line/divisibility
transfer. `dZ_period`, `tests_period` and `image_line` are copied from the closed
ArithPathProof496 (module APGood496, n133). `goodA_iff` and `bad_iff` are new: they remove
the existential completion of `GoodA` and identify `¬ GoodA` with the frozen `badRoot`. -/

namespace AE519Good
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 AE519Geometry AE519Base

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

/-- `GoodA` at a primitive `Q` with `Q.1 > 0` is the pair of tests at the canonical
completion `cOf Q`: any other completion differs by an integer multiple of `Q.1`, which
shifts the test argument by an integer. -/
lemma goodA_iff (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (Q : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1) :
    GoodA X k ν Q G ↔
      (Test1r X k G (-(ν : ℝ) * ((cOf Q : ℝ) / Q.1)) ∧
        Test2r X G (-(ν : ℝ) * ((cOf Q : ℝ) / Q.1))) := by
  have hc := (canonical Q hQ hu).2.2
  have hur : (Q.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  constructor
  · rintro ⟨cP, dP, hcd, h1, h2⟩
    obtain ⟨α, β, hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hQ
    obtain ⟨h, hdiff⟩ : ∃ h : ℤ, cP = cOf Q + Q.1 * h :=
      ⟨α * (cP - cOf Q) + β * (dP - dRoot Q), by
        linear_combination (-(cP - cOf Q)) * hab - β * hcd + β * hc⟩
    have hdr : (cP : ℝ) = (cOf Q : ℝ) + (Q.1 : ℝ) * (h : ℝ) := by exact_mod_cast hdiff
    have heq : -(ν : ℝ) * cP / Q.1 =
        -(ν : ℝ) * ((cOf Q : ℝ) / Q.1) + ((-ν * h : ℤ) : ℝ) := by
      rw [hdr]
      push_cast
      field_simp
      ring
    have ht := (tests_period X k G (-(ν : ℝ) * ((cOf Q : ℝ) / Q.1)) (-ν * h)).mp
    rw [← heq] at ht
    exact ht ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨cOf Q, dRoot Q, by linear_combination hc, ?_, ?_⟩
    · rwa [mul_div_assoc]
    · rwa [mul_div_assoc]

/-- A source state fails `GoodA` exactly when its normalized root is bad. -/
lemma bad_iff (X : Data) (k : Kern) (ν : ℤ) (G : Finset (Site X)) (Q : Vec)
    (hQ : Primitive Q) (hu : 0 < Q.1) :
    ¬ GoodA X k ν Q G ↔ badRoot X k ν G ((cOf Q : ℝ) / Q.1) := by
  rw [goodA_iff X k ν G Q hQ hu]
  rfl

lemma image_line (X : Data) (ν : ℤ)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (hz : Primitive z) (q : Site X) :
    (val q : ℤ) ∣ (image ν Q z).1 ↔
      ellP (val q) ν Q.1 (cOf Q) = lineP (val q) z := by
  have : Fact (Nat.Prime (val q)) := ⟨site_prime q⟩
  rw [AE519Geometry.divisibility ν Q.1 (cOf Q) Q.2 (dRoot Q)
    (canonical Q hQ hu).2.2 (val q) (hband q.1 q.2.1 q.2.2) z hz]
  exact eq_comm

lemma primitive_e1 : Primitive e1 := by
  simp [Primitive, e1]

/-- The source line condition: `q ∣ Q.1` iff the prescribed line of `Q` is the line of `e1`. -/
lemma src_line (X : Data) (ν : ℤ)
    (hband : ∀ i, ∀ q ∈ Dirty.P X i, ¬ (q : ℤ) ∣ ν)
    (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (q : Site X) :
    (val q : ℤ) ∣ Q.1 ↔ ellP (val q) ν Q.1 (cOf Q) = lineP (val q) e1 := by
  have h := image_line X ν hband Q e1 hQ hu primitive_e1 q
  rwa [image_e1] at h

end AE519Good

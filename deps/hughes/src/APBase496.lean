import APGeometry496

namespace APBase496
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 APGeometry496

lemma box_mem (A B : ℝ) (Q : Vec) : Q ∈ boxPts A B ↔
    Primitive Q ∧ InW A B ((Q.1 : ℝ), (Q.2 : ℝ)) := by
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, InW]
  tauto

lemma box_primitive {A B : ℝ} {Q : Vec} (hQ : Q ∈ boxPts A B) : Primitive Q :=
  ((box_mem A B Q).mp hQ).1

lemma box_pos {A B : ℝ} (hA : 0 < A) {Q : Vec} (hQ : Q ∈ boxPts A B) : 0 < Q.1 := by
  have h := ((box_mem A B Q).mp hQ).2.1
  change A ≤ (Q.1 : ℝ) at h
  exact_mod_cast (lt_of_lt_of_le hA h)

/-- Integer companion for the frozen canonical remainder cOf. -/
def dRoot (Q : Vec) : ℤ :=
  Int.gcdA Q.1 Q.2 - Q.2 * ((-Int.gcdB Q.1 Q.2) / Q.1)

lemma canonical (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) :
    0 ≤ cOf Q ∧ cOf Q < Q.1 ∧ Q.1 * dRoot Q - cOf Q * Q.2 = 1 := by
  have hg := Int.gcd_eq_gcd_ab Q.1 Q.2
  rw [show Int.gcd Q.1 Q.2 = 1 from hQ] at hg
  norm_num only [Nat.cast_one] at hg
  have hd := Int.emod_add_ediv_mul (-Int.gcdB Q.1 Q.2) Q.1
  refine ⟨Int.emod_nonneg _ (ne_of_gt hu), Int.emod_lt_of_pos _ hu, ?_⟩
  dsimp [dRoot, cOf]
  linear_combination -hg - Q.2 * hd

abbrev image (ν : ℤ) (Q : Vec) : Vec → Vec :=
  gE ν Q.1 (cOf Q) Q.2 (dRoot Q)

lemma image_e1 (ν : ℤ) (Q : Vec) : image ν Q e1 = Q := by
  ext <;> simp [image, gE, e1]

lemma image_inj (ν : ℤ) (Q : Vec) (hν : ν ≠ 0) (hQ : Primitive Q) (hu : 0 < Q.1) :
    Function.Injective (image ν Q) :=
  image_injective ν Q.1 (cOf Q) Q.2 (dRoot Q) (canonical Q hQ hu).2.2 hν

lemma image_primitive (ν : ℤ) (Q z : Vec) (hQ : Primitive Q) (hu : 0 < Q.1)
    (hz : Cnu ν z) : Primitive (image ν Q z) :=
  (primitive_image_iff ν Q.1 (cOf Q) Q.2 (dRoot Q) (canonical Q hQ hu).2.2 z).mpr hz

lemma real_image (ν : ℤ) (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    (Q : Vec) (hQ : Primitive Q) (hu : 0 < Q.1) (z : Vec) :
    gEr ν A B ((Q.1 : ℝ)/A) ((Q.2 : ℝ)/B) ((cOf Q : ℝ)/Q.1) z =
      (((image ν Q z).1 : ℝ), ((image ν Q z).2 : ℝ)) := by
  have hur : (Q.1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  have hg := congrArg (fun a : ℤ => (a : ℝ)) (canonical Q hQ hu).2.2
  push_cast at hg
  apply Prod.ext
  · dsimp [gEr, tau, image, gE]
    push_cast
    field_simp
    <;> ring
  · dsimp [gEr, tau, image, gE]
    push_cast
    field_simp
    <;> linear_combination ((ν : ℝ) * (z.2 : ℝ)) * hg

lemma root_ranges (A B : ℝ) (hA : 0 < A) (Q : Vec) (hQ : Q ∈ boxPts A B) :
    1 ≤ (Q.1 : ℝ)/A ∧ (Q.1 : ℝ)/A ≤ 16 ∧
    0 ≤ (cOf Q : ℝ)/Q.1 ∧ (cOf Q : ℝ)/Q.1 < 1 := by
  have hw := ((box_mem A B Q).mp hQ).2
  have hu := box_pos hA hQ
  have hc := canonical Q (box_primitive hQ) hu
  have hur : (0 : ℝ) < Q.1 := by exact_mod_cast hu
  refine ⟨(le_div_iff₀ hA).mpr ?_, (div_le_iff₀ hA).mpr ?_,
    div_nonneg (by exact_mod_cast hc.1) hur.le, (div_lt_one hur).mpr ?_⟩
  · simpa using hw.1
  · simpa [mul_comm] using hw.2.1
  · exact_mod_cast hc.2.1

lemma site_prime {X : Data} (q : Site X) : Nat.Prime (val q) :=
  (Finset.mem_filter.mp q.2.2).2

lemma list_coprime (X : Data) (ν : ℤ)
    (hν : ∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν) (G H : Finset (Site X)) :
    Int.gcd (DprodG X G H) ν = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  change IsCoprime ((∏ q ∈ G ∩ H, val q : ℕ) : ℤ) ν
  push_cast
  apply IsCoprime.prod_left
  intro q hq
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  exact_mod_cast ((site_prime q).coprime_iff_not_dvd.mpr (by
    intro hd
    apply hν q.1 q.2.1 q.2.2
    exact Int.natCast_dvd.mpr hd)).gcd_eq_one

lemma joined_symm (X : Data) (G H : Finset (Site X)) :
    JoinedG X G H ↔ JoinedG X H G := by
  simp only [JoinedG, Finset.inter_comm]

lemma det_trans (ν : ℤ) (U V W : Vec) (hV : Primitive V)
    (hUV : ν ∣ det U V) (hVW : ν ∣ det V W) : ν ∣ det U W := by
  obtain ⟨a,b,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hV
  have he : det U W = (a*U.1+b*U.2)*det V W + (a*W.1+b*W.2)*det U V := by
    dsimp [det]
    linear_combination -(U.1*W.2-U.2*W.1)*h
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hVW _) (dvd_mul_of_dvd_right hUV _)

lemma det_swap (ν : ℤ) (U V : Vec) : ν ∣ det U V ↔ ν ∣ det V U := by
  have h : det V U = -det U V := by dsimp [det]; ring
  rw [h, dvd_neg]

end APBase496

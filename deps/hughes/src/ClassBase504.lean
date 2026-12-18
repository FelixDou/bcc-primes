import RootClassAlgebra479
import RootClassPartition479

namespace ClassBase504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma modulus_pos (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) : 0 < modulus Sp :=
  Finset.prod_pos (fun p hp => (h p hp).pos)

lemma classes_finite (Sp : Finset ℕ) (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p))
    (h : ∀ p ∈ Sp, p.Prime) : (classes Sp ν lam).Finite := by
  letI : NeZero (modulus Sp) := ⟨(modulus_pos Sp h).ne'⟩
  exact Set.toFinite _

lemma ell_congr (p : ℕ) (ν u c u' c' : ℤ)
    (hu : (u : ZMod p) = u') (hc : (c : ZMod p) = c') :
    ellP p ν u c = ellP p ν u' c' := by
  simp only [ellP, lineP, Int.cast_mul, hu, hc]

lemma reduce_int (S p : ℕ) [NeZero S] (hp : p ∣ S) (u : ℤ) :
    (((u : ZMod S).val : ℕ) : ZMod p) = (u : ZMod p) := by
  simpa only [ZMod.cast_eq_val] using
    (ZMod.cast_intCast (R := ZMod p) hp u)


lemma box_mem (A B : ℝ) (Q : Vec) : Q ∈ boxPts A B ↔
    Primitive Q ∧ InW A B ((Q.1 : ℝ), (Q.2 : ℝ)) := by
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, InW]
  tauto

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

lemma primitive_of_det (u c v d : ℤ) (h : u*d-c*v=1) : Primitive (u,v) := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  exact ⟨d,-c,by dsimp;linear_combination h⟩

lemma completion_unique (u c v d c' d' : ℤ) (hu : 0 < u)
    (hc : 0 ≤ c) (hcu : c < u) (hc' : 0 ≤ c') (hcu' : c' < u)
    (hd : u*d-c*v=1) (hd' : u*d'-c'*v=1) : c=c' ∧ d=d' := by
  have hv : v*(c-c')=u*(d-d') := by linear_combination hd'-hd
  have hz : u ∣ c-c' := by
    refine ⟨d*(c-c')-c*(d-d'), ?_⟩
    linear_combination -(c-c')*hd - c*hv
  obtain ⟨t,ht⟩ := hz
  have ht0 : t=0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hx : 0 ≤ u * (-1-t) := mul_nonneg hu.le (by omega)
      nlinarith
    · have hx : 0 ≤ u * (t-1) := mul_nonneg hu.le (by omega)
      nlinarith
  have he : c=c' := by simpa [ht0,sub_eq_zero] using ht
  refine ⟨he, ?_⟩
  apply mul_left_cancel₀ hu.ne'
  linear_combination hd-hd' + v*he

end ClassBase504

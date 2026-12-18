import RootPins
namespace RootGoodPinsProof
open Reg Count Dirty Engine EngineRoot

theorem dist_shift (x : ℝ) (n : ℤ) : dZ (x+n) = dZ x := by
  unfold dZ
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

theorem dist_mul_shift (m : ℤ) (x : ℝ) (n : ℤ) : dZ ((m:ℝ)*(x+n)) = dZ ((m:ℝ)*x) := by
  rw [show (m:ℝ)*(x+n) = (m:ℝ)*x + ((m*n:ℤ):ℝ) by push_cast; ring, dist_shift]

theorem test1_shift (X : Data) (k : Kern) (G : Finset (Site X)) (x : ℝ) (n : ℤ) :
    Test1r X k G (x+n) ↔ Test1r X k G x := by
  unfold Test1r
  have hh : ∀ a b : ℕ, dZ ((a:ℝ)*b*(x+n)) = dZ ((a:ℝ)*b*x) := by
    intro a b
    simpa only [Int.cast_mul, Int.cast_natCast] using dist_mul_shift ((a:ℤ)*b) x n
  simp only [hh]

theorem test2_shift (X : Data) (G : Finset (Site X)) (x : ℝ) (n : ℤ) :
    Test2r X G (x+n) ↔ Test2r X G x := by
  unfold Test2r
  have hh : ∀ (a b c : ℕ), dZ (((a:ℝ)-b)*c*(x+n)) = dZ (((a:ℝ)-b)*c*x) := by
    intro a b c
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
      dist_mul_shift (((a:ℤ)-b)*c) x n
  simp only [Int.cast_natCast, hh]

theorem good_fixed (X : Data) (k : Kern) (ν : ℤ) (P : Vec) (G : Finset (Site X))
    (c d : ℤ) (_hp : Primitive P) (hu : 0 < P.1) (h : P.1*d-P.2*c=1) :
    GoodA X k ν P G ↔ Test1r X k G (-(ν:ℝ)*c/P.1) ∧ Test2r X G (-(ν:ℝ)*c/P.1) := by
  constructor
  · rintro ⟨c',d',h',h1,h2⟩
    let n : ℤ := -(ν)*(d*c'-c*d')
    have hc : c'-c = P.1*(d*c'-c*d') := by
      linear_combination c * h' - c' * h
    have hu' : (P.1:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
    have hr : -(ν:ℝ)*c'/P.1 = -(ν:ℝ)*c/P.1+(n:ℝ) := by
      have hc' : (c':ℝ)-c = (P.1:ℝ)*((d:ℝ)*c'-c*d') := by exact_mod_cast hc
      dsimp [n]
      push_cast
      field_simp
      linear_combination -(ν:ℝ)*hc'
    rw [hr] at h1 h2
    exact ⟨(test1_shift X k G _ n).1 h1, (test2_shift X G _ n).1 h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨c,d,h,h1,h2⟩

theorem integer_root (ν u c v d : ℤ) (A B : ℝ) (z : Vec)
    (hA : A≠0) (hB : B≠0) (hu : u≠0) (h : u*d-v*c=1) :
    gEr ν A B ((u:ℝ)/A) ((v:ℝ)/B) ((c:ℝ)/u) z =
      (((gE ν u c v d z).1:ℝ), ((gE ν u c v d z).2:ℝ)) := by
  have huR : (u:ℝ) ≠ 0 := by exact_mod_cast hu
  have hR : (u:ℝ)*d-(v:ℝ)*c=1 := by exact_mod_cast h
  apply Prod.ext
  · simp only [gEr, gE, tau]
    push_cast
    field_simp
  · simp only [gEr, gE, tau]
    push_cast
    field_simp
    linear_combination (ν:ℝ)*(z.2:ℝ)*hR
end RootGoodPinsProof

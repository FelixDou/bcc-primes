import H613Lists
import H613Bump
namespace HeadV613
open Reg Count Dirty Engine EngineRoot Finset
variable {X : Data}
lemma ListPair.vb_pos (F : ListPair X) (i : Fin X.K) : 0 < Vb X i := by
  apply Finset.sum_pos
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    exact div_pos (by norm_num) hp0
  · exact ⟨(F.a i).val, (F.a i).property⟩
lemma ListPair.edge_pos (F : ListPair X) : 0 < edgeC X := by
  apply Finset.prod_pos
  intro i _
  exact inv_pos.mpr (mul_pos (F.vb_pos i) (by positivity))
lemma ListPair.C_pos (F : ListPair X) : 0 < C (setup X) := by
  apply Finset.prod_pos
  intro i _
  apply Real.sqrt_pos.mpr
  exact mul_pos (inv_pos.mpr (pow_pos (F.vb_pos i) _)) (by positivity)
lemma box_mem {A B : ℝ} {p q : ℤ} (hp : Primitive (p,q))
    (h1 : A ≤ (p : ℝ)) (h2 : (p : ℝ) ≤ 16*A)
    (h3 : B ≤ (q : ℝ)) (h4 : (q : ℝ) ≤ 2*B) : (p,q) ∈ boxPts A B := by
  classical
  simp only [boxPts, mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩,
    ⟨Int.ceil_le.mpr h3, Int.le_floor.mpr h4⟩⟩, hp⟩
lemma consecutive_primitive (p : ℤ) : Primitive (p,p+1) := by
  simp [Primitive, Int.gcd_add_self_right]
lemma raw_ne (k : Kern) (P Q : Vec) (d a b : ℕ)
    (hd : 0 < d) (hdet : det P Q = (d : ℤ)*((a : ℤ)-b))
    (h0 : 0 < k.d0) (hw : k.d0 ≤ (d : ℝ) ∧ (d : ℝ) < 2*k.d0)
    (ha : k.η ((a : ℝ)/k.Y) ≠ 0) (hb : k.η ((b : ℝ)/k.Y) ≠ 0)
    (hpsi : k.ψ1 (((b : ℝ)-a)/k.Y) ≠ 0) : PsiRawNu k 1 P Q d a b ≠ 0 := by
  have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hdiv : det P Q / (d : ℤ) = (a : ℤ)-b := by
    rw [hdet, Int.mul_ediv_cancel_left _ hdz]
  have hdvd : (d : ℤ) ∣ det P Q := by rw [hdet]; exact dvd_mul_right _ _
  have harg : -((((det P Q / d : ℤ) : ℝ) / k.Y) / (1 : ℝ)) =
      ((b : ℝ)-a)/k.Y := by
    rw [hdiv]
    push_cast
    ring
  simp only [PsiRawNu, hdiv, one_mul, ite_true, mul_one]
  apply Complex.ofReal_ne_zero.mpr
  rw [envNu, if_pos hdvd, if_pos hw, Int.cast_one, harg]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (div_ne_zero h0.ne' (by exact_mod_cast Nat.ne_of_gt hd)) one_ne_zero) ha) hb) hpsi
lemma ListPair.raw_ne (F : ListPair X) (k : Kern) {A B : ℝ} (s t : AState X A B)
    (hs : grpA s = F.left) (ht : grpA t = F.right)
    (hdet : det (posA s) (posA t) = (F.d : ℤ)*((F.ap : ℤ)-F.bp))
    (h0 : 0 < k.d0) (hw : k.d0 ≤ (F.d : ℝ) ∧ (F.d : ℝ) < 2*k.d0)
    (ha : k.η ((F.ap : ℝ)/k.Y) ≠ 0) (hb : k.η ((F.bp : ℝ)/k.Y) ≠ 0)
    (hpsi : k.ψ1 (((F.bp : ℝ)-F.ap)/k.Y) ≠ 0) : kNuRaw X k 1 A B s t ≠ 0 := by
  unfold kNuRaw
  rw [hs, ht, if_pos F.joined, F.products.1, F.products.2.1, F.products.2.2]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr F.edge_pos.ne')
    (HeadV613.raw_ne k _ _ _ _ _ F.d_pos hdet h0 hw ha hb hpsi)
lemma determinant_recipe (d a b h : ℤ) :
    det (d*b*(a*h-1),d*b*(a*h-1)+1) (d*a*(b*h-1),d*a*(b*h-1)+1) = d*(a-b) := by
  dsimp [det]
  ring
lemma coordinate_bounds (d a b h : ℤ) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hba : b < a) (hh : 2 ≤ h) :
    h ≤ d*a*(b*h-1) ∧ 0 < d*a*(b*h-1) ∧
    d*a*(b*h-1) ≤ d*b*(a*h-1) ∧ d*b*(a*h-1) ≤ 2*(d*a*(b*h-1)) := by
  have ha : 2 ≤ a := by omega
  have hbh : h-1 ≤ b*h-1 := by nlinarith
  have hbh1 : 1 ≤ b*h-1 := by omega
  have hda : 2 ≤ d*a := by nlinarith
  have hqa : d*a ≤ d*a*(b*h-1) := by nlinarith
  have hqh : h ≤ d*a*(b*h-1) := by nlinarith
  have hdiff : d*b*(a*h-1) = d*a*(b*h-1) + d*(a-b) := by ring
  have hdp : 0 ≤ d*(a-b) := by positivity
  have hdu : d*(a-b) ≤ d*a := by nlinarith
  rw [hdiff]
  exact ⟨hqh, by omega, by omega, by omega⟩
lemma ListPair.states (F : ListPair X) (h : ℤ) (hh : 2 ≤ h) (hba : F.bp < F.ap) :
    ∃ (A B : ℝ) (s t : AState X A B),
      grpA s = F.left ∧ grpA t = F.right ∧
      posA s = ((F.d : ℤ)*F.bp*(F.ap*h-1), (F.d : ℤ)*F.bp*(F.ap*h-1)+1) ∧
      posA t = ((F.d : ℤ)*F.ap*(F.bp*h-1), (F.d : ℤ)*F.ap*(F.bp*h-1)+1) ∧
      A = ((F.d : ℤ)*F.ap*(F.bp*h-1) : ℤ) ∧ B = A+1 := by
  classical
  let p : ℤ := (F.d : ℤ)*F.bp*(F.ap*h-1)
  let q : ℤ := (F.d : ℤ)*F.ap*(F.bp*h-1)
  obtain ⟨hhq,hq0,hqp,hpq⟩ := coordinate_bounds F.d F.ap F.bp h
    (by exact_mod_cast F.d_pos) (by exact_mod_cast F.bp_pos) (by exact_mod_cast hba) hh
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqpr : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hpqr : (p : ℝ) ≤ 2*q := by exact_mod_cast hpq
  have hpbox : (p,p+1) ∈ boxPts (q : ℝ) ((q : ℝ)+1) := by
    apply box_mem (consecutive_primitive p) hqpr (by linarith)
    · push_cast; linarith
    · push_cast; linarith
  have hqbox : (q,q+1) ∈ boxPts (q : ℝ) ((q : ℝ)+1) := by
    apply box_mem (consecutive_primitive q) le_rfl (by linarith)
    · push_cast; rfl
    · push_cast; linarith
  let s : AState X (q : ℝ) ((q : ℝ)+1) := ⟨(⟨(p,p+1),hpbox⟩, F.left), F.left_valid, by
    intro z hz
    have hdvd : (val z : ℤ) ∣ (F.d : ℤ)*F.bp := by exact_mod_cast F.left_dvd z hz
    exact dvd_mul_of_dvd_left hdvd _⟩
  let t : AState X (q : ℝ) ((q : ℝ)+1) := ⟨(⟨(q,q+1),hqbox⟩, F.right), F.right_valid, by
    intro z hz
    have hdvd : (val z : ℤ) ∣ (F.d : ℤ)*F.ap := by exact_mod_cast F.right_dvd z hz
    exact dvd_mul_of_dvd_left hdvd _⟩
  exact ⟨q, (q : ℝ)+1, s, t, rfl, rfl, rfl, rfl, rfl, rfl⟩
end HeadV613

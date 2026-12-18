import N579Kernel
namespace EndV579
open Reg Count Dirty Engine EngineRoot Finset
variable {X : Data}
noncomputable def allProd (X : Data) : ℤ := ∏ q : Site X, (val q : ℤ)
lemma allProd_pos (X : Data) : 0 < allProd X := by
  apply Finset.prod_pos
  intro q _
  exact_mod_cast (Finset.mem_filter.mp q.2.property).2.pos
lemma allProd_dvd (X : Data) (q : Site X) : (val q : ℤ) ∣ allProd X :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
lemma slope_primitive (p R : ℤ) : Primitive (p,R*p+1) := by
  simp [Primitive, Int.gcd_mul_left_add_right]
lemma slope_free (p : ℤ) (q : Site X) : ¬ (val q : ℤ) ∣ allProd X*p+1 := by
  intro h
  have hd : (val q : ℤ) ∣ allProd X*p := dvd_mul_of_dvd_left (allProd_dvd X q) p
  have hone : (val q : ℤ) ∣ 1 := by simpa using dvd_sub h hd
  have hnat : val q ∣ 1 := by exact_mod_cast hone
  have hp := (Finset.mem_filter.mp q.2.property).2
  exact hp.not_dvd_one hnat
lemma slope_det (d a b h R : ℤ) :
    det (d*b*(a*h-1),R*(d*b*(a*h-1))+1)
      (d*a*(b*h-1),R*(d*a*(b*h-1))+1) = d*(a-b) := by
  dsimp [det]
  ring

/-- The endpoint pair lies at the literal dyadic scale, with a slope divisible by every band prime. -/
lemma ListPair.endpoint_states (F : ListPair X) (h : ℤ) (hh : 2 ≤ h)
    (hba : F.bp < F.ap) (Y d0 : ℝ) (hY : 0 < Y) (hd0 : 0 < d0)
    (hYa : Y ≤ (F.ap : ℝ)) (hbY : (F.bp : ℝ) < 2*Y)
    (hdwin : d0 ≤ (F.d : ℝ) ∧ (F.d : ℝ) < 2*d0)
    (hmm : F.ap*h-1 ≤ 2*(F.bp*h-1)) :
    let M : ℝ := ((F.bp : ℤ)*h-1 : ℤ)
    let N : ℝ := (allProd X*((F.d : ℤ)*F.ap*(F.bp*h-1))+1 : ℤ)
    ∃ s t : AState X (d0*Y*M) N,
      grpA s = F.left ∧ grpA t = F.right ∧
      posA s = ((F.d : ℤ)*F.bp*(F.ap*h-1),allProd X*((F.d : ℤ)*F.bp*(F.ap*h-1))+1) ∧
      posA t = ((F.d : ℤ)*F.ap*(F.bp*h-1),allProd X*((F.d : ℤ)*F.ap*(F.bp*h-1))+1) := by
  classical
  dsimp only
  let m : ℤ := F.ap*h-1
  let r : ℤ := F.bp*h-1
  let p : ℤ := (F.d : ℤ)*F.bp*m
  let q : ℤ := (F.d : ℤ)*F.ap*r
  let R : ℤ := allProd X
  obtain ⟨_,hq0,hqp,hpq⟩ := coordinate_bounds F.d F.ap F.bp h
    (by exact_mod_cast F.d_pos) (by exact_mod_cast F.bp_pos) (by exact_mod_cast hba) hh
  have hr0 : (0 : ℝ) < r := by
    have : 0 < (F.bp : ℤ)*h-1 := by
      have : (1 : ℤ) ≤ F.bp := by exact_mod_cast F.bp_pos
      nlinarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by
    have : 0 ≤ (F.ap : ℤ)*h-1 := by
      have : (1 : ℤ) ≤ F.ap := by exact_mod_cast F.ap_pos
      nlinarith
    exact_mod_cast this
  have hR : (0 : ℝ) < R := by exact_mod_cast allProd_pos X
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp
  have hpq' : (p : ℝ) ≤ 2*q := by exact_mod_cast hpq
  have hpcast : (p : ℝ) = (F.d : ℝ)*F.bp*(m : ℝ) := by dsimp [p]; push_cast; rfl
  have hqcast : (q : ℝ) = (F.d : ℝ)*F.ap*(r : ℝ) := by dsimp [q]; push_cast; rfl
  have hA : 0 < d0*Y*(r : ℝ) := by positivity
  have hlo : d0*Y*(r : ℝ) ≤ q := by
    rw [hqcast]
    gcongr
    exact hdwin.1
  have hpu : (p : ℝ) ≤ 8*(d0*Y*(r : ℝ)) := by
    have hmm' : (m : ℝ) ≤ 2*(r : ℝ) := by exact_mod_cast hmm
    rw [hpcast]
    calc
      _ ≤ (2*d0)*(2*Y)*(2*(r : ℝ)) := by gcongr <;> linarith [hdwin.2]
      _ = _ := by ring
  have hpbox : (p,R*p+1) ∈ boxPts (d0*Y*(r : ℝ)) ((R*q+1 : ℤ) : ℝ) := by
    apply box_mem (slope_primitive p R) (hlo.trans hqp') (by linarith)
    · push_cast
      nlinarith
    · push_cast
      nlinarith [mul_le_mul_of_nonneg_left hpq' hR.le]
  have hqbox : (q,R*q+1) ∈ boxPts (d0*Y*(r : ℝ)) ((R*q+1 : ℤ) : ℝ) := by
    apply box_mem (slope_primitive q R) hlo (by linarith)
    · exact le_rfl
    · push_cast; nlinarith
  let s : AState X (d0*Y*(r : ℝ)) ((R*q+1 : ℤ) : ℝ) :=
    ⟨(⟨(p,R*p+1),hpbox⟩,F.left),F.left_valid,by
      intro z hz
      have hdvd : (val z : ℤ) ∣ (F.d : ℤ)*F.bp := by exact_mod_cast F.left_dvd z hz
      exact dvd_mul_of_dvd_left hdvd m⟩
  let t : AState X (d0*Y*(r : ℝ)) ((R*q+1 : ℤ) : ℝ) :=
    ⟨(⟨(q,R*q+1),hqbox⟩,F.right),F.right_valid,by
      intro z hz
      have hdvd : (val z : ℤ) ∣ (F.d : ℤ)*F.ap := by exact_mod_cast F.right_dvd z hz
      exact dvd_mul_of_dvd_left hdvd r⟩
  exact ⟨s,t,rfl,rfl,rfl,rfl⟩
end EndV579

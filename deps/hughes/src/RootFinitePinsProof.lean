import RootPins
namespace RootFinitePinsProof
open Reg Count Dirty Engine EngineRoot Matrix

 theorem boxsmall : boxPts (1/16) 1 = {(1,1),(1,2)} := by
  have hh : Finset.Icc (1:ℤ) 2 = {1,2} := by decide
  norm_num [boxPts,hh,Finset.filter_insert,Finset.filter_singleton,Primitive]
 theorem boxzeroA : boxPts 0 1 = {(0,1)} := by
  have hh : Finset.Icc (1:ℤ) 2 = {1,2} := by decide
  norm_num [boxPts,hh,Finset.filter_insert,Finset.filter_singleton,Primitive]
 theorem boxzeroB : boxPts (1/16) 0 = {(1,0)} := by
  norm_num [boxPts,Primitive]
 theorem boxzero : boxPts 0 0 = ∅ := by
  norm_num [boxPts,Primitive]
 theorem boxfraction : boxPts (1/10) (3/4) = {(1,1)} := by
  norm_num [boxPts,Primitive]
 theorem boxtiny : boxPts (1/100) 1 = ∅ := by
  norm_num [boxPts,Primitive]
 theorem boxneg (A B : ℝ) (h : A<0 ∨ B<0) : boxPts A B = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hz,-⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  obtain ⟨ha1,ha2⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1,hb2⟩ := Finset.mem_Icc.mp hb
  have ha1' : A ≤ (z.1:ℝ) := Int.ceil_le.mp ha1
  have ha2' : (z.1:ℝ) ≤ 16*A := Int.le_floor.mp ha2
  have hb1' : B ≤ (z.2:ℝ) := Int.ceil_le.mp hb1
  have hb2' : (z.2:ℝ) ≤ 2*B := Int.le_floor.mp hb2
  rcases h with h|h <;> linarith

 theorem zsmall : Zset 1 1 1 1 1 1 0 = {(1,-1),(1,0)} := by
  classical
  ext z
  constructor
  · intro h
    have hm := (Finset.mem_filter.mp h).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_Icc] at ha hb
    norm_num at ha hb
    rcases z with ⟨a,b⟩
    dsimp at ha hb
    rcases ha with ⟨ha1,ha2⟩
    rcases hb with ⟨hb1,hb2⟩
    interval_cases a <;> interval_cases b <;>
      norm_num [Zset,gEr,tau,Cnu,Primitive] at *
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> norm_num [Zset,gEr,tau,Cnu,Primitive]

 theorem zzeroA : Zset 1 0 1 1 1 1 0 = {(1,-1),(1,0),(1,1)} := by
  classical
  ext z
  constructor
  · intro h
    have hm := (Finset.mem_filter.mp h).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_Icc] at ha hb
    norm_num at ha hb
    rcases z with ⟨a,b⟩
    dsimp at ha hb
    rcases ha with ⟨ha1,ha2⟩
    rcases hb with ⟨hb1,hb2⟩
    interval_cases a <;> interval_cases b <;>
      norm_num [Zset,gEr,tau,Cnu,Primitive] at *
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> norm_num [Zset,gEr,tau,Cnu,Primitive]

 theorem zsmallT (ν : ℤ) (A B T s t0 r : ℝ) (h : T<1) : Zset ν A B T s t0 r = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ hz
  obtain ⟨hm,hc,-⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
  rw [Finset.mem_Icc] at ha hb
  have hf : ⌊T⌋ < (1:ℤ) := Int.floor_lt.mpr (by simpa using h)
  have ha0 : a=0 := by omega
  have hb0 : b=0 := by omega
  subst a; subst b
  norm_num [Cnu,Primitive] at hc

 theorem grootzero (ν : ℤ) (A B s t0 r : ℝ) (z : Vec) (h : A*s=0) :
    gEr ν A B s t0 r z = (0,B*t0*tau ((ν:ℝ)*r) z) := by simp [gEr,h]
 theorem zzeros (ν : ℤ) (A B T s t0 r : ℝ) (hA : 0<A) (h : A*s=0) :
    Zset ν A B T s t0 r = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh := (Finset.mem_filter.mp hz).2.2.1
  simp only [gEr,h,zero_mul] at hh
  linarith

 theorem vol : MeasureTheory.volume rootBox = 15 := by
  change (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume))
    (Set.Icc (1:ℝ) 16 ×ˢ Set.Icc (1:ℝ) 2 ×ˢ Set.Ico (0:ℝ) 1) = 15
  rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod]
  norm_num [Real.volume_Icc,Real.volume_Ico]

 theorem zeroMoment (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) :
    momentA X k L A0 ν A B 0 = ((C (setup X)^2:ℝ):ℂ)*Fintype.card (AState X A B) := by
  classical
  simp [momentA]
end RootFinitePinsProof

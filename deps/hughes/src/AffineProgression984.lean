import TypeIPieces972
noncomputable section
open Classical Finset CofTypeI959
namespace CofAffine984

theorem main : AffineProgression := by
  intro F fa y ν l h hfa hy hlo
  have hfaI : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
  have hyI : (1 : ℤ) ≤ y := by exact_mod_cast hy
  have hfaP : (0 : ℤ) < fa := by omega
  have hloC : (((fa : ℤ)*(l+1)+ν).toNat : ℤ) = (fa : ℤ)*(l+1)+ν := Int.toNat_of_nonneg (by omega)
  by_cases hhl : h ≤ l
  · have hupper : (fa : ℤ)*h+ν < (fa : ℤ)*(l+1)+ν := by
      have hhI : (h : ℤ) ≤ l := by exact_mod_cast hhl
      nlinarith
    have hnat : ((fa : ℤ)*h+ν).toNat < ((fa : ℤ)*(l+1)+ν).toNat := by
      by_cases hUp : 0 ≤ (fa : ℤ)*h+ν
      · have hc := Int.toNat_of_nonneg hUp; omega
      · have hc : ((fa : ℤ)*h+ν).toNat = 0 := by omega
        omega
    have hs : Ioc l h = ∅ := by ext n; simp; omega
    have ht : Icc (((fa : ℤ)*(l+1)+ν).toNat) (((fa : ℤ)*h+ν).toNat) = ∅ := by ext n; simp; omega
    simp [hs,ht]
  have hlh : (l : ℤ)+1 ≤ h := by exact_mod_cast (by omega : l+1 ≤ h)
  have hupperP : 1 ≤ (fa : ℤ)*h+ν := by nlinarith
  have hhiC : (((fa : ℤ)*h+ν).toNat : ℤ) = (fa : ℤ)*h+ν := Int.toNat_of_nonneg (by omega)
  have hval : ∀ n ∈ (Ioc l h).filter (fun n => y ∣ n), 1 ≤ (fa : ℤ)*n+ν := by
    intro n hn
    have hnl : (l : ℤ)+1 ≤ n := by exact_mod_cast (by have hh := (mem_Ioc.mp (mem_filter.mp hn).1).1; omega : l+1 ≤ n)
    nlinarith
  have hcast : ∀ n ∈ (Ioc l h).filter (fun n => y ∣ n),
      (((fa : ℤ)*n+ν).toNat : ℤ) = (fa : ℤ)*n+ν := by
    intro n hn
    exact Int.toNat_of_nonneg (by have hh := hval n hn; omega)
  apply sum_bij (fun (n : ℕ) _ => ((fa : ℤ)*n+ν).toNat)
  · intro n hn
    obtain ⟨hnI,hnd⟩ := mem_filter.mp hn
    have hnl : (l : ℤ)+1 ≤ n := by exact_mod_cast (by have hh := (mem_Ioc.mp hnI).1; omega : l+1 ≤ n)
    have hnh : (n : ℤ) ≤ h := by exact_mod_cast (mem_Ioc.mp hnI).2
    refine mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Int.toNat_le_toNat (by nlinarith), Int.toNat_le_toNat (by nlinarith)⟩, ?_⟩
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨k,hk⟩ := hnd
    refine ⟨-(k : ℤ), ?_⟩
    rw [hcast n hn,hk]
    push_cast
    ring
  · intro n hn m hm heq
    have hh := congrArg (fun z : ℕ => (z : ℤ)) heq
    rw [hcast n hn,hcast m hm] at hh
    have hp : (fa : ℤ)*(n : ℤ) = (fa : ℤ)*(m : ℤ) := by linarith
    have he : (n : ℤ) = m := mul_left_cancel₀ (by omega : (fa : ℤ) ≠ 0) hp
    exact_mod_cast he
  · intro N hN
    obtain ⟨hNi,hNc⟩ := mem_filter.mp hN
    have hNl : (((fa : ℤ)*(l+1)+ν).toNat : ℤ) ≤ N := by exact_mod_cast (mem_Icc.mp hNi).1
    have hNu : (N : ℤ) ≤ (((fa : ℤ)*h+ν).toNat : ℤ) := by exact_mod_cast (mem_Icc.mp hNi).2
    rw [hloC] at hNl
    rw [hhiC] at hNu
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hNc
    have hmP : (0 : ℤ) < (fa*y : ℕ) := by positivity
    have hnneg : ν-(N : ℤ) < 0 := by nlinarith
    have hk0 : 0 ≤ -k := by nlinarith
    let n : ℕ := y*(-k).toNat
    have hkC : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hk0
    have hnC : (n : ℤ) = (y : ℤ)*(-k) := by dsimp [n]; push_cast; rw [hkC]
    have hnEq : (fa : ℤ)*n+ν = N := by
      rw [hnC]
      push_cast at hk
      linear_combination hk
    have hnloI : (l : ℤ)+1 ≤ n := le_of_mul_le_mul_left (by linarith) hfaP
    have hnhiI : (n : ℤ) ≤ h := le_of_mul_le_mul_left (by linarith) hfaP
    have hnlo : l+1 ≤ n := by exact_mod_cast hnloI
    have hnhi : n ≤ h := by exact_mod_cast hnhiI
    refine ⟨n,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hnhi⟩,dvd_mul_right _ _⟩,?_⟩
    simpa only [Int.toNat_natCast] using congrArg Int.toNat hnEq
  · intro n hn
    rfl

end CofAffine984

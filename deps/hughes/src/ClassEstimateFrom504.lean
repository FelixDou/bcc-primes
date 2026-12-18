import RootClassEstimate479
import RootClassAlgebra479
import RootClassPartition479
import RootcountC
namespace ClassEstimateFrom504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma card_bound (Sp : Finset ℕ) : (∏ p ∈ Sp,p*(p-1)) ≤ (modulus Sp)^2 := by
  calc
    _ ≤ ∏ p ∈ Sp,p^2 := Finset.prod_le_prod (fun p _ => by
      simpa [sq] using Nat.mul_le_mul_left p (Nat.sub_le p 1))
    _ = (modulus Sp)^2 := by rw [modulus,Finset.prod_pow]

 theorem estimate (h64 : RootDecomp479.ClassAlgebra) (h65 : RootDecomp479.ClassPartition)
    (hC : Rootcount.C) : RootDecomp479.ClassEstimate := by
  obtain ⟨C,hC⟩ := hC
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro A B ν Sp lam a1 b1 a2 b2 a3 b3 I1 I2 I3 hA hB hp
    ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3 hIo1 hIc1 hIo2 hIc2 hIo3 hIc3 hI3
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := by linarith
  have hI1 : I1 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨ha1.trans (hIc1 hx).1,(hIc1 hx).2.trans hb1⟩
  have hI2 : I2 ⊆ Set.Icc 1 2 := fun x hx =>
    ⟨ha2.trans (hIc2 hx).1,(hIc2 hx).2.trans hb2⟩
  obtain ⟨hsq,hfinite,hcard,hdensity⟩ := h64 ν Sp lam hp
  obtain ⟨hc,hpartition⟩ := h65 A B ν Sp lam I1 I2 I3 hAp hBp hp hI1 hI2 hI3
  letI : Fintype (classes Sp ν lam) := hc.fintype
  let G := hc.toFinset
  let D : ℝ := Nat.card (SpecialLinearGroup (Fin 2) (ZMod (modulus Sp)))
  let M : ℝ := A*B*(b1-a1)*(b2-a2)*(b3-a3)/(Real.pi^2/6)
  let E : ℝ := max C 0*A*B*(modulus Sp : ℝ)^2*(min A B)^(-(1/100 : ℝ))
  have hG : (G.card : ℝ) = Nat.card (classes Sp ν lam) := by
    have hn : G.card = Nat.card (classes Sp ν lam) := by
      rw [Nat.card_eq_fintype_card]
      exact Set.toFinset_card (classes Sp ν lam)
    exact_mod_cast hn
  have hsum : (lineCount A B ν Sp lam I1 I2 I3 : ℝ) =
      ∑ g ∈ G,(Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ) := by
    exact_mod_cast hpartition
  have hlocal (g : SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) :
      |(Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ)-M/D| ≤ E := by
    have h := (hC A B hA hB (modulus Sp) hsq g a1 b1 a2 b2 a3 b3
      ha1 hab1 hb1 ha2 hab2 (by linarith) ha3 hab3 hb3 I1 I2 I3
      hIo1 hIc1 hIo2 hIc2 hIo3 hIc3 hI3).2
    have hmain : A*B*(b1-a1)*(b2-a2)*(b3-a3)/
        (Real.pi^2/6*(Nat.card (SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) : ℝ)) = M/D := by
      dsimp [M,D]
      rw [div_mul_eq_div_div]
    rw [hmain] at h
    apply h.trans
    dsimp [E]
    gcongr
    exact le_max_left C 0
  have hGc : (G.card : ℝ) ≤ (modulus Sp : ℝ)^2 := by
    rw [hG,hcard]
    exact_mod_cast card_bound Sp
  have hE : 0 ≤ E := by
    dsimp [E]
    positivity
  change |(lineCount A B ν Sp lam I1 I2 I3 : ℝ)-M*_| ≤ _
  calc
    _ = |∑ g ∈ G,((Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ)-M/D)| := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,hsum]
      congr 1
      rw [nsmul_eq_mul,hG]
      dsimp [D] at hdensity ⊢
      rw [← hdensity]
      ring
    _ ≤ ∑ g ∈ G,|(Nat.card (RootSet A B (modulus Sp) g I1 I2 I3) : ℝ)-M/D| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ G,E := Finset.sum_le_sum (fun g _ => hlocal g)
    _ = (G.card : ℝ)*E := by simp
    _ ≤ (modulus Sp : ℝ)^2*E := mul_le_mul_of_nonneg_right hGc hE
    _ = _ := by dsimp [E];ring
end ClassEstimateFrom504

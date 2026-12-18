import F993ClassErrorTools
noncomputable section
open Classical Finset Dirty EngineEnd CofTypeI959
namespace F993ClassSplit

theorem coprime_supported {a B u : ℕ} (hc : Nat.Coprime a B) (hu : supportedOn B u) : Nat.Coprime a u := by
  by_contra hn
  obtain ⟨p,hp,hpa,hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hu0 : u ≠ 0 := by have hh := hu.1; omega
  have hpB := hu.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpu,hu0⟩)
  have hd := Nat.dvd_gcd hpa hpB
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

theorem main : ClassSplit := by
  intro hRes X ξ γ g x κ fa B u Q lo hi ν hfa hB hfaB hu hcop
  let m := fa*u
  have hm1 : 1 ≤ m := by dsimp [m]; have hh := hu.1; nlinarith
  have cp : ∀ a : ℕ, Nat.Coprime a B → Nat.Coprime a m := by
    intro a ha
    exact (Nat.Coprime.of_dvd_right hfaB ha).mul_right (coprime_supported ha hu)
  have hcopm : ∀ a : Tup X, Nat.Coprime (TypeI.av a) m := fun a => cp _ (hcop a)
  have ht : (TypeI.tau 4 u : ℂ) ≠ 0 := by
    exact_mod_cast (F993ClassError.tau_four_pos u hu.1).ne'
  have hweight : ∀ z ∈ Icc 1 Q,
      (TypeI.tau 4 u : ℂ)*normW x κ g B u z =
        if Nat.Coprime z B then W x κ g (u*z) else 0 := by
    intro z hz
    have hz1 := (mem_Icc.mp hz).1
    unfold normW
    by_cases hc : Nat.Coprime z B
    · simp [hz1,ht,div_eq_mul_inv,mul_comm,mul_left_comm]
    · simp [hz1,hc]
  symm
  calc
    _ = ∑ z ∈ Icc 1 Q, ((TypeI.tau 4 u : ℂ)*normW x κ g B u z)*
        ∑ c ∈ (range m).filter (fun c => Nat.Coprime c m),
          ∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (z : ℤ)]),
            TypeI.Fb X (classXi m c ξ) (classGamma m c ν γ) N := by
      unfold TypeI.TLeft
      rw [mul_sum]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro z hz
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro N hN
      ring
    _ = ∑ z ∈ Icc 1 Q, ((TypeI.tau 4 u : ℂ)*normW x κ g B u z)*
        ∑ N ∈ (Icc lo hi).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (z : ℤ)]),
          if (N : ℤ) ≡ ν [ZMOD (m : ℤ)] then TypeI.Fb X ξ γ N else 0 := by
      apply sum_congr rfl
      intro z hz
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro N hN
      exact hRes X ξ γ m N ν hm1 hcopm
    _ = _ := by
      conv_rhs => rw [sum_filter]
      apply sum_congr rfl
      intro z hz
      rw [hweight z hz]
      by_cases hc : Nat.Coprime z B
      · rw [ite_eq_left hc,ite_eq_left hc]
        congr 1
        rw [sum_filter,sum_filter]
        apply sum_congr rfl
        intro N hN
        have hzm := cp z hc
        have hzmi : (z : ℤ).natAbs.Coprime (m : ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hzm
        have hmz : ((N : ℤ) ≡ ν [ZMOD (z : ℤ)] ∧ (N : ℤ) ≡ ν [ZMOD (m : ℤ)]) ↔
            (N : ℤ) ≡ ν [ZMOD ((fa*u*z : ℕ) : ℤ)] := by
          simpa only [Nat.cast_mul,mul_comm,m] using
            (Int.modEq_and_modEq_iff_modEq_mul (a := (N : ℤ)) (b := ν) (m := (z : ℤ)) (n := (m : ℤ)) hzmi)
        simp only [← hmz]
        by_cases hzN : (N : ℤ) ≡ ν [ZMOD (z : ℤ)] <;>
          by_cases hmN : (N : ℤ) ≡ ν [ZMOD (m : ℤ)] <;> simp [hzN,hmN]
      · simp [hc]

end F993ClassSplit

import F993MeanEuler
noncomputable section
open Classical Finset Real
namespace F993Mean

theorem divisor_phi_sum (M : ℕ) :
    (∑ n ∈ Icc 1 M, (n.divisors.card : ℝ)/(n.totient : ℝ)) ≤
      (∑ n ∈ Icc 1 M, rho n)^2 := by
  let S := (Icc 1 M).sigma Nat.divisors
  let P := (Icc 1 M) ×ˢ (Icc 1 M)
  let e : ((n : ℕ) × ℕ) → ℕ × ℕ := fun p => (p.2,p.1/p.2)
  have hi : Set.InjOn e S := by
    intro p hp q hq heq
    have hpdiv := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
    have hqdiv := (Nat.mem_divisors.mp (mem_sigma.mp hq).2).1
    have hd : p.2 = q.2 := congrArg Prod.fst heq
    have he : p.1/p.2 = q.1/q.2 := congrArg Prod.snd heq
    have hn : p.1 = q.1 := by
      calc
        p.1 = p.2*(p.1/p.2) := (Nat.mul_div_cancel' hpdiv).symm
        _ = q.2*(q.1/q.2) := by rw [he,hd]
        _ = q.1 := Nat.mul_div_cancel' hqdiv
    exact Sigma.ext hn (heq_of_eq hd)
  have hmap : S.image e ⊆ P := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    change (p.2,p.1/p.2) ∈ (Icc 1 M) ×ˢ (Icc 1 M)
    obtain ⟨hnI,hd⟩ := mem_sigma.mp hp
    have hnpos : 0 < p.1 := by have := (mem_Icc.mp hnI).1; omega
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdle := Nat.le_of_dvd hnpos (Nat.mem_divisors.mp hd).1
    have hepos := Nat.div_pos hdle hdpos
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hdle.trans (mem_Icc.mp hnI).2⟩,
      mem_Icc.mpr ⟨by omega,(Nat.div_le_self _ _).trans (mem_Icc.mp hnI).2⟩⟩
  have hweight (p : (n : ℕ) × ℕ) (hp : p ∈ S) :
      rho p.1 ≤ rho (e p).1 * rho (e p).2 := by
    obtain ⟨hnI,hd⟩ := mem_sigma.mp hp
    have hnpos : 0 < p.1 := by have := (mem_Icc.mp hnI).1; omega
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdle := Nat.le_of_dvd hnpos (Nat.mem_divisors.mp hd).1
    have hepos := Nat.div_pos hdle hdpos
    have hdphi : (0 : ℝ) < p.2.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
    have hephi : (0 : ℝ) < (p.1/p.2).totient := by exact_mod_cast Nat.totient_pos.mpr hepos
    have hphi : (p.2.totient : ℝ)*(p.1/p.2).totient ≤ (p.1.totient : ℝ) := by
      have h := Nat.totient_super_multiplicative p.2 (p.1/p.2)
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at h
      exact_mod_cast h
    have h := one_div_le_one_div_of_le (mul_pos hdphi hephi) hphi
    simpa only [rho, e, one_div, mul_inv_rev, mul_comm] using h
  calc
    _ = ∑ p ∈ S, rho p.1 := by
      dsimp [S]
      rw [sum_sigma]
      apply sum_congr rfl
      intro n hn
      simp [rho, div_eq_mul_inv]
    _ ≤ ∑ q ∈ P, rho q.1*rho q.2 :=
      sum_le_sum_of_injOn e hi hmap hweight (fun q hq hn => by unfold rho; positivity)
    _ = (∑ n ∈ Icc 1 M, rho n)^2 := by
      dsimp [P]
      rw [Finset.sum_product' (Icc 1 M) (Icc 1 M) (fun d e => rho d*rho e),
        ← Finset.sum_mul_sum (Icc 1 M) (Icc 1 M) rho rho, pow_two]

end F993Mean

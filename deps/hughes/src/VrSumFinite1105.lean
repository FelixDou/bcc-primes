import Cof2VrB

namespace VrSumFinite1105

open Finset Cof2Plan Dirty EngineEnd

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem finite_mt_bound (hcount : Cof2VrB.CondCount)
    (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x R w H K u v M : ℝ)
    (lam W W' : ℕ → ℝ)
    (hR : 1 ≤ R) (hw : 0 < w) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hM : 0 ≤ M)
    (hlam : ∀ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)), |lam n| ≤ H)
    (hF : ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
      ‖TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ *
        (∏ p ∈ (((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors, (1 + 3 / (p : ℝ))) ≤ M)
    (hFT : ∑ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
      ‖TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ *
        (∏ p ∈ (((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors, (1 + 3 / (p : ℝ))) *
        (∑ p ∈ ((((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors).filter
          (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)) ≤ M / w)
    (hpt : ∀ j ∈ range ⌊R⌋₊, ∀ n ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)),
      ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (((fa : ℤ) * (n : ℤ) + ν).toNat) -
        TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) (j + 1) (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
      K * (u + (((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)) *
        (∏ p ∈ (((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors, (1 + 3 / (p : ℝ))) *
        (v + ∑ p ∈ ((((fa : ℤ) * (n : ℤ) + ν).toNat).primeFactors).filter
          (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))) :
    ‖MT X ξ γ fa ν x lam W R - MT X ξ γ fa ν x lam W' R‖ ≤
      H * K * M * (u * R ^ 2 + (v + 1 / w) * (R * (1 + Real.log R))) := by
  classical
  let s := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => Nat.Coprime n (M0 fa ν))
  let N : ℕ → ℕ := fun n => ((fa : ℤ) * (n : ℤ) + ν).toNat
  let F : ℕ → ℂ := fun n => TypeI.Fb X (sig ξ) γ (N n)
  let g : ℕ → ℝ := fun n => ∏ p ∈ (N n).primeFactors, (1 + 3 / (p : ℝ))
  let T : ℕ → ℝ := fun n => ∑ p ∈ (N n).primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)
  let b : ℕ → ℝ := fun j => ((j + 1).divisors.card : ℝ) / ((j + 1).totient : ℝ)
  let delta : ℕ → ℕ → ℂ := fun j n =>
    TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (N n) -
      TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) (j + 1) (N n)
  have hg : ∀ n, 1 ≤ g n := by
    intro n
    apply one_le_prod₀
    intro p hp
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hdiv : (0 : ℝ) ≤ 3 / (p : ℝ) := div_nonneg (by norm_num) hp0
    linarith
  have hF0 : ∑ n ∈ s, ‖F n‖ ≤ M := by
    apply le_trans (sum_le_sum (fun n hn => ?_)) hF
    exact le_mul_of_one_le_right (norm_nonneg _) (hg n)
  have hb0 : ∀ j, 0 ≤ b j := by intro j; dsimp [b]; positivity
  have hinner : ∀ j ∈ range ⌊R⌋₊, ∀ ψ : DirichletCharacter ℂ (j + 1),
      ‖∑ n ∈ s, ((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1)) * delta j n‖ ≤
        H * K * M * (u + b j * (v + 1 / w)) := by
    intro j hj ψ
    calc
      _ ≤ ∑ n ∈ s, ‖((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1)) * delta j n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ s, H * ‖F n‖ * (K * (u + b j * g n * (v + T n))) := by
        apply sum_le_sum
        intro n hn
        have hcoef : ‖((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1))‖ ≤ H * ‖F n‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc
            _ ≤ H * ‖F n‖ * 1 := by gcongr; exact hlam n hn; exact ψ.norm_le_one _
            _ = H * ‖F n‖ := mul_one _
        rw [norm_mul]
        exact mul_le_mul hcoef (hpt j hj n hn) (norm_nonneg _) (mul_nonneg hH (norm_nonneg _))
      _ = (H * K * u) * (∑ n ∈ s, ‖F n‖) +
          (H * K * b j * v) * (∑ n ∈ s, ‖F n‖ * g n) +
          (H * K * b j) * (∑ n ∈ s, ‖F n‖ * g n * T n) := by
        calc
          _ = ∑ n ∈ s, ((H * K * u) * ‖F n‖ +
              (H * K * b j * v) * (‖F n‖ * g n) + (H * K * b j) * (‖F n‖ * g n * T n)) := by
            apply sum_congr rfl
            intro n hn
            ring
          _ = _ := by simp only [sum_add_distrib, ← mul_sum]
      _ ≤ (H * K * u) * M + (H * K * b j * v) * M + (H * K * b j) * (M / w) := by
        gcongr
      _ = H * K * M * (u + b j * (v + 1 / w)) := by ring
  have hdiff : MT X ξ γ fa ν x lam W R - MT X ξ γ fa ν x lam W' R =
      ∑ j ∈ range ⌊R⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
          (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
            ∑ n ∈ s, ((lam n : ℝ) : ℂ) * F n * ψ ((N n : ℕ) : ZMod (j + 1)) * delta j n := by
    simp only [MT, s, F, N, delta, mul_sub, sum_sub_distrib]
  rw [hdiff]
  calc
    _ ≤ ∑ j ∈ range ⌊R⌋₊,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
          H * K * M * (u + b j * (v + 1 / w)) := by
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro j hj
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro ψ hψ
      rw [norm_mul, show ‖(starRingEnd ℂ) (ψ (ν : ZMod (j + 1)))‖ =
        ‖ψ (ν : ZMod (j + 1))‖ from Complex.norm_conj _]
      calc
        _ ≤ 1 * (H * K * M * (u + b j * (v + 1 / w))) :=
          mul_le_mul (ψ.norm_le_one _) (hinner j hj ψ) (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    _ = H * K * M * (u * (∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ)) +
        (v + 1 / w) * (∑ j ∈ range ⌊R⌋₊,
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ) * b j)) := by
      simp only [sum_const, nsmul_eq_mul]
      let count : ℕ → ℝ := fun j =>
        ((((univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive)).card : ℕ) : ℝ)
      change (∑ j ∈ range ⌊R⌋₊, count j * (H * K * M * (u + b j * (v + 1 / w)))) =
        H * K * M * (u * (∑ j ∈ range ⌊R⌋₊, count j) +
          (v + 1 / w) * (∑ j ∈ range ⌊R⌋₊, count j * b j))
      calc
        _ = ∑ j ∈ range ⌊R⌋₊, ((H * K * M * u) * count j +
            (H * K * M * (v + 1 / w)) * (count j * b j)) := by
          apply sum_congr rfl
          intro j hj
          ring
        _ = _ := by simp only [sum_add_distrib, ← mul_sum]; ring
    _ ≤ H * K * M * (u * R ^ 2 + (v + 1 / w) * (R * (1 + Real.log R))) := by
      have hc := hcount R hR
      gcongr
      · exact hc.1
      · exact hc.2

end VrSumFinite1105

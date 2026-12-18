import HeadPlan602

/-!
# Prim (the paper line 947) from PrimCore, proof of the frozen `EngineHeadPlan.Prim`

Fresh namespace `Prim635`; the frozen file `HeadPlan602` is imported by name and nothing it defines is
restated. The frozen `EngineHeadPlan.PrimCore` is a hypothesis of the theorem (`pg lean --uses`).

Route. Apply `PrimCore` with `Z = exp(L^(1-κ))`, `L = log x`, and the same `T0`.
Constants, chosen before all varying data: `B = (|T0| + 3)|ν| > 0`, `δ = 1 - κ - θ > 0`,
`C = cθ + |log B| + 1 > 0`, `L0 = C^(1/δ) + 1`, `x0 = exp L0`.
For `x ≥ x0`, `L ≥ L0 ≥ 1`, so `L^δ > C` and `L^θ ≥ 1`; hence
`L^(1-κ) = L^θ L^δ > C L^θ ≥ cθ L^θ + log B`, so `Z > B exp(cθ L^θ) ≥ B Y` (`log Y ≤ cθ L^θ`).
* `0 < Y` from `1 ≤ Y` (the `BHyp` conjunct of `RootHyp`).
* `aval a ≠ aval b`: equal coprime products would be `1`, but `K = K0 ≥ 1` and every band element is
 prime.
* `ψ1 = ψ` vanishes beyond `T0`; `β` is `Z`-sifted by hypothesis.
* `T0 |ν| Y ≤ B Y < Z`.
* `η = 0` off `[1,4]`, so `η(a/Y) η(b/Y) ≠ 0` gives `Y ≤ a, b ≤ 4Y`, `|ν(a-b)| ≤ 3|ν|Y ≤ B Y < Z`.
-/

namespace Prim635

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead

/-- The scalar comparison: for `L ≥ C^(δ⁻¹) + 1`, `L^(θ+δ) > cθ L^θ + log B`. -/
theorem scalar_bound (θ δ cθ B L : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hcθ : 0 < cθ)
    (hL : (cθ + |Real.log B| + 1) ^ δ⁻¹ + 1 ≤ L) :
    cθ * L ^ θ + Real.log B < L ^ (θ + δ) := by
  set C : ℝ := cθ + |Real.log B| + 1 with hC
  have hC0 : 0 < C := by
    have := abs_nonneg (Real.log B)
    linarith
  have hR0 : 0 ≤ C ^ δ⁻¹ := Real.rpow_nonneg hC0.le _
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLδ : C < L ^ δ := by
    have h1 : (C ^ δ⁻¹) ^ δ < L ^ δ := Real.rpow_lt_rpow hR0 (by linarith) hδ
    rwa [Real.rpow_inv_rpow hC0.le hδ.ne'] at h1
  have hLθ : 1 ≤ L ^ θ := Real.one_le_rpow hL1 hθ.le
  rw [Real.rpow_add hL0]
  have h2 : L ^ θ * C < L ^ θ * L ^ δ := mul_lt_mul_of_pos_left hLδ (by linarith)
  have h3 : |Real.log B| + 1 ≤ (|Real.log B| + 1) * L ^ θ := by
    have h4 : 0 ≤ |Real.log B| + 1 := by
      have := abs_nonneg (Real.log B)
      linarith
    nlinarith
  have h5 : Real.log B ≤ |Real.log B| := le_abs_self _
  have h6 : L ^ θ * C = cθ * L ^ θ + (|Real.log B| + 1) * L ^ θ := by
    rw [hC]
    ring
  linarith

/-- From the scalar comparison: `B Y < exp(L^(θ+δ))` when `log Y ≤ cθ L^θ`, `0 < Y`, `0 < B`. -/
theorem exp_bound (θ δ cθ B L Y : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) (hcθ : 0 < cθ) (hB : 0 < B)
    (hY : 0 < Y) (hlogY : Real.log Y ≤ cθ * L ^ θ)
    (hL : (cθ + |Real.log B| + 1) ^ δ⁻¹ + 1 ≤ L) :
    B * Y < Real.exp (L ^ (θ + δ)) := by
  have h1 := scalar_bound θ δ cθ B L hθ hδ hcθ hL
  have h2 : Real.exp (cθ * L ^ θ + Real.log B) < Real.exp (L ^ (θ + δ)) := Real.exp_lt_exp.mpr h1
  rw [Real.exp_add, Real.exp_log hB] at h2
  have h3 : Y ≤ Real.exp (cθ * L ^ θ) := by
    rw [← Real.exp_log hY]
    exact Real.exp_le_exp.mpr hlogY
  have h4 : B * Y ≤ B * Real.exp (cθ * L ^ θ) := mul_le_mul_of_nonneg_left h3 hB.le
  have h5 : B * Real.exp (cθ * L ^ θ) = Real.exp (cθ * L ^ θ) * B := by ring
  linarith

/-- A product of one prime from each of at least one band is not `1`. -/
theorem aval_ne_one (X : Data) (hK : 0 < X.K) (a : Tup X) : aval a ≠ 1 := by
  intro h1
  let i0 : Fin X.K := ⟨0, hK⟩
  have hmem : (a i0).1 ∈ P X i0 := (a i0).2
  have hp : (a i0).1.Prime := (Finset.mem_filter.mp hmem).2
  have hd : (a i0).1 ∣ aval a := Finset.dvd_prod_of_mem (fun i => (a i).1) (Finset.mem_univ i0)
  rw [h1] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

/-- `η` vanishes off `[1,4]`, so `η(n/Y) ≠ 0` gives `Y ≤ n ≤ 4Y`. -/
theorem supp_bounds (η : ℝ → ℝ) (Y n : ℝ) (hY : 0 < Y)
    (hη : ∀ x, (x < 1 ∨ 4 < x) → η x = 0) (hn : η (n / Y) ≠ 0) :
    Y ≤ n ∧ n ≤ 4 * Y := by
  have h1 : 1 ≤ n / Y := by
    by_contra h
    exact hn (hη _ (Or.inl (not_le.mp h)))
  have h2 : n / Y ≤ 4 := by
    by_contra h
    exact hn (hη _ (Or.inr (not_le.mp h)))
  rw [le_div_iff₀ hY, one_mul] at h1
  rw [div_le_iff₀ hY] at h2
  exact ⟨h1, h2⟩

/-- The frozen `EngineHeadPlan.Prim`, from the frozen `EngineHeadPlan.PrimCore`. -/
theorem main (hcore : EngineHeadPlan.PrimCore) : EngineHeadPlan.Prim := by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ _hsm _hcs _hψm hψT _hψ4 hν _hc hκ hθ hθκ
    _hE0 _hA0 _hKE _hCf _hcY hcθ _hv0
  have hνpos : 0 < |(ν : ℝ)| := abs_pos.mpr (by exact_mod_cast hν)
  set B : ℝ := (|T0| + 3) * |(ν : ℝ)| with hBdef
  have hB : 0 < B := by
    have := abs_nonneg T0
    have h3 : 0 < |T0| + 3 := by linarith
    exact mul_pos h3 hνpos
  set δ : ℝ := 1 - κ - θ with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    linarith
  refine ⟨Real.exp ((cθ + |Real.log B| + 1) ^ δ⁻¹ + 1), ?_⟩
  intro x hx X hX k M N Sa Sb α β hR _hJ _hV _hM _hN _hMN _hα _hSa hβ _hSb a b hab
  obtain ⟨hBH, _hw, hlogY, _hcmp, _hηm, hηs, hψeq⟩ := hR
  have hY1 : 1 ≤ k.Y := hBH.2.2.2.2.1
  have hY : 0 < k.Y := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (cθ + |Real.log B| + 1) ^ δ⁻¹ + 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hexp : 1 - κ = θ + δ := by
    rw [hδdef]
    ring
  have hkey : B * k.Y < Real.exp (Real.log x ^ (1 - κ)) := by
    rw [hexp]
    exact exp_bound θ δ cθ B (Real.log x) k.Y hθ hδ hcθ hB hY hlogY hL
  have hBY : |(ν : ℝ)| * (|T0| * k.Y) + |(ν : ℝ)| * (3 * k.Y) = B * k.Y := by
    rw [hBdef]
    ring
  have hTY : 0 ≤ |(ν : ℝ)| * (|T0| * k.Y) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hY.le)
  have h3Y : 0 ≤ |(ν : ℝ)| * (3 * k.Y) := mul_nonneg (abs_nonneg _) (by linarith)
  apply hcore k (Real.log x) A0 ν α β M N T0 (Real.exp (Real.log x ^ (1 - κ))) (aval a) (aval b)
    hν hY
  · -- `aval a ≠ aval b`
    intro hEq
    rw [hEq, Nat.coprime_self] at hab
    exact aval_ne_one X (by omega) b hab
  · -- `ψ1` vanishes beyond `T0`
    intro u hu
    rw [hψeq]
    exact hψT u hu
  · -- `β` is `Z`-sifted
    intro s hs p hp hpZ
    exact (hβ s hs).2.2 p hp hpZ
  · -- `T0 |ν| Y < Z`
    have h1 : T0 * |(ν : ℝ)| * k.Y ≤ |(ν : ℝ)| * (|T0| * k.Y) := by
      have h2 : T0 ≤ |T0| := le_abs_self T0
      have h3 : 0 ≤ |(ν : ℝ)| * k.Y := mul_nonneg (abs_nonneg _) hY.le
      nlinarith
    linarith
  · -- `|ν(a-b)| < Z` on the support of `η(a/Y) η(b/Y)`
    intro hE
    have ha := supp_bounds k.η k.Y (aval a : ℝ) hY hηs (left_ne_zero_of_mul hE)
    have hb := supp_bounds k.η k.Y (aval b : ℝ) hY hηs (right_ne_zero_of_mul hE)
    have hd : |(aval a : ℝ) - (aval b : ℝ)| ≤ 3 * k.Y := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have h1 : |(ν : ℝ) * ((aval a : ℝ) - (aval b : ℝ))| ≤ |(ν : ℝ)| * (3 * k.Y) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    linarith

end Prim635

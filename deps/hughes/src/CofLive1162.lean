import ThmCofPlan

namespace CofLive1162

open Dirty Finset Count

/-- The one-point position set `{e1}`. -/
def pos1 (ρ : ℝ) : PositionSet ρ where
  points := {e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    show Int.gcd 1 0 = 1
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz hz'
    simp [tau, e1]
    norm_num

/-- The companion `(0, 1)` of `e1`. -/
def comp1 (ρ : ℝ) : CompanionChoice (pos1 ρ) where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    obtain ⟨z, hz⟩ := z
    change z ∈ ({e1} : Finset Vec) at hz
    rw [Finset.mem_singleton] at hz
    subst hz
    show (1 : ℤ) * 1 - 0 * 0 = 1
    norm_num

theorem live_of (hB : ThmCofPlan.BandNonempty) : ThmCofPlan.Live := by
  intro c κ θ K0 hc hκθ
  set M : ℝ := c * (8 * c) ^ K0 with hM
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x ^ (θ - κ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop
  have h2 : ∀ᶠ x in Filter.atTop, M ≤ Real.log x ^ (θ - κ) := h1.eventually_ge_atTop M
  have h3 : ∀ᶠ x in Filter.atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (h2.and h3)
  refine ⟨x0, fun x hx w1 hw1 hw1' => ?_⟩
  obtain ⟨hMx, hL⟩ := hx0 x hx
  have hL0 : 0 < Real.log x := by linarith
  have hw10 : 0 ≤ w1 := le_trans (Real.log_nonneg (by norm_num)) hw1
  have h8c : (1 : ℝ) ≤ 8 * c := by linarith
  let X : Data :=
    { K := K0, J := 0,
      band := fun i => (Finset.range (⌊Real.exp (c * (w1 * (8 * c) ^ (i : ℕ)))⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (w1 * (8 * c) ^ (i : ℕ)) < (p : ℝ)),
      w := fun i => w1 * (8 * c) ^ (i : ℕ),
      ρ := 0, Zz := pos1 0, W := comp1 0 }
  refine ⟨X, rfl, ⟨fun i => rfl, ⟨fun i => (i : ℕ), Fin.val_strictMono, fun i => rfl⟩, ?_⟩, ?_⟩
  · intro i
    change c * (w1 * (8 * c) ^ (i : ℕ)) ≤ Real.log x ^ θ
    have hi : (8 * c) ^ (i : ℕ) ≤ (8 * c) ^ K0 := pow_le_pow_right₀ h8c (le_of_lt i.2)
    have hθ : Real.log x ^ θ = Real.log x ^ (θ - κ) * Real.log x ^ κ := by
      rw [← Real.rpow_add hL0]; ring_nf
    rw [hθ]
    have hc0 : 0 ≤ c := by linarith
    have hpow0 : 0 ≤ (8 * c) ^ (i : ℕ) := pow_nonneg (by linarith) _
    calc c * (w1 * (8 * c) ^ (i : ℕ)) = c * (8 * c) ^ (i : ℕ) * w1 := by ring
      _ ≤ c * (8 * c) ^ K0 * w1 := by
          apply mul_le_mul_of_nonneg_right _ hw10
          exact mul_le_mul_of_nonneg_left hi hc0
      _ ≤ M * Real.log x ^ κ := by
          apply mul_le_mul_of_nonneg_left hw1' (by positivity)
      _ ≤ Real.log x ^ (θ - κ) * Real.log x ^ κ := by
          apply mul_le_mul_of_nonneg_right hMx (Real.rpow_nonneg hL0.le κ)
  · intro i
    have hwi : Real.log 2 ≤ w1 * (8 * c) ^ (i : ℕ) :=
      le_trans hw1 (le_mul_of_one_le_right hw10 (one_le_pow₀ h8c))
    obtain ⟨p, hp⟩ := hB c (w1 * (8 * c) ^ (i : ℕ)) hc hwi
    refine ⟨⟨p, hp⟩, ⟨p, ?_⟩⟩
    change p ∈ (X.band i).filter Nat.Prime
    exact Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hp).2.1⟩

end CofLive1162

import RoughPlan

open Filter
namespace MuRateLimit932

/-- Pass a uniform eventual increment bound to a known ordered limit. -/
lemma limit_bound (f : ℕ → ℝ) (L a B : ℝ)
    (hf : Tendsto f atTop (nhds L))
    (hb : ∀ᶠ K : ℕ in atTop, |f K - a| ≤ B) : |a - L| ≤ B := by
  rw [abs_sub_comm]
  exact le_of_tendsto (hf.sub_const a).abs hb

lemma eventually_cast_ge (t : ℝ) : ∀ᶠ K : ℕ in atTop, t ≤ (K : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)

end MuRateLimit932

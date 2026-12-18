import MajFoldPlan

/-!
unit. Proof of the frozen statement `ArcsFold.ArcsMJ.ArcParam` of MajFoldPlan.lean
(sha256 3e2b9a03577751cf...; graph node n24; the paper line 1041, step (2)).

Witnesses. From `θ ∈ M1nu`, with `φ = Int.fract (-νθ)`, the definition of `M1` gives `kk`, `h` with
`dZ (φ - h/kk) ≤ 2 L^A0 / Y`. Put `n0 = round (φ - h/kk)`, `n = n0 + ⌊-νθ⌋`,
`δ = -νθ - h/kk - n` (so `δ = φ - h/kk - n0` and `|δ| ≤ 2 L^A0/Y`), `q = |ν| kk`,
`lam = -δ Y / ν`, and `h' = -(h + n kk)` if `ν > 0`, `h' = h + n kk` if `ν < 0`.
-/

namespace ArcsFold.Gate840A

open ArcsFold.Count ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineRoot
  ArcsFold.EngineEnd ArcsFold.EngineHead ArcsFold.ArcsAL Complex MeasureTheory

/-- The exact phase identity behind step (2): if `θ = h'/q + lam/Y` then
`e(θ(t - ν(a-b))) = e(h'(t - ν(a-b))/q) e(lam t/Y) e(ν lam b/Y) e(-ν lam a/Y)`. -/
theorem fourPhase (θ : ℝ) (h' : ℤ) (q : ℕ) (lam Y : ℝ) (hθ : θ = (h' : ℝ) / q + lam / Y)
    (ν t a b : ℤ) :
    Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν * (a - b)) / q : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  subst hθ
  push_cast
  ring

theorem arcParam_holds : ArcsFold.ArcsMJ.ArcParam := by
  intro L A0 Y ν hL hA0 hY hν θ hθ
  obtain ⟨hθ0, hθ1, hφ⟩ := hθ
  obtain ⟨-, -, kk, h, hkk1, hkkL, hgcd, hdZ⟩ := hφ
  have hkpos : (0 : ℝ) < kk := by exact_mod_cast hkk1
  have hLA : (1 : ℝ) ≤ L ^ A0 := le_trans (by exact_mod_cast hkk1) hkkL
  have hYne : Y ≠ 0 := ne_of_gt hY
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have habsν : (1 : ℝ) ≤ |(ν : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hν
  -- the integer `n` and the error `δ`
  set n0 : ℤ := round (Int.fract (-(ν : ℝ) * θ) - (h : ℝ) / kk) with hn0
  set n : ℤ := n0 + ⌊-(ν : ℝ) * θ⌋ with hn
  set δ : ℝ := -(ν : ℝ) * θ - (h : ℝ) / kk - n with hδdef
  have hδ : |δ| ≤ 2 * L ^ A0 / Y := by
    have e : δ = Int.fract (-(ν : ℝ) * θ) - (h : ℝ) / kk - (n0 : ℝ) := by
      rw [hδdef, hn, ← Int.self_sub_floor]; push_cast; ring
    rw [e]; exact hdZ
  have hδY : |δ| * Y ≤ 2 * L ^ A0 := (le_div_iff₀ hY).mp hδ
  -- the modulus `q`
  have hq : ((ν.natAbs * kk : ℕ) : ℝ) = |(ν : ℝ)| * kk := by
    push_cast; rw [Nat.cast_natAbs, Int.cast_abs]
  have h6 : 1 ≤ ν.natAbs * kk := Nat.mul_pos (Int.natAbs_pos.mpr hν) hkk1
  have h7 : ((ν.natAbs * kk : ℕ) : ℝ) ≤ |(ν : ℝ)| * L ^ A0 := by
    rw [hq]; exact mul_le_mul_of_nonneg_left hkkL (abs_nonneg _)
  -- the size of `lam`
  have h9 : |-δ * Y / ν| ≤ 2 * L ^ A0 / |(ν : ℝ)| := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hY]
    exact div_le_div_of_nonneg_right hδY (abs_nonneg _)
  have h10 : |-δ * Y / ν| ≤ 2 * L ^ A0 :=
    h9.trans (div_le_self (by positivity) habsν)
  have h11 : |(ν : ℝ) * (-δ * Y / ν)| ≤ 2 * L ^ A0 := by
    rw [show (ν : ℝ) * (-δ * Y / ν) = -(δ * Y) by field_simp]
    rw [abs_neg, abs_mul, abs_of_pos hY]; exact hδY
  suffices H : ∃ h' : ℤ, θ = (h' : ℝ) / ((ν.natAbs * kk : ℕ) : ℝ) + (-δ * Y / ν) / Y by
    obtain ⟨h', h8⟩ := H
    exact ⟨kk, h, n, ν.natAbs * kk, h', -δ * Y / ν, hkk1, hkkL, hgcd, hδ, rfl, h6, h7, h8, h9,
      h10, h11, fun t a b => fourPhase θ h' _ _ Y h8 ν t a b⟩
  rcases lt_or_gt_of_ne hν with hneg | hpos
  · -- ν < 0 : |ν| = -ν
    refine ⟨h + n * kk, ?_⟩
    have hab : |(ν : ℝ)| = -(ν : ℝ) := abs_of_neg (by exact_mod_cast hneg)
    rw [hq, hab, hδdef]
    push_cast
    field_simp
    ring
  · -- ν > 0 : |ν| = ν
    refine ⟨-(h + n * kk), ?_⟩
    have hab : |(ν : ℝ)| = (ν : ℝ) := abs_of_pos (by exact_mod_cast hpos)
    rw [hq, hab, hδdef]
    push_cast
    field_simp
    ring

end ArcsFold.Gate840A

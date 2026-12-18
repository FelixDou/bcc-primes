import TailCore802
import FoldTailInterval811
-- unit: ArcIntTail802.lean (sha256 ccd90e145f389627...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcIntTail802); proofs unchanged apart from names.

/-!
unit. `ArcsFold.ArcsMJ.ArcIntTail` (the paper line 1066): the part of the double integral with
`|s| > L^(Bd+1)` or `|t| > MN L^(Bd+1)`. From BlSup and MvMajBody (both hypotheses of ArcIntTail):
interval bounds for `|Qp_i|^2` (MvMajBody at (C, cX), BlSup, `ArcIntFold811.qp_int_le`), the shifted product bound
(`ArcIntFold811.interval_bound`, intervals of length `MN L^Bd`), then `tail_core` with `D = L^Bd`, `r = j/2`.
Witnesses: `Cflat0 = 0`; `K = 8 S(j/2)^2 (4 sup|η0|)^2 max(Kv, 1)`; `x0 = max(xv, e)`, `(Kv, xv)` from MvMajBody.
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ ArcIntTail802 Complex MeasureTheory

theorem arcIntTail : ArcsFold.ArcsMJ.ArcIntTail := by
  intro hBl hMv K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA
    hcY hcX hv0 j hj4 hjA
  obtain ⟨Kv, xv, hKv⟩ := hMv C cX hC hcX
  refine ⟨0, fun Cflat _ => ?_⟩
  refine ⟨8 * shellS ((j : ℝ) / 2) ^ 2 * (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
    max Kv 1, max xv (Real.exp 1), ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2' hF hFb
  -- scales
  have hxe : Real.exp 1 ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hL0 : 0 < Real.log x := by linarith
  have hx16 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM1 : 1 ≤ M := le_trans hx16 hMx
  have hN1 : 1 ≤ N := le_trans hx16 hNx
  have hP : 0 < M * N := by positivity
  have hY1 : 1 ≤ k.Y := hB.2.2.2.2.1
  have hY0 : 0 < k.Y := by linarith
  have hZ : 0 < k.Y * (M * N) := by positivity
  have hD1 : 1 ≤ Real.log x ^ Bd := Real.one_le_rpow hL1 hBd.le
  have hD0 : 0 < Real.log x ^ Bd := by linarith
  have hs1R : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs2R : (0 : ℝ) < (s2 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 1 < (j : ℝ) / 2 := by linarith
  have hj : (j : ℝ) = 2 * ((j : ℝ) / 2) := by ring
  have hSη : 0 ≤ sSup (Set.range (fun y : ℝ => |η0 y|)) :=
    Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)
  have hKv1 : 1 ≤ max Kv 1 := le_max_right _ _
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
      (max Kv 1 * Real.log x ^ (2 * C + 4)) := ⟨_, rfl⟩
  -- (T2) square bounds for every Qp of the data, on every interval
  have hsq : ∀ (μ : ℝ) (ρ : ℕ → ℂ) (s0 : ℕ) (χm χk : DirichletCharacter ℂ q) (α β : ℤ → ℂ),
      (∀ p : ℕ, ‖ρ p‖ ≤ 1) → 1 ≤ s0 → Adm x κ M α →
      (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
      ∀ T0 T : ℝ, 0 ≤ T →
        (∫ t in T0..(T0 + T), ‖Qp X k.Y η0 μ ρ M N q s0 χm χk α β t‖ ^ 2) ≤
          c0 / (s0 : ℝ) * (1 + T / (M * N)) := by
    intro μ ρ s0 χm χk α β hρ hs0 hα hβ hβ' T0 T hT
    have hs0R : (0 : ℝ) < (s0 : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hαs, hαn⟩ := ArcIntFold811.adm_support_bound x κ M α (by linarith) hα
    have hmv := hKv x (le_of_max_le_left hx) M N T0 T q s0 χm χk α β hs0 hMx hNx hMN hT
      hαs hαn hβ hβ'
    have hw0 : 0 ≤ Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by positivity
    have hmv' : (∫ t in T0..(T0 + T), ‖Mal M q s0 χm α t * Nbe N q χk β t‖ ^ 2) ≤
        max Kv 1 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) := by
      refine le_trans hmv ?_
      have e1 : Kv * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) =
          Kv * (Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))) := by ring
      have e2 : max Kv 1 * Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N)) =
          max Kv 1 * (Real.log x ^ (2 * C + 4) / (s0 : ℝ) * (1 + T / (M * N))) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
    have hq := ArcIntFold811.qp_int_le hBl X k.Y hY0 η0 hη0.continuous hsupp μ ρ hρ M N q s0 χm χk α β
      T0 T _ hT hmv'
    refine le_trans hq (le_of_eq ?_)
    rw [hc0]
    ring
  -- (T3) the shifted product on intervals of length MN L^Bd, uniformly in s
  have hI : ∀ s u : ℝ, (∫ t in u..(u + M * N * Real.log x ^ Bd),
      ‖Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t‖ *
        ‖Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t)‖) ≤
      c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd) := by
    intro s u
    have h := ArcIntFold811.interval_bound (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
      (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
      (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _)
      c0 (M * N) s1 s2 hP hs1R hs2R
      (hsq μ1 ρ1 s1 χm1 χk1 α1 β1 hρ1 hs1 hα1 hβ1 hβ1')
      (hsq μ2 ρ2 s2 χm2 χk2 α2 β2 hρ2 hs2 hα2 hβ2 hβ2') s u (M * N * Real.log x ^ Bd)
      (by positivity)
    have e : M * N * Real.log x ^ Bd / (M * N) = Real.log x ^ Bd := by
      field_simp
    rw [e] at h
    exact h
  intro H Rcut
  have hRc : Rcut = Real.log x ^ Bd * Real.log x := by
    show Real.log x ^ (Bd + 1) = Real.log x ^ Bd * Real.log x
    rw [Real.rpow_add hL0, Real.rpow_one]
  have core := tail_core (Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1)
    (Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2)
    (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _) (ArcIntFold811.cont_Qp _ _ _ _ _ _ _ _ _ _ _ _ _)
    F hF (M * N) hP (fun s : ℝ => ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)))
    (ArcIntFold811.cont_phase _ hZ) (ArcIntFold811.norm_phase _ hZ) CF (Real.log x ^ Bd) (Real.log x)
    Rcut ((j : ℝ) / 2) (c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd)) j
    hD0 hL0 hRc hr hj hFb hI
  refine ⟨core.1, core.2.1, le_trans core.2.2 ?_⟩
  -- exponent arithmetic: L^(-j/2) L^(2C+4) L^(2Bd) ≤ L^(-A), from A + 2Bd + 2C + 4 < j/2
  have hS := shellS_nonneg ((j : ℝ) / 2)
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have hE : Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
      (Real.log x ^ Bd * Real.log x ^ Bd) ≤ Real.log x ^ (-A) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hDD : (1 + Real.log x ^ Bd) * Real.log x ^ Bd ≤
      2 * (Real.log x ^ Bd * Real.log x ^ Bd) := by nlinarith
  have hpos : 0 ≤ Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) :=
    mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
  have hsq0 : 0 < Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := Real.sqrt_pos.2 (mul_pos hs1R hs2R)
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = 4 * shellS ((j : ℝ) / 2) ^ 2 * CF *
      (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 * max Kv 1 /
        Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZdef]; positivity
  calc CF * Real.log x ^ (-((j : ℝ) / 2)) *
        (2 * (c0 / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) * (1 + Real.log x ^ Bd)) *
          shellS ((j : ℝ) / 2) * (2 * Real.log x ^ Bd * shellS ((j : ℝ) / 2)))
      = Z * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          ((1 + Real.log x ^ Bd) * Real.log x ^ Bd)) := by
        rw [hZdef, hc0]
        ring
    _ ≤ Z * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          (2 * (Real.log x ^ Bd * Real.log x ^ Bd))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDD hpos) hZ0
    _ = Z * (2 * (Real.log x ^ (-((j : ℝ) / 2)) * Real.log x ^ (2 * C + 4) *
          (Real.log x ^ Bd * Real.log x ^ Bd))) := by ring
    _ ≤ Z * (2 * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_left (by linarith) hZ0
    _ = 8 * shellS ((j : ℝ) / 2) ^ 2 * (4 * sSup (Set.range (fun y : ℝ => |η0 y|))) ^ 2 *
          max Kv 1 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by
        rw [hZdef]
        ring

end ArcIntFold811

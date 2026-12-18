import T4nvEntry

/-! `Dirty.T4NonVac` (DirtyT4.lean, lines 72-90), witnessed by
`X0, k0, f = 200, v0 = 1/100, ηm = ψm = 1, L = A0 = 1, Cc = 4, Ct = 4, Cx = Cx0, B = 1` and
`St = I = {0}`.
* global `PsiComp` bounds (all `z, z' ∈ ℤ²`, all `D, a, b ∈ ℕ`): `|env| ≤ 1` (the window `128 ≤ D`
 gives `128/D ≤ 1`, the cutoffs are in `{0,1}`), `‖cmp‖ ≤ 1/32` (`T4nvCmp`), so
 `‖PsiComp‖ ≤ 1/32 = 4·1^3/128`; and `PsiComp ≠ 0 → env ≠ 0 → ψ1(t/128) ≠ 0 → |t| ≤ 4·128`.
* `Cx0 = (Σ_{St,I,t} colW + Σ_{St,I,s} rowW) / (1/200 + 128^(-0.1))` for the comparison matrices of
 this one finite instance; every named column or row sum is one summand of the numerator.
* `ε = 1·(2^1)⁻¹ + 1·200^(-1/4) ≤ 2 = K + 1`. -/

namespace Dirty
namespace T4nv

open Reg Count

theorem env_abs_le (z z' : Vec) (Dd a b : ℕ) : |env k0 z z' Dd a b| ≤ 1 := by
  have hd0 : k0.d0 = 128 := rfl
  have hη : k0.η = fun _ => 1 := rfl
  have hψ : k0.ψ1 = fun x => if |x| ≤ 4 then 1 else 0 := rfl
  unfold env
  rw [hd0, hη, hψ]
  dsimp only
  split_ifs with h1 h2 h3
  all_goals (try simp only [mul_zero, zero_mul, abs_zero, zero_le_one])
  have hD : (0:ℝ) < Dd := by linarith [h2.1]
  rw [mul_one, mul_one, mul_one, mul_one, abs_of_pos (div_pos (by norm_num) hD), div_le_one hD]
  exact h2.1

theorem env_supp (z z' : Vec) (Dd a b : ℕ) (h : env k0 z z' Dd a b ≠ 0) :
    |((det z z' / Dd : ℤ) : ℝ)| ≤ 4 * 128 := by
  have hd0 : k0.d0 = 128 := rfl
  have hη : k0.η = fun _ => 1 := rfl
  have hψ : k0.ψ1 = fun x => if |x| ≤ 4 then 1 else 0 := rfl
  have hY : k0.Y = 128 := rfl
  unfold env at h
  rw [hd0, hη, hψ, hY] at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals (try (simp at h; done))
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 128), div_le_iff₀ (by norm_num)] at h3
  linarith

theorem cmp_k0 : k0.cmp = cmpM1 1 1 128 := by dsimp only [k0]
theorem Y_k0 : k0.Y = 128 := by dsimp only [k0]

theorem psiComp_norm (z z' : Vec) (Dd a b : ℕ) :
    ‖PsiComp k0 z z' Dd a b‖ ≤ 4 * (1:ℝ) ^ (3 * (1:ℝ)) / k0.Y := by
  rw [Y_k0, Real.one_rpow]
  unfold PsiComp
  rw [cmp_k0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := env_abs_le z z' Dd a b
  have h2 := cmp_norm (det z z' / ↑Dd - ↑b + ↑a)
  calc |env k0 z z' Dd a b| * ‖cmpM1 1 1 128 (det z z' / ↑Dd - ↑b + ↑a)‖ ≤ 1 * (1/32) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 4 * 1 / 128 := by norm_num

theorem psiComp_supp (z z' : Vec) (Dd a b : ℕ) (h : PsiComp k0 z z' Dd a b ≠ 0) :
    |((det z z' / Dd : ℤ) : ℝ)| ≤ 4 * k0.Y := by
  rw [Y_k0]
  apply env_supp z z' Dd a b
  intro he
  apply h
  unfold PsiComp
  rw [he]; simp

theorem eps_le : ((1:ℕ):ℝ) * ((((X0.J:ℕ):ℝ) + 1) ^ X0.K)⁻¹ +
    ((1:ℕ):ℝ) ^ X0.K * (200:ℝ) ^ (-(1/4:ℝ)) ≤ ((X0.K:ℕ):ℝ) + 1 := by
  rw [X0_J, X0_K]
  have h : (200:ℝ) ^ (-(1/4:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  norm_num
  linarith

theorem gw_nonneg (D : Setup) (q : Quad D) : 0 ≤ gw D q :=
  Finset.prod_nonneg (fun _ _ => inv_nonneg.2 (Real.sqrt_nonneg _))

theorem colW_nonneg (D : Setup) {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (t : QuadB D B) :
    0 ≤ colW D M t :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (div_nonneg (gw_nonneg _ _) (gw_nonneg _ _)))

theorem rowW_nonneg (D : Setup) {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (s : QuadB D B) :
    0 ≤ rowW D M s :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (div_nonneg (gw_nonneg _ _) (gw_nonneg _ _)))

/-- The total of all weighted column sums of a mask-indexed family of matrices (any `Setup`). -/
noncomputable def totCol (D : Setup) (B : ℕ)
    (F : Finset (Fin D.K) → Finset (Fin D.K) → Matrix (QuadB D B) (QuadB D B) ℂ) : ℝ :=
  ∑ x : Finset (Fin D.K) × Finset (Fin D.K) × QuadB D B, colW D (F x.1 x.2.1) x.2.2

/-- The total of all weighted row sums of a mask-indexed family of matrices (any `Setup`). -/
noncomputable def totRow (D : Setup) (B : ℕ)
    (F : Finset (Fin D.K) → Finset (Fin D.K) → Matrix (QuadB D B) (QuadB D B) ℂ) : ℝ :=
  ∑ x : Finset (Fin D.K) × Finset (Fin D.K) × QuadB D B, rowW D (F x.1 x.2.1) x.2.2

theorem colW_le_totCol (D : Setup) (B : ℕ)
    (F : Finset (Fin D.K) → Finset (Fin D.K) → Matrix (QuadB D B) (QuadB D B) ℂ)
    (St I : Finset (Fin D.K)) (t : QuadB D B) : colW D (F St I) t ≤ totCol D B F :=
  Finset.single_le_sum (f := fun x : Finset (Fin D.K) × Finset (Fin D.K) × QuadB D B =>
    colW D (F x.1 x.2.1) x.2.2) (fun _ _ => colW_nonneg _ _ _) (Finset.mem_univ (St, I, t))

theorem rowW_le_totRow (D : Setup) (B : ℕ)
    (F : Finset (Fin D.K) → Finset (Fin D.K) → Matrix (QuadB D B) (QuadB D B) ℂ)
    (St I : Finset (Fin D.K)) (s : QuadB D B) : rowW D (F St I) s ≤ totRow D B F :=
  Finset.single_le_sum (f := fun x : Finset (Fin D.K) × Finset (Fin D.K) × QuadB D B =>
    rowW D (F x.1 x.2.1) x.2.2) (fun _ _ => rowW_nonneg _ _ _) (Finset.mem_univ (St, I, s))

theorem totCol_nonneg (D : Setup) (B : ℕ)
    (F : Finset (Fin D.K) → Finset (Fin D.K) → Matrix (QuadB D B) (QuadB D B) ℂ) :
    0 ≤ totCol D B F := Finset.sum_nonneg (fun _ _ => colW_nonneg _ _ _)

theorem totRow_nonneg (D : Setup) (B : ℕ)
    (F : Finset (Fin D.K) → Finset (Fin D.K) → Matrix (QuadB D B) (QuadB D B) ℂ) :
    0 ≤ totRow D B F := Finset.sum_nonneg (fun _ _ => rowW_nonneg _ _ _)

/-- The comparison matrices of the instance, indexed by the masks. -/
noncomputable def Fc : Finset (Fin (setup X0).K) → Finset (Fin (setup X0).K) →
    Matrix (QuadB (setup X0) 1) (QuadB (setup X0) 1) ℂ :=
  fun St I => MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kComp X0 k0)) St I 1

noncomputable def fac : ℝ := (200:ℝ)⁻¹ + k0.Y ^ (-(0.1:ℝ))

/-- `Cx`: the total of all named comparison sums of this one finite instance, over the factor. -/
noncomputable def Cx0 : ℝ := (totCol (setup X0) 1 Fc + totRow (setup X0) 1 Fc) / fac

theorem fac_pos : 0 < fac := by
  have : 0 < k0.Y ^ (-(0.1:ℝ)) := by
    rw [Y_k0]; exact Real.rpow_pos_of_pos (by norm_num) _
  unfold fac; positivity

theorem Cx0_nonneg : 0 ≤ Cx0 :=
  div_nonneg (add_nonneg (totCol_nonneg _ _ _) (totRow_nonneg _ _ _)) fac_pos.le

theorem rhs_eq : Cx0 * ((1:ℕ):ℝ) ^ X0.K * (1:ℝ) ^ (3 * (1:ℝ)) * ((200:ℝ)⁻¹ + k0.Y ^ (-(0.1:ℝ))) =
    totCol (setup X0) 1 Fc + totRow (setup X0) 1 Fc := by
  rw [Nat.cast_one, one_pow, Real.one_rpow, mul_one, mul_one]
  unfold Cx0
  change (totCol (setup X0) 1 Fc + totRow (setup X0) 1 Fc) / fac * fac = _
  field_simp [fac_pos.ne']

theorem colW_le (St I : Finset (Fin X0.K)) (t : QuadB (setup X0) 1) :
    colW (setup X0) (MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kComp X0 k0)) St I 1) t ≤
      Cx0 * ((1:ℕ):ℝ) ^ X0.K * (1:ℝ) ^ (3 * (1:ℝ)) * ((200:ℝ)⁻¹ + k0.Y ^ (-(0.1:ℝ))) := by
  rw [rhs_eq]
  exact le_add_of_le_of_nonneg (colW_le_totCol (setup X0) 1 Fc St I t) (totRow_nonneg _ _ _)

theorem rowW_le (St I : Finset (Fin X0.K)) (s : QuadB (setup X0) 1) :
    rowW (setup X0) (MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kComp X0 k0)) St I 1) s ≤
      Cx0 * ((1:ℕ):ℝ) ^ X0.K * (1:ℝ) ^ (3 * (1:ℝ)) * ((200:ℝ)⁻¹ + k0.Y ^ (-(0.1:ℝ))) := by
  rw [rhs_eq]
  exact le_add_of_nonneg_of_le (totCol_nonneg _ _ _) (rowW_le_totRow (setup X0) 1 Fc St I s)

theorem eta_le (x : ℝ) : |k0.η x| ≤ 1 := by
  show |(1:ℝ)| ≤ 1
  simp

theorem psi_le (x : ℝ) : |k0.ψ1 x| ≤ 1 := by
  show |(if |x| ≤ 4 then (1:ℝ) else 0)| ≤ 1
  split_ifs <;> simp

/-- **T4 non-vacuity** (DirtyT4.lean, lines 72-90). -/
theorem t4NonVac : T4NonVac := by
  refine ⟨X0, k0, 200, 1/100, 1, 1, 1, 1, 4, 4, Cx0, 1, by rw [cmp_k0, Y_k0], bandHyp, by norm_num, ?_, by norm_num,
    fun _ => le_refl _, eta_le, psi_le, by rw [Y_k0]; norm_num, by norm_num, by norm_num,
    Cx0_nonneg, psiComp_norm, psiComp_supp, le_refl _, eps_le,
    fun St I _ t => colW_le St I t, fun St I _ s => rowW_le St I s,
    {i0}, {i0}, by simp, MB_ne⟩
  intro i
  rw [Vb_eq]
  norm_num

end T4nv
end Dirty

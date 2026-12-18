import CleanC3
import NV342A
import NV342B

/-!
# C3NonVac (n31), part C: the nonzero `M_B^{∅,∅}` entry and the assembled statement.

At the two vacuum quadruples `(s, none)` and `(t, none)` (empty excited sets, so `B = 0` suffices) the entry
of `Reg.MB` is `AAA(s,t) · n_{11}^{-1/2} · n_{13}^{-1/2}`, and
`AAA(s,t) = (V_0 (J+1))^{-1} · Ψ(e1, (1,-2); 1, 13, 11)` because `s, t` are joined and good, with
`Ψ = env · (1 - cmpM1 1 1 8 0)`, `env = ψ1(-1/4) > 0` (n39's `Rev324.planned_env_pos`) and
`1 - cmpM1 1 1 8 0 ≠ 0` (part B).
-/

open Reg Count

namespace NV342

noncomputable abbrev AAA : Matrix (State (Dirty.setup X)) (State (Dirty.setup X)) ℂ :=
  Dirty.AAAof (Dirty.setup X) (Dirty.Good X Rev324.kW) (Dirty.kPsi X Rev324.kW)

lemma Dprod_st : Dirty.Dprod X s t = 1 := by
  unfold Dirty.Dprod
  rw [inter_st]
  exact Finset.prod_empty

lemma sdiff_ts : grp t \ grp s = ({site13} : Finset (Dirty.setup X).S) := by
  rw [grp_s, grp_t]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, fun h => site_ne h.symm⟩

lemma sdiff_st : grp s \ grp t = ({site11} : Finset (Dirty.setup X).S) := by
  rw [grp_s, grp_t]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, site_ne⟩

lemma aprod_st : Dirty.aprod X s t = 13 := by
  unfold Dirty.aprod
  rw [sdiff_ts]
  exact Finset.prod_singleton (fun q : Dirty.Site X => Dirty.val q) site13

lemma bprod_st : Dirty.bprod X s t = 11 := by
  unfold Dirty.bprod
  rw [sdiff_st]
  exact Finset.prod_singleton (fun q : Dirty.Site X => Dirty.val q) site11

lemma kPsi_st : Dirty.kPsi X Rev324.kW s t =
    (Dirty.env Rev324.kW e1 (1, -2) 1 13 11 : ℂ) * (1 - Dirty.cmpM1 1 1 8 0) := by
  unfold Dirty.kPsi Dirty.Psi
  rw [Dprod_st, aprod_st, bprod_st, pos_s, pos_t]
  have h1 : det e1 (1, -2) / ((1 : ℕ) : ℤ) = ((11 : ℕ) : ℤ) - ((13 : ℕ) : ℤ) := by decide
  have h2 : det e1 (1, -2) / ((1 : ℕ) : ℤ) - ((11 : ℕ) : ℤ) + ((13 : ℕ) : ℤ) = 0 := by decide
  rw [if_pos h1, h2]
  rfl

lemma AAA_st : AAA s t =
    ((∏ i : Fin (Dirty.setup X).K, ((Dirty.setup X).V i * (((Dirty.setup X).J : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
      Dirty.kPsi X Rev324.kW s t := by
  unfold AAA Dirty.AAAof
  rw [if_pos ⟨joined_st, good_s, good_t⟩]

lemma coef_ne :
    ((∏ i : Fin (Dirty.setup X).K, ((Dirty.setup X).V i * (((Dirty.setup X).J : ℝ) + 1))⁻¹ : ℝ) : ℂ)
      ≠ 0 := by
  rw [Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  have hV : 0 < (Dirty.setup X).V i := lt_of_lt_of_le (by norm_num) (v0_le i)
  exact inv_ne_zero (mul_ne_zero hV.ne' (by positivity))

lemma ov_ne (p : (Dirty.setup X).S) : ov (Dirty.setup X) p ≠ 0 := by
  unfold ov
  rw [Complex.ofReal_ne_zero]
  apply inv_ne_zero
  have hn : 0 < n (Dirty.setup X) p := Fintype.card_pos
  have hn' : (0 : ℝ) < (n (Dirty.setup X) p : ℝ) := by exact_mod_cast hn
  exact (Real.sqrt_pos.mpr hn').ne'

/-- The vacuum quadruple over a state: empty excited set. -/
noncomputable def qv (u : State (Dirty.setup X)) : QuadB (Dirty.setup X) 0 :=
  ⟨⟨(u, fun _ => none), fun _ _ => rfl⟩, by simp [exc]⟩

lemma MB_entry : MB (Dirty.setup X) AAA ∅ ∅ 0 (qv s) (qv t) =
    AAA s t * (∏ p ∈ grp s \ grp t, ov (Dirty.setup X) p) *
      (∏ p ∈ grp t \ grp s, ov (Dirty.setup X) p) := by
  simp [MB, MSI, qv]

theorem MB_ne : MB (Dirty.setup X)
    (Dirty.AAAof (Dirty.setup X) (Dirty.Good X Rev324.kW) (Dirty.kPsi X Rev324.kW)) ∅ ∅ 0 ≠ 0 := by
  intro h
  have he : MB (Dirty.setup X) AAA ∅ ∅ 0 (qv s) (qv t) =
      (0 : Matrix (QuadB (Dirty.setup X) 0) (QuadB (Dirty.setup X) 0) ℂ) (qv s) (qv t) := by
    rw [← h]
  rw [MB_entry, Matrix.zero_apply, AAA_st, kPsi_st] at he
  have h1 : (Dirty.env Rev324.kW e1 (1, -2) 1 13 11 : ℂ) ≠ 0 := by
    exact_mod_cast Rev324.planned_env_pos.ne'
  have hp1 : (∏ p ∈ grp s \ grp t, ov (Dirty.setup X) p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => ov_ne p)
  have hp2 : (∏ p ∈ grp t \ grp s, ov (Dirty.setup X) p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => ov_ne p)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero coef_ne (mul_ne_zero h1 one_sub_cmp0_ne)) hp1) hp2 he

/-- `Clean.C3NonVac` (n31): every hypothesis of `C3` holds on the planned data with the paper's `cmpM1`
and `Good`, and `M_B^{∅,∅}` is nonzero (`B = 0`). -/
theorem main : Clean.C3NonVac := by
  obtain ⟨ψm, T0, G0, G1, g, hψb, hψs, hrep, -, -, -, -⟩ := Rev324.psi_conjuncts Rev324.kW rfl
  refine ⟨X, Rev324.kW, 1, 1, 1, 1 / 13, 1, ψm, T0, G0, G1, g, 0, rfl, bandHyp, by norm_num, v0_le,
    le_rfl, logf_le, ?_, hψb, ?_, le_rfl, one_pos, ?_, hψs, hrep, MB_ne⟩
  · intro x
    show |(if 1 ≤ x ∧ x ≤ 4 then (1 : ℝ) else 0)| ≤ 1
    split_ifs <;> norm_num
  · show (1 : ℝ) ≤ 8
    norm_num
  · intro x hx
    show (if 1 ≤ x ∧ x ≤ 4 then (1 : ℝ) else 0) = 0
    rw [if_neg]
    rintro ⟨h1, h4⟩
    rcases hx with h | h <;> linarith

end NV342

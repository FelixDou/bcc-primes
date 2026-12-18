import T4nvGood

/-! The nonzero entry of `MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kPsi X0 k0))
{0} {0} 1`: row `qS = (stS, λ_211 = [e1]_211)`, column `qT = (stT, λ_227 = [zu]_227)` (n34's pair).
`G_s ∩ G_t = {223}`, `G_s \ G_t = {227}`, `G_t \ G_s = {211}`, so `D = 223`, `a = 211`, `b = 227`;
`det(zu, e1) = 3568 = 223·16` and `t = 16 = b - a`, so the raw indicator is `1`;
`env = 128/223`; `Ψ = env·(1 - cmp 0) ≠ 0` since `‖cmp 0‖ ≤ 1/32`. -/

namespace Dirty
namespace T4nv

open Reg Count

theorem inter_ST : grp stS ∩ grp stT = {s223} := by
  ext q
  rw [Finset.mem_inter, memGs, memGt, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | rfl, h2 | h2⟩
    · exact h1
    · exact h1
    · exact absurd h2.symm s211_ne_s227
    · exact absurd h2.symm s223_ne_s227
  · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem sdiff_ST : grp stS \ grp stT = {s227} := by
  ext q
  rw [Finset.mem_sdiff, memGs, memGt, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | h1, h2⟩
    · exact absurd (Or.inr rfl) h2
    · exact h1
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    rintro (h | h)
    · exact s211_ne_s227 h.symm
    · exact s223_ne_s227 h.symm

theorem sdiff_TS : grp stT \ grp stS = {s211} := by
  ext q
  rw [Finset.mem_sdiff, memGs, memGt, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | rfl, h2⟩
    · exact h1
    · exact absurd (Or.inl rfl) h2
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro (h | h)
    · exact s211_ne_s223 h
    · exact s211_ne_s227 h

theorem joined_ST : Joined (setup X0) stS stT := by
  intro i
  rw [inter_ST, Finset.filter_true_of_mem (fun p _ => fin_eq' _ _), Finset.card_singleton]
  rfl

theorem Dprod_ST : Dprod X0 stS stT = 223 := by
  unfold Dprod; rw [inter_ST]; exact Finset.prod_singleton _ _

theorem aprod_ST : aprod X0 stS stT = 211 := by
  unfold aprod; rw [sdiff_TS]; exact Finset.prod_singleton _ _

theorem bprod_ST : bprod X0 stS stT = 227 := by
  unfold bprod; rw [sdiff_ST]; exact Finset.prod_singleton _ _

theorem det_zu_e1 : det zu e1 = 3568 := by decide

theorem env_ST : env k0 zu e1 223 211 227 = 128 / 223 := by
  unfold env
  rw [det_zu_e1]
  have hdvd : ((223:ℕ):ℤ) ∣ (3568:ℤ) := ⟨16, by norm_num⟩
  rw [if_pos hdvd]
  have ht : (3568:ℤ) / ((223:ℕ):ℤ) = 16 := by norm_num
  rw [ht]
  have hw : (k0.d0 ≤ ((223:ℕ):ℝ) ∧ ((223:ℕ):ℝ) < 2 * k0.d0) := by
    show (128:ℝ) ≤ ((223:ℕ):ℝ) ∧ ((223:ℕ):ℝ) < 2 * 128
    norm_num
  rw [if_pos hw]
  have hψ : k0.ψ1 (((16:ℤ):ℝ) / k0.Y) = 1 := by
    show (if |((16:ℤ):ℝ) / 128| ≤ 4 then (1:ℝ) else 0) = 1
    rw [if_pos]
    rw [abs_le]; constructor <;> norm_num
  rw [hψ]
  show (128:ℝ) / ((223:ℕ):ℝ) * 1 * 1 * 1 * 1 = 128 / 223
  norm_num

theorem kPsi_ST : kPsi X0 k0 stS stT ≠ 0 := by
  show Psi k0 zu e1 (Dprod X0 stS stT) (aprod X0 stS stT) (bprod X0 stS stT) ≠ 0
  rw [Dprod_ST, aprod_ST, bprod_ST]
  unfold Psi
  rw [env_ST, det_zu_e1]
  have hraw : (3568:ℤ) / ((223:ℕ):ℤ) = ((227:ℕ):ℤ) - ((211:ℕ):ℤ) := by norm_num
  rw [if_pos hraw]
  refine mul_ne_zero (by norm_num) ?_
  exact one_sub_cmp_ne _

theorem V_eq (i : Fin (setup X0).K) : (setup X0).V i = Vb X0 i := by dsimp only [setup]
theorem J_eq : (setup X0).J = 1 := by dsimp only [setup]; rfl

theorem coef_ne :
    ((∏ i : Fin (setup X0).K, ((setup X0).V i * (((setup X0).J : ℝ) + 1))⁻¹ : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  apply Finset.prod_ne_zero_iff.2
  intro i _
  apply inv_ne_zero
  rw [V_eq, J_eq]
  exact mul_ne_zero (Vb_pos i).ne' (by norm_num)

theorem AAA_ST : AAAof (setup X0) (Good X0 k0) (kPsi X0 k0) stS stT ≠ 0 := by
  unfold AAAof
  rw [if_pos ⟨joined_ST, good_S, good_T⟩]
  exact mul_ne_zero coef_ne kPsi_ST

/-- Row lines: `λ_211 = [e1]_211`. -/
noncomputable def fS : (p : (setup X0).S) → Option ((setup X0).L p) :=
  fun p => if p = s211 then some ((setup X0).line posE p) else none

/-- Column lines: `λ_227 = [zu]_227`. -/
noncomputable def fT : (p : (setup X0).S) → Option ((setup X0).L p) :=
  fun p => if p = s227 then some ((setup X0).line posU p) else none

theorem fS_of_ne {p : (setup X0).S} (h : p ≠ s211) : fS p = none := by simp [fS, h]
theorem fT_of_ne {p : (setup X0).S} (h : p ≠ s227) : fT p = none := by simp [fT, h]

noncomputable def qS : Quad (setup X0) := ⟨(stS, fS), by
  intro p hp
  apply fS_of_ne
  rcases (memGs p).1 hp with rfl | rfl
  · exact fun h => s211_ne_s223 h.symm
  · exact fun h => s211_ne_s227 h.symm⟩

noncomputable def qT : Quad (setup X0) := ⟨(stT, fT), by
  intro p hp
  apply fT_of_ne
  rcases (memGt p).1 hp with rfl | rfl
  · exact s211_ne_s227
  · exact s223_ne_s227⟩

theorem exc_qS : (exc qS).card ≤ 1 := by
  apply Finset.card_le_one.2
  have key : ∀ p ∈ exc qS, p = s211 := by
    intro p hp
    by_contra hne
    simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have : fS p = none := fS_of_ne hne
    change (fS p).isSome = true at hp
    rw [this] at hp
    simp at hp
  intro a ha b hb
  rw [key a ha, key b hb]

theorem exc_qT : (exc qT).card ≤ 1 := by
  apply Finset.card_le_one.2
  have key : ∀ p ∈ exc qT, p = s227 := by
    intro p hp
    by_contra hne
    simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have : fT p = none := fT_of_ne hne
    change (fT p).isSome = true at hp
    rw [this] at hp
    simp at hp
  intro a ha b hb
  rw [key a ha, key b hb]

noncomputable def qbS : QuadB (setup X0) 1 := ⟨qS, exc_qS⟩
noncomputable def qbT : QuadB (setup X0) 1 := ⟨qT, exc_qT⟩

theorem entry_ne :
    MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kPsi X0 k0)) {i0} {i0} 1 qbS qbT ≠ 0 := by
  show MSI (setup X0) (AAAof (setup X0) (Good X0 k0) (kPsi X0 k0)) {i0} {i0} qS qT ≠ 0
  unfold MSI
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero AAA_ST ?_) ?_) ?_
  · refine ne_of_eq_of_ne (Finset.prod_eq_one ?_) one_ne_zero
    intro p hp
    change p ∈ (grp stS ∪ grp stT)ᶜ at hp
    rw [Finset.mem_compl, Finset.mem_union, memGs, memGt] at hp
    push_neg at hp
    change (if fS p = fT p then (1:ℂ) else 0) = 1
    rw [fS_of_ne hp.2.1, fT_of_ne hp.1.2, if_pos rfl]
  · refine ne_of_eq_of_ne (Finset.prod_eq_one ?_) one_ne_zero
    intro p hp
    change p ∈ grp stS \ grp stT at hp
    rw [sdiff_ST, Finset.mem_singleton] at hp
    subst hp
    have hb : (setup X0).band s227 ∈ ({i0} : Finset (Fin (setup X0).K)) :=
      Finset.mem_singleton.2 (fin_eq' _ _)
    change (if (setup X0).band s227 ∈ ({i0} : Finset (Fin (setup X0).K)) then
      (if fT s227 = some ((setup X0).line posU s227) then (1:ℂ) else 0)
      else (if fT s227 = none then ov (setup X0) s227 else 0)) = 1
    rw [if_pos hb, if_pos]
    simp [fT]
  · refine ne_of_eq_of_ne (Finset.prod_eq_one ?_) one_ne_zero
    intro p hp
    change p ∈ grp stT \ grp stS at hp
    rw [sdiff_TS, Finset.mem_singleton] at hp
    subst hp
    have hb : (setup X0).band s211 ∈ ({i0} : Finset (Fin (setup X0).K)) :=
      Finset.mem_singleton.2 (fin_eq' _ _)
    change (if (setup X0).band s211 ∈ ({i0} : Finset (Fin (setup X0).K)) then
      (if fS s211 = some ((setup X0).line posE s211) then (1:ℂ) else 0)
      else (if fS s211 = none then ov (setup X0) s211 else 0)) = 1
    rw [if_pos hb, if_pos]
    simp [fS]

theorem MB_ne : MB (setup X0) (AAAof (setup X0) (Good X0 k0) (kPsi X0 k0)) {i0} {i0} 1 ≠ 0 := by
  intro h
  exact entry_ne (by rw [h]; rfl)

end T4nv
end Dirty

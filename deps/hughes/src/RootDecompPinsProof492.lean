import RootDecompPins492
import RootDecompCountProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma pow_range : (1024 : ℝ) ^ (0.2 : ℝ) = 4 := by
  have h : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
  rw [h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma pow_threshold : (1024 : ℝ) ^ (-0.7 : ℝ) = 1/128 := by
  have h : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
  rw [h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma rho_e1 (r : ℝ) : rhoR 1 r e1 = -r := by
  have hw : wc e1 = (0, 1) := by
    norm_num [wc, e1, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  rw [rhoR, hw]
  norm_num [tau, e1]

lemma rho_middle : rhoR 1 (1/5) (3, 2) = 4/13 := by
  have hw : wc (3, 2) = (1, 1) := by
    norm_num [wc, Int.gcdA, Int.gcdB, Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
  rw [rhoR, hw]
  norm_num [tau]

lemma test2_all (G : Finset (Site X)) (r : ℝ) : Test2r X G r := by
  classical
  intro I hI
  have hIeq : I = {0} := by
    obtain ⟨i, hi⟩ := hI
    fin_cases i
    ext j
    fin_cases j
    simp_all
  have ht : TfTuples X I = {fun _ => 1} := by
    ext x
    simp only [TfTuples, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      fin_cases i
      simpa [hIeq] using h 0
    · intro h
      subst x
      intro i
      fin_cases i
      simp [hIeq]
  refine ⟨TfTuples X I, Finset.Subset.rfl, ?_, ?_⟩
  · have hf : (Finset.univ.filter (fun i : Fin X.K => i ∉ I)) = ∅ := by
      ext i
      fin_cases i
      simp [hIeq]
    rw [ht]
    simp only [Finset.sum_singleton, hf, Finset.prod_empty]
    norm_num [X]
  · intro x hx hnot
    exact False.elim (hnot hx)

@[simp] lemma q23ne : q2 ≠ q3 := by decide
@[simp] lemma q25ne : q2 ≠ q5 := by decide
@[simp] lemma q35ne : q3 ≠ q5 := by decide
@[simp] lemma q32ne : q3 ≠ q2 := by decide
@[simp] lemma q52ne : q5 ≠ q2 := by decide
@[simp] lemma q53ne : q5 ≠ q3 := by decide
@[simp] lemma val2 : val q2 = 2 := rfl
@[simp] lemma val3 : val q3 = 3 := rfl
@[simp] lemma val5 : val q5 = 5 := rfl

@[simp] lemma diff232 : G23 \ {q2} = {q3} := by
  classical
  ext q
  simp only [G23, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact False.elim (hn h)
    · exact h
  · intro h
    subst q
    exact ⟨Or.inr rfl, q32ne⟩
@[simp] lemma diff233 : G23 \ {q3} = {q2} := by
  classical
  ext q
  simp only [G23, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact h
    · exact False.elim (hn h)
  · intro h
    subst q
    exact ⟨Or.inl rfl, q23ne⟩
@[simp] lemma diff252 : G25 \ {q2} = {q5} := by
  classical
  ext q
  simp only [G25, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact False.elim (hn h)
    · exact h
  · intro h
    subst q
    exact ⟨Or.inr rfl, q52ne⟩
@[simp] lemma diff255 : G25 \ {q5} = {q2} := by
  classical
  ext q
  simp only [G25, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hn⟩
    rcases h with h | h
    · exact h
    · exact False.elim (hn h)
  · intro h
    subst q
    exact ⟨Or.inl rfl, q25ne⟩

lemma omission23 (D : ℕ) : IsOmission X G23 D ↔ D = 2 ∨ D = 3 := by
  classical
  constructor
  · rintro ⟨o, ho, rfl⟩
    have h := (ho 0).1
    simp only [G23, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have he : o = fun _ => q2 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto
    · have he : o = fun _ => q3 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto
  · rintro (rfl | rfl)
    · refine ⟨fun _ => q3, ?_, ?_⟩
      · intro i; fin_cases i; simp [G23, q3]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto
    · refine ⟨fun _ => q2, ?_, ?_⟩
      · intro i; fin_cases i; simp [G23, q2]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff232, diff233, Finset.prod_singleton, val2, val3] <;> tauto

lemma omission25 (D : ℕ) : IsOmission X G25 D ↔ D = 2 ∨ D = 5 := by
  classical
  constructor
  · rintro ⟨o, ho, rfl⟩
    have h := (ho 0).1
    simp only [G25, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have he : o = fun _ => q2 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto
    · have he : o = fun _ => q5 := by funext i; fin_cases i; exact h
      subst o
      norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto
  · rintro (rfl | rfl)
    · refine ⟨fun _ => q5, ?_, ?_⟩
      · intro i; fin_cases i; simp [G25, q5]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto
    · refine ⟨fun _ => q2, ?_, ?_⟩
      · intro i; fin_cases i; simp [G25, q2]
      · norm_num only [Finset.univ_unique, Finset.image_singleton, diff252, diff255, Finset.prod_singleton, val2, val5] <;> tauto

lemma test1_end : Test1r X k G23 (-1/5) := by
  classical
  intro D hD hlo hhi l hl hle
  have hD' := (omission23 D).mp hD
  change (l : ℝ) ≤ (1024 : ℝ) ^ (0.2 : ℝ) at hle
  rw [pow_range] at hle
  have hl4 : l ≤ 4 := by exact_mod_cast hle
  have hls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  change (1024 : ℝ) ^ (-0.7 : ℝ) < _
  rw [pow_threshold]
  rcases hD' with rfl | rfl <;>
    rcases hls with rfl | rfl | rfl | rfl <;> norm_num [dZ, round]

lemma test1_middle : Test1r X k G25 (4/13) := by
  classical
  intro D hD hlo hhi l hl hle
  have hD' := (omission25 D).mp hD
  have hD2 : D = 2 := by rcases hD' with h | h; exact h; subst D; norm_num [k] at hhi
  subst D
  change (l : ℝ) ≤ (1024 : ℝ) ^ (0.2 : ℝ) at hle
  rw [pow_range] at hle
  have hl4 : l ≤ 4 := by exact_mod_cast hle
  have hls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  change (1024 : ℝ) ^ (-0.7 : ℝ) < _
  rw [pow_threshold]
  rcases hls with rfl | rfl | rfl | rfl <;> norm_num [dZ, round]

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

@[simp] lemma cof_good : cOf (18, 5) = 7 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]
@[simp] lemma cof_bad : cOf (18, 7) = 5 := by
  norm_num [cOf, Int.gcdB, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec]

lemma inv2_5 : (2 : ZMod 5)⁻¹ = 3 := by apply ZMod.inv_eq_of_mul_eq_one; decide
lemma inv3_5 : (3 : ZMod 5)⁻¹ = 2 := by apply ZMod.inv_eq_of_mul_eq_one; decide

lemma line5_middle : lineP 5 (3, 2) = some 4 := by
  norm_num [lineP]
  rw [inv2_5]
  decide

lemma lambda_fixed (q : ℕ) (l : Option (ZMod q))
    (ho : ∃ j : Fin 3, ∃ t ∈ (coherentPath j).2, val t = q)
    (hl : ∀ (j : Fin 3) (t : Site X), t ∈ (coherentPath j).2 → val t = q →
      lineP q (coherentPath j).1 = l) :
    lambdaOf X 1 coherentPath q = l := by
  classical
  unfold lambdaOf
  rw [dite_eq_left ho]
  obtain ⟨t, ht, hval⟩ := Classical.choose_spec ho
  exact hl (Classical.choose ho) t ht hval

lemma lambda2 : lambdaOf X 1 coherentPath 2 = none := by
  apply lambda_fixed 2 none
  · exact ⟨0, q2, by simp [coherentPath, G23], rfl⟩
  · norm_num [Fin.forall_fin_succ, coherentPath, G23, G25, val, q2, q3, q5]
    decide

lemma lambda3 : lambdaOf X 1 coherentPath 3 = none := by
  apply lambda_fixed 3 none
  · exact ⟨0, q3, by simp [coherentPath, G23], rfl⟩
  · norm_num [Fin.forall_fin_succ, coherentPath, G23, G25, val, q2, q3, q5]
    decide

lemma lambda5 : lambdaOf X 1 coherentPath 5 = some 4 := by
  apply lambda_fixed 5 (some 4)
  · exact ⟨1, q5, by simp [coherentPath, G25], rfl⟩
  · norm_num [Fin.forall_fin_succ, coherentPath, G23, G25, val, q2, q3, q5]
    exact line5_middle

lemma lambda7 : lambdaOf X 1 coherentPath 7 = none := by
  classical
  unfold lambdaOf
  have hn : ¬ ∃ j : Fin 3, ∃ t ∈ (coherentPath j).2, val t = 7 := by
    norm_num [Fin.exists_fin_succ, coherentPath, G23, G25, val, q2, q3, q5, P, X]
  rw [dite_eq_right hn]

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma path_coherent : Coherent X 1 coherentPath := by
  classical
  norm_num [Coherent, Fin.forall_fin_succ, coherentPath, G23, G25, e1, lineP, val, q2, q3, q5]
  decide

lemma path_incoherent : ¬ Coherent X 1 incoherentPath := by
  classical
  intro h
  have h' := h 0 1 q2 (by simp [incoherentPath, G23]) (by simp [incoherentPath, G25])
  change lineP 2 e1 = lineP 2 (1, 1) at h'
  exact (by decide : lineP 2 e1 ≠ lineP 2 (1, 1)) h'

lemma line_good : LineCond X 1 1 coherentPath (18, 5) := by
  classical
  have he : ∀ q ∈ G23, ellP (val q) 1 18 (cOf (18, 5)) = lineP (val q) e1 := by
    intro q hq
    simp only [G23, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · change ellP 2 1 18 (cOf (18, 5)) = lineP 2 e1
      rw [cof_good]
      decide
    · change ellP 3 1 18 (cOf (18, 5)) = lineP 3 e1
      rw [cof_good]
      decide
  have hm : ∀ q ∈ G25, ellP (val q) 1 18 (cOf (18, 5)) = lineP (val q) (3, 2) := by
    intro q hq
    simp only [G25, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · change ellP 2 1 18 (cOf (18, 5)) = lineP 2 (3, 2)
      rw [cof_good]
      decide
    · change ellP 5 1 18 (cOf (18, 5)) = lineP 5 (3, 2)
      rw [cof_good]
      norm_num [ellP, lineP]
      simp only [show (18 : ZMod 5) = 3 by decide, inv2_5, inv3_5]
      decide
  intro j
  fin_cases j
  · exact he
  · exact hm
  · exact he

lemma line_bad : ¬ LineCond X 1 1 coherentPath (18, 7) := by
  classical
  intro h
  have h' := h 1 q5 (by simp [coherentPath, G25])
  have hn : ellP 5 1 18 5 ≠ lineP 5 (3, 2) := by
    norm_num [ellP, lineP]
    simp only [show (18 : ZMod 5) = 3 by decide, inv2_5, inv3_5]
    decide
  change ellP 5 1 18 (cOf (18, 7)) = lineP 5 (3, 2) at h'
  rw [cof_bad] at h'
  exact hn h'

lemma line_sign : ¬ LineCond X (-1) 1 coherentPath (18, 5) := by
  classical
  intro h
  have h' := h 1 q5 (by simp [coherentPath, G25])
  have hn : ellP 5 (-1) 18 7 ≠ lineP 5 (3, 2) := by
    norm_num [ellP, lineP]
    simp only [show (18 : ZMod 5) = 3 by decide, inv2_5, inv3_5]
    decide
  change ellP 5 (-1) 18 (cOf (18, 5)) = lineP 5 (3, 2) at h'
  rw [cof_good] at h'
  exact hn h'

lemma line_incoherent : ¬ LineCond X 1 1 incoherentPath (18, 5) := by
  classical
  intro h
  have h' := h 1 q2 (by simp [incoherentPath, G25])
  have hn : ellP 2 1 18 7 ≠ lineP 2 (1, 1) := by decide
  change ellP 2 1 18 (cOf (18, 5)) = lineP 2 (1, 1) at h'
  rw [cof_good] at h'
  exact hn h'

lemma sites : sitesOf X 1 coherentPath = {q2, q3, q5} := by
  classical
  ext q
  norm_num [sitesOf, Fin.exists_fin_succ, coherentPath, G23, G25]
  tauto

lemma primes : primesOf X 1 coherentPath = {2, 3, 5} := by
  classical
  rw [primesOf, sites]
  norm_num [val, q2, q3, q5]

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma tests_good (j : Fin 3) :
    Test1r X k (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 (1/5) (coherentPath j).1) := by
  fin_cases j
  · change Test1r X k G23 (rhoR 1 (1/5) e1) ∧ Test2r X G23 (rhoR 1 (1/5) e1)
    rw [rho_e1]
    exact ⟨by simpa only [neg_div] using test1_end, test2_all _ _⟩
  · change Test1r X k G25 (rhoR 1 (1/5) (3, 2)) ∧ Test2r X G25 (rhoR 1 (1/5) (3, 2))
    rw [rho_middle]
    exact ⟨test1_middle, test2_all _ _⟩
  · change Test1r X k G23 (rhoR 1 (1/5) e1) ∧ Test2r X G23 (rhoR 1 (1/5) e1)
    rw [rho_e1]
    exact ⟨by simpa only [neg_div] using test1_end, test2_all _ _⟩

lemma vcond_good : Vcond X k 1 1 1 1 coherentPath (2, 1, 1/5) := by
  intro j
  refine ⟨?_, (tests_good j).1, (tests_good j).2⟩
  fin_cases j <;> norm_num [InW, gEr, tau, coherentPath, e1]

lemma bad_root_others (j : Fin 3) :
    InW 1 1 (gEr 1 1 1 2 1 0 (coherentPath j).1) ∧
    Test2r X (coherentPath j).2 (rhoR 1 0 (coherentPath j).1) := by
  refine ⟨?_, test2_all _ _⟩
  fin_cases j <;> norm_num [InW, gEr, tau, coherentPath, e1]

lemma bad_test1 : ¬ Test1r X k G23 (rhoR 1 0 e1) := by
  intro h
  have hd : IsOmission X G23 2 := (omission23 2).mpr (Or.inl rfl)
  have hf := h 2 hd (by norm_num [k]) (by norm_num [k]) 1 (by decide)
    (by norm_num [k, pow_range])
  rw [rho_e1] at hf
  norm_num [k, pow_threshold, dZ, round] at hf

lemma vcond_bad : ¬ Vcond X k 1 1 1 1 coherentPath (2, 1, 0) := by
  intro h
  exact bad_test1 (h 0).2.1

end RootDecompPinsProof492
namespace RootDecompPinsProof492
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootDecompPins492

lemma isG23 : IsG (setup X) G23 := by
  apply (RootDecompCountProof492.isG_iff G23).mpr
  norm_num [G23]

lemma isG25 : IsG (setup X) G25 := by
  apply (RootDecompCountProof492.isG_iff G25).mpr
  norm_num [G25]

lemma joined2325 : JoinedG X G23 G25 := by
  apply (RootDecompCountProof492.joined_iff G23 G25).mpr
  norm_num [G23, G25]

lemma joined2523 : JoinedG X G25 G23 := by
  apply (RootDecompCountProof492.joined_iff G25 G23).mpr
  rw [Finset.inter_comm]
  exact (RootDecompCountProof492.joined_iff G23 G25).mp joined2325

lemma node_end : (e1, G23) ∈ nodeSet X 1 3 := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · norm_num [boxT, e1]
    · norm_num [Cnu, Primitive, e1]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isG23⟩

lemma node_middle : ((3, 2), G25) ∈ nodeSet X 1 3 := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · norm_num [boxT]
    · norm_num [Cnu, Primitive]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isG25⟩

lemma node_bad_middle : ((1, 1), G25) ∈ nodeSet X 1 3 := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · norm_num [boxT]
    · norm_num [Cnu, Primitive]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isG25⟩

lemma closed_coherent : coherentPath ∈ closedPaths X 1 3 1 := by
  classical
  unfold closedPaths
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, rfl, rfl, ?_⟩
  · intro j
    fin_cases j
    · exact node_end
    · exact node_middle
    · exact node_end
  · intro j
    fin_cases j
    · exact joined2325
    · exact joined2523

lemma closed_incoherent : incoherentPath ∈ closedPaths X 1 3 1 := by
  classical
  unfold closedPaths
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, rfl, rfl, ?_⟩
  · intro j
    fin_cases j
    · exact node_end
    · exact node_bad_middle
    · exact node_end
  · intro j
    fin_cases j
    · exact joined2325
    · exact joined2523

lemma path_card : (closedPaths X 1 1 1).card = 48 := by
  rw [RootDecompCountProof492.paths_eq]
  exact RootDecompCountProof492.code_card

theorem pins : RootDecompPins492.Pins := by
  classical
  unfold RootDecompPins492.Pins
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, closed_coherent, closed_incoherent,
    sites, primes, lambda2, lambda3, lambda5, lambda7, cof_good, line_good,
    line_bad, line_sign, path_coherent, path_incoherent, line_incoherent,
    path_card, pow_range, pow_threshold, ?_, ?_, ?_, rho_middle,
    tests_good, vcond_good, bad_root_others, bad_test1, vcond_bad⟩
  · norm_num [rootBox]
  · norm_num [rootBox]
  · simpa only [neg_div] using rho_e1 (1/5)

end RootDecompPinsProof492

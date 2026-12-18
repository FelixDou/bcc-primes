import HeadNonvac605
import H613Risk
namespace HeadV613
open Reg Count Dirty Engine EngineRoot Finset
variable (X : Data)
abbrev Band (i : Fin X.K) := {p : ℕ // p ∈ P X i}
noncomputable def lists (c : (i : Fin X.K) → Finset (Band X i)) : Finset (Site X) :=
  univ.sigma c
@[simp] lemma mem_lists (c : (i : Fin X.K) → Finset (Band X i)) (q : Site X) :
    q ∈ lists X c ↔ q.2 ∈ c q.1 := by simp [lists]
lemma lists_card (c : (i : Fin X.K) → Finset (Band X i)) (i : Fin X.K) :
    ((lists X c).filter (fun q => q.1 = i)).card = (c i).card := sigma_fibre c i
lemma lists_prod (c : (i : Fin X.K) → Finset (Band X i)) :
    (∏ q ∈ lists X c, val q) = ∏ i, ∏ p ∈ c i, p.val := by
  exact Finset.prod_sigma _ _ _
lemma lists_inter (c d : (i : Fin X.K) → Finset (Band X i)) :
    lists X c ∩ lists X d = lists X (fun i => c i ∩ d i) := by
  classical
  ext q
  simp
lemma lists_diff (c d : (i : Fin X.K) → Finset (Band X i)) :
    lists X c \ lists X d = lists X (fun i => c i \ d i) := by
  classical
  ext q
  simp
lemma lists_singleton (a : (i : Fin X.K) → Band X i) :
    lists X (fun i => {a i}) = univ.image (fun i => (⟨i,a i⟩ : Site X)) := by
  classical
  ext ⟨i,p⟩
  simp only [mem_lists, mem_singleton, mem_image, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨i, by cases h; rfl⟩
  · rintro ⟨j,h⟩
    cases h
    rfl
lemma inserted_inter {α : Type*} [DecidableEq α] (c : Finset α) (a b : α)
    (ha : a ∉ c) (hb : b ∉ c) (hab : a ≠ b) : insert b c ∩ insert a c = c := by
  ext p
  simp only [mem_inter, mem_insert]
  aesop
lemma inserted_diff {α : Type*} [DecidableEq α] (c : Finset α) (a b : α)
    (ha : a ∉ c) (hb : b ∉ c) (hab : a ≠ b) : insert a c \ insert b c = {a} := by
  ext p
  simp only [mem_sdiff, mem_insert, mem_singleton]
  aesop
structure ListPair where
  common : (i : Fin X.K) → Finset (Band X i)
  a : (i : Fin X.K) → Band X i
  b : (i : Fin X.K) → Band X i
  card : ∀ i, (common i).card = X.J
  a_new : ∀ i, a i ∉ common i
  b_new : ∀ i, b i ∉ common i
  different : ∀ i, a i ≠ b i
variable {X}
noncomputable def ListPair.left (F : ListPair X) : Finset (Site X) :=
  lists X fun i => insert (F.b i) (F.common i)
noncomputable def ListPair.right (F : ListPair X) : Finset (Site X) :=
  lists X fun i => insert (F.a i) (F.common i)
noncomputable def ListPair.core (F : ListPair X) : Finset (Site X) := lists X F.common
noncomputable def ListPair.d (F : ListPair X) : ℕ := ∏ q ∈ F.core, val q
noncomputable def ListPair.ap (F : ListPair X) : ℕ := ∏ i, (F.a i).val
noncomputable def ListPair.bp (F : ListPair X) : ℕ := ∏ i, (F.b i).val
lemma ListPair.left_valid (F : ListPair X) : IsG (setup X) F.left := by
  classical
  intro i
  change Fin X.K at i
  change ((lists X _).filter (fun q => q.1 = i)).card = X.J+1
  rw [lists_card]
  simp [F.b_new, F.card]
lemma ListPair.right_valid (F : ListPair X) : IsG (setup X) F.right := by
  classical
  intro i
  change Fin X.K at i
  change ((lists X _).filter (fun q => q.1 = i)).card = X.J+1
  rw [lists_card]
  simp [F.a_new, F.card]
lemma ListPair.inter_eq (F : ListPair X) : F.left ∩ F.right = F.core := by
  classical
  unfold ListPair.left ListPair.right ListPair.core
  rw [lists_inter]
  congr 1
  funext i
  exact inserted_inter _ _ _ (F.a_new i) (F.b_new i) (F.different i)
lemma ListPair.right_diff (F : ListPair X) :
    F.right \ F.left = lists X (fun i => {F.a i}) := by
  classical
  unfold ListPair.left ListPair.right
  rw [lists_diff]
  congr 1
  funext i
  exact inserted_diff _ _ _ (F.a_new i) (F.b_new i) (F.different i)
lemma ListPair.left_diff (F : ListPair X) :
    F.left \ F.right = lists X (fun i => {F.b i}) := by
  classical
  unfold ListPair.left ListPair.right
  rw [lists_diff]
  congr 1
  funext i
  exact inserted_diff _ _ _ (F.b_new i) (F.a_new i) (F.different i).symm
lemma ListPair.joined (F : ListPair X) : JoinedG X F.left F.right := by
  intro i
  rw [F.inter_eq]
  exact (lists_card X F.common i).trans (F.card i)
lemma ListPair.products (F : ListPair X) :
    DprodG X F.left F.right = F.d ∧ aprodG X F.left F.right = F.ap ∧
      bprodG X F.left F.right = F.bp := by
  classical
  constructor
  · simp only [DprodG, F.inter_eq, ListPair.d]
  constructor
  · rw [aprodG, F.right_diff, lists_prod]
    simp [ListPair.ap]
  · rw [bprodG, F.left_diff, lists_prod]
    simp [ListPair.bp]
lemma ListPair.omission (F : ListPair X) : IsOmission X F.left F.d := by
  classical
  refine ⟨fun i => ⟨i,F.b i⟩, ?_, ?_⟩
  · intro i
    exact ⟨by simp [ListPair.left], rfl⟩
  · rw [← lists_singleton, ListPair.left, lists_diff]
    have he : (fun i => insert (F.b i) (F.common i) \ {F.b i}) = F.common := by
      funext i
      ext p
      simp only [mem_sdiff, mem_insert, mem_singleton]
      have hn := F.b_new i
      aesop
    rw [he]
    rfl
lemma ListPair.d_pos (F : ListPair X) : 0 < F.d := by
  apply Finset.prod_pos
  intro q _
  exact (Finset.mem_filter.mp q.2.property).2.pos
lemma ListPair.ap_pos (F : ListPair X) : 0 < F.ap := by
  apply Finset.prod_pos
  intro i _
  exact (Finset.mem_filter.mp (F.a i).property).2.pos
lemma ListPair.bp_pos (F : ListPair X) : 0 < F.bp := by
  apply Finset.prod_pos
  intro i _
  exact (Finset.mem_filter.mp (F.b i).property).2.pos
lemma ListPair.left_prod (F : ListPair X) : (∏ q ∈ F.left, val q) = F.d*F.bp := by
  classical
  rw [ListPair.left, lists_prod]
  simp_rw [Finset.prod_insert (F.b_new _)]
  rw [Finset.prod_mul_distrib, mul_comm, ListPair.d, ListPair.core, lists_prod]
  rfl
lemma ListPair.right_prod (F : ListPair X) : (∏ q ∈ F.right, val q) = F.d*F.ap := by
  classical
  rw [ListPair.right, lists_prod]
  simp_rw [Finset.prod_insert (F.a_new _)]
  rw [Finset.prod_mul_distrib, mul_comm, ListPair.d, ListPair.core, lists_prod]
  rfl
lemma ListPair.left_dvd (F : ListPair X) (q : Site X) (hq : q ∈ F.left) :
    val q ∣ F.d*F.bp := by
  rw [← F.left_prod]
  exact Finset.dvd_prod_of_mem _ hq
lemma ListPair.right_dvd (F : ListPair X) (q : Site X) (hq : q ∈ F.right) :
    val q ∣ F.d*F.ap := by
  rw [← F.right_prod]
  exact Finset.dvd_prod_of_mem _ hq
end HeadV613

import RootModelPath479

namespace ModelPath484
open Classical Reg Count Dirty Engine Matrix
set_option maxHeartbeats 1000000

noncomputable def ind (P : Prop) : ℂ := if P then 1 else 0

@[simp] lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
@[simp] lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

variable (D : Setup) {κ : Type} [Fintype κ]

noncomputable def used (G : κ → Finset D.S) : Finset D.S :=
  Finset.univ.biUnion G

def coherent (G : κ → Finset D.S) (z : κ → D.Pos) : Prop :=
  ∀ i j q, q ∈ G i → q ∈ G j → D.line (z i) q = D.line (z j) q

def pinned (G : κ → Finset D.S) (z : κ → D.Pos) (ω : Omega D) : Prop :=
  ∀ i q, q ∈ G i → ω q = D.line (z i) q

lemma indicator_forall (ω : Omega D) (b : (q : D.S) → D.L q → Prop) :
    ind (∀ q, b q (ω q)) = ∏ q : D.S, ind (b q (ω q)) := by
  by_cases h : ∀ q, b q (ω q)
  · simp [h]
  · rw [ind_neg h]
    push_neg at h
    obtain ⟨q, hq⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ind_neg hq)

lemma pinned_coherent (G : κ → Finset D.S) (z : κ → D.Pos) (ω : Omega D)
    (h : pinned D G z ω) : coherent D G z := by
  intro i j q hi hj
  exact (h i q hi).symm.trans (h j q hj)

lemma line_average (G : κ → Finset D.S) (z : κ → D.Pos) :
    (Fintype.card (Omega D) : ℂ)⁻¹ * (∑ ω : Omega D, ind (pinned D G z ω)) =
      ind (coherent D G z) * ∏ q ∈ used D G, (n D q : ℂ)⁻¹ := by
  by_cases hc : coherent D G z
  · rw [ind_pos hc, one_mul]
    have hsum : (∑ ω : Omega D, ind (pinned D G z ω)) =
        ∏ q : D.S, if q ∈ used D G then (1 : ℂ) else n D q := by
      calc
        _ = ∑ ω : Omega D, ∏ q : D.S,
            ind (∀ i, q ∈ G i → ω q = D.line (z i) q) := by
          apply Finset.sum_congr rfl
          intro ω hω
          have he : pinned D G z ω = (∀ q, ∀ i, q ∈ G i → ω q = D.line (z i) q) :=
            propext forall_comm
          rw [he]
          exact indicator_forall D ω (fun q v => ∀ i, q ∈ G i → v = D.line (z i) q)
        _ = ∏ q : D.S, ∑ v : D.L q,
            ind (∀ i, q ∈ G i → v = D.line (z i) q) :=
          (Fintype.prod_sum (fun (q : D.S) (v : D.L q) =>
            ind (∀ i, q ∈ G i → v = D.line (z i) q))).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro q hq
          by_cases hused : q ∈ used D G
          · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hused
            have hv : ∀ v : D.L q, (∀ j, q ∈ G j → v = D.line (z j) q) ↔
                v = D.line (z i) q := by
              intro v
              constructor
              · intro h; exact h i hqi
              · intro h j hj; exact h.trans (hc i j q hqi hj)
            simp [ind, hv, hused]
          · have hnone : ∀ i, q ∉ G i := by
              intro i hi
              exact hused (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
            simp [ind, hnone, hused, n]
    rw [hsum]
    have hcard : (Fintype.card (Omega D) : ℂ) = ∏ q : D.S, (n D q : ℂ) := by
      simp [Omega, n, Nat.cast_prod]
    rw [hcard, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ q : D.S, if q ∈ used D G then (n D q : ℂ)⁻¹ else 1 := by
        apply Finset.prod_congr rfl
        intro q hq
        have hn : (n D q : ℂ) ≠ 0 := by
          exact_mod_cast (Fintype.card_ne_zero (α := D.L q))
        by_cases h : q ∈ used D G <;> simp [h, hn]
      _ = _ := by simp
  · have hp : ∀ ω : Omega D, ¬ pinned D G z ω := by
      intro ω hω
      exact hc (pinned_coherent D G z ω hω)
    simp [hp, hc]

end ModelPath484

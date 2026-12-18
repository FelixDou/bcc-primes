import MassBijection593

namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators
open Classical

theorem reciprocal_common {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) :
    1 / (DprodG X (gset z) (hset z) : ℂ) =
      ((∏ i, ∏ p ∈ ts z i, (1 : ℝ) / p : ℝ) : ℂ) := by
  rw [product_common hv]
  push_cast
  simp only [one_div, Finset.prod_inv_distrib]

theorem sum_pair_subtype {A B : Type} [Fintype A] [Fintype B]
    (p : A → B → Prop) [Fintype {ab : A × B // p ab.1 ab.2}] (f : A → B → ℂ) :
    (∑ z : {ab : A × B // p ab.1 ab.2}, f z.1.1 z.1.2) =
      ∑ a, ∑ b, if p a b then f a b else 0 := by
  classical
  rw [← Finset.sum_subtype (p := fun ab : A × B => p ab.1 ab.2)
    (Finset.univ.filter (fun ab => p ab.1 ab.2)) (fun _ => by simp)
    (fun ab => f ab.1 ab.2)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]

noncomputable def sourceTerm (X : Data) (F : ℕ → ℕ → ℂ)
    (G H : Finset (Site X)) : ℂ :=
  (1 / (DprodG X G H : ℂ)) * F (aprodG X G H) (bprodG X G H)

theorem sum_joined (X : Data) (F : ℕ → ℕ → ℂ) :
    (∑ z : Joined X, sourceTerm X F z.1.1 z.1.2) =
    ∑ G ∈ Finset.univ.filter (fun G : Finset (Site X) => IsG (setup X) G),
      ∑ H ∈ Finset.univ.filter (fun H : Finset (Site X) =>
        IsG (setup X) H ∧ JoinedG X G H), sourceTerm X F G H := by
  classical
  rw [sum_pair_subtype (fun G H : Finset (Site X) =>
    IsG (setup X) G ∧ IsG (setup X) H ∧ JoinedG X G H) (sourceTerm X F)]
  erw [Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hG : IsG (setup X) G
  · simp only [hG, true_and, ite_true]
    apply Finset.sum_congr rfl
    intro H _
    by_cases h : IsG (setup X) H ∧ JoinedG X G H
    · simp [h]
    · simp [h]
  · simp [hG]

noncomputable def targetTerm {X : Data} (F : ℕ → ℕ → ℂ) (z : Target X) : ℂ :=
  ((∏ i, ∏ p ∈ ts z i, (1 : ℝ) / p : ℝ) : ℂ) * F (aval (ta z)) (aval (tb z))

theorem sum_choices (X : Data) (a b : Tup X) (c : ℂ) :
    (∑ S : (i : Fin X.K) → ↥(choices X a b i),
      ((∏ i, ∏ p ∈ (S i).1, (1 : ℝ) / p : ℝ) : ℂ) * c) =
    ((∏ i, ∑ S ∈ choices X a b i, ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * c := by
  classical
  have hs : (∑ S : (i : Fin X.K) → ↥(choices X a b i),
      ∏ i, ∏ p ∈ (S i).1, (1 : ℝ) / p) =
      ∏ i, ∑ S ∈ choices X a b i, ∏ p ∈ S, (1 : ℝ) / p := by
    rw [← Fintype.prod_sum (fun (i : Fin X.K) (S : ↥(choices X a b i)) =>
      ∏ p ∈ S.1, (1 : ℝ) / p)]
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.sum_coe_sort (choices X a b i) (fun S => ∏ p ∈ S, (1 : ℝ) / p)
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs]

theorem sum_target (X : Data) (hv : Function.Injective (val (X := X)))
    (F : ℕ → ℕ → ℂ) :
    (∑ z : Target X, targetTerm F z) =
    ∑ a : Tup X, ∑ b : Tup X, if Nat.Coprime (aval a) (aval b) then
      ((∏ i : Fin X.K,
        ∑ S ∈ (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) * F (aval a) (aval b)
    else 0 := by
  classical
  rw [Fintype.sum_sigma]
  simp only [targetTerm, ta, tb, ts]
  simp_rw [sum_choices]
  rw [sum_pair_subtype (fun a b : Tup X => ∀ i, (a i).1 ≠ (b i).1)
    (fun a b => ((∏ i, ∑ S ∈ choices X a b i, ∏ p ∈ S, (1 : ℝ) / p : ℝ) : ℂ) *
      F (aval a) (aval b))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [coprime_iff X hv, choices]
  by_cases h : ∀ i, (a i).1 ≠ (b i).1
  · simp [h]
  · simp

theorem joinedTupleMass : JoinedTupleMass := by
  classical
  intro X F hv
  change Function.Injective (val (X := X)) at hv
  calc
    _ = ∑ z : Joined X, sourceTerm X F z.1.1 z.1.2 := (sum_joined X F).symm
    _ = ∑ z : Target X, targetTerm F z := by
      symm
      apply Fintype.sum_equiv (dataEquiv hv)
      intro z
      change targetTerm F z = sourceTerm X F (gset z) (hset z)
      dsimp only [sourceTerm, targetTerm]
      rw [reciprocal_common hv, product_a hv, product_b hv]
    _ = _ := sum_target X hv F

end Mass593

import BCCTransferStatement
import BCCCofactor

/-!
# A public formulation of the cofactor input

The proof expands out the tuple type, the multiplicative extension of
the mask, the shift, and the Cramér model. Only a triangle inequality is
needed to allow arbitrary bounded real weights on the outer cofactor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace BCC.Transfer
open Finset Moduli2Aux1517
open scoped Classical

@[reducible] noncomputable def table {K : ℕ} (c : ℝ) (v : Fin K → ℝ) : Dirty.Data :=
  ⟨K,0,fun i => band c (v i),v,0,BNonVacProof.onePosition,BNonVacProof.oneCompanion⟩

lemma mem {K : ℕ} {c : ℝ} {v : Fin K → ℝ} {i : Fin K} (p : ℕ) :
    p ∈ Dirty.P (table c v) i ↔ p ∈ band c (v i) := by
  simp only [Dirty.P,band,mem_filter]
  tauto

noncomputable def ξ := Cofactor.mask (fun p => p % 4 = 3)

private lemma restrict (P Q : Prop) [Decidable P] [Decidable Q] (z : ℝ) :
    (if Q then (if P then (1:ℂ) else 0) * (z:ℂ) else 0) =
      ((if P ∧ Q then z else 0 : ℝ) : ℂ) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma expand {K : ℕ} (c : ℝ) (v : Fin K → ℝ) (x w : ℝ) (h : ℕ) :
    (inner c v x w h : ℂ) =
      ThmCof.Sh (table c v) (EngineEnd.sig ξ)
        (fun n => ((ArithmeticFunction.vonMangoldt n - Cof2.Lw w n : ℝ) : ℂ)) 2 x h := by
  let e : ((i : Fin (table c v).K) → {p : ℕ // p ∈ Dirty.P (table c v) i}) ≃
      Moduli2Sum1522.Tuples K c v :=
    Equiv.piCongrRight fun _ => Equiv.subtypeEquivRight mem
  simp only [ThmCof.Sh,inner,Complex.ofReal_sum]
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro u
  have hav : TypeI.av u = tupleProd (e u) := rfl
  rw [hav, ξ, Cofactor.mask_sig]
  have eq : model = Cof2.Lw := rfl
  simp only [tupleProd,eq]
  exact restrict _ _ _

theorem transfer (hc : ThmCof.Std2Body) : Estimate := by
  intro A hA
  obtain ⟨B,hB⟩ := hc A hA
  refine ⟨B,?_⟩
  intro c κ θ hc hθ hθ2 hκ hκθ hκ3
  obtain ⟨K,hK,hB'⟩ := hB c κ θ hc hθ hθ2 hκ hκθ hκ3
  obtain ⟨C,x₀,hC⟩ := hB' 2 (by norm_num)
  refine ⟨K,hK,C,x₀,?_⟩
  intro x hx t ht v hθw w hw hw' γ hγ
  have hξ : ∀ p, ‖ξ p‖ ≤ 1 := by
    intro p
    unfold ξ Cofactor.mask
    split_ifs <;> simp
  have h := hC x hx (table c v) rfl ξ w ⟨fun _ => rfl, ⟨t,ht,fun _ => rfl⟩, hθw⟩ hξ hw hw'
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ h)
  apply sum_le_sum
  intro n _
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hγ n)).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,expand]

end BCC.Transfer

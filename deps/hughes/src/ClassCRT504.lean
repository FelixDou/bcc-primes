import ClassBase504
import RootClassAlgebra479
import EnginePosIVCount
import ClassSL504
namespace ClassCRT504
open Classical Reg Count Dirty Engine EngineRoot RootDecomp479 Matrix

lemma pairwise_coprime (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) :
    Pairwise (fun a b : Sp => Nat.Coprime a.val b.val) := by
  intro a b hab
  exact (h a.val a.property).coprime_iff_not_dvd.mpr (fun hd =>
    hab (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (h a.val a.property) (h b.val b.property)).mp hd)))

noncomputable def crtRingOf {ι : Type} [Fintype ι] (a : ι → ℕ) (S : ℕ)
    (hS : S = ∏ i,a i) (h : Pairwise (fun i j => Nat.Coprime (a i) (a j))) :
    ZMod S ≃+* ((i : ι) → ZMod (a i)) := by
  subst S
  exact ZMod.prodEquivPi a h

lemma crtRingOf_apply {ι : Type} [Fintype ι] (a : ι → ℕ) (S : ℕ) [NeZero S]
    (hS : S = ∏ i,a i) (h : Pairwise (fun i j => Nat.Coprime (a i) (a j)))
    (x : ZMod S) (i : ι) : crtRingOf a S hS h x i = (x.val : ZMod (a i)) := by
  subst S
  simp only [crtRingOf,ZMod.prodEquivPi_apply,ZMod.castHom_apply,ZMod.cast_eq_val]

noncomputable def crtRing (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime) :
    ZMod (modulus Sp) ≃+* ((p : Sp) → ZMod p.val) :=
  crtRingOf (fun p : Sp => p.val) (modulus Sp)
    (Finset.prod_coe_sort Sp (fun p : ℕ => p)).symm (pairwise_coprime Sp h)

lemma crtRing_apply (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime)
    (x : ZMod (modulus Sp)) (p : Sp) :
    crtRing Sp h x p = (x.val : ZMod p.val) := by
  letI : NeZero (modulus Sp) := ⟨(ClassBase504.modulus_pos Sp h).ne'⟩
  exact crtRingOf_apply _ _ _ _ x p

noncomputable def slPi {ι : Type} (R : ι → Type) [∀ i, CommRing (R i)] :
    SpecialLinearGroup (Fin 2) (∀ i, R i) ≃ (∀ i, SpecialLinearGroup (Fin 2) (R i)) where
  toFun A i := ⟨Matrix.of (fun j k => (A.val j k) i), by
    rw [Matrix.det_fin_two]
    change (A.val 0 0 i)*(A.val 1 1 i)-(A.val 0 1 i)*(A.val 1 0 i)=1
    have h := congrFun A.property i
    simpa only [Matrix.det_fin_two,Pi.sub_apply,Pi.mul_apply,Pi.one_apply] using h⟩
  invFun A := ⟨Matrix.of (fun j k i => (A i).val j k), by
    rw [Matrix.det_fin_two]
    change (fun i => (A i).val 0 0*(A i).val 1 1-(A i).val 0 1*(A i).val 1 0) = (fun _ => 1)
    funext i
    simpa only [Matrix.det_fin_two] using (A i).property⟩
  left_inv A := by ext j k i; rfl
  right_inv A := by funext i; ext j k; rfl

noncomputable def crtSL (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) :
    SpecialLinearGroup (Fin 2) (ZMod (modulus Sp)) ≃
      (∀ p : Sp, SpecialLinearGroup (Fin 2) (ZMod p.val)) :=
  (ClassSL504.slCongr (crtRing Sp h)).trans (slPi _)

lemma crtSL_entry (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime)
    (g : SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) (p : Sp) (i j : Fin 2) :
    crtSL Sp h g p i j = ((g i j).val : ZMod p.val) :=
  crtRing_apply Sp h _ p

lemma class_condition (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) (ν : ℤ)
    (lam : (p : ℕ) → Option (ZMod p))
    (g : SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) :
    g ∈ classes Sp ν lam ↔ ∀ p : Sp, ellSL p.val ν (crtSL Sp h g p) = lam p.val := by
  simp only [classes,Set.mem_setOf_eq,ellSL,lineZ,ellP,lineP,Int.cast_mul,Int.cast_natCast,
    crtSL_entry]
  exact ⟨fun hg p => hg p.val p.property,fun hg p hp => hg ⟨p,hp⟩⟩

noncomputable def crtClasses (Sp : Finset ℕ) (h : ∀ p ∈ Sp, p.Prime) (ν : ℤ)
    (lam : (p : ℕ) → Option (ZMod p)) :
    classes Sp ν lam ≃ (∀ p : Sp,
      {g : SpecialLinearGroup (Fin 2) (ZMod p.val) // ellSL p.val ν g = lam p.val}) :=
  (Equiv.subtypeEquiv (crtSL Sp h) (class_condition Sp h ν lam)).trans
    Equiv.subtypePiEquivPi

lemma classes_card (Sp : Finset ℕ) (ν : ℤ) (lam : (p : ℕ) → Option (ZMod p))
    (h : ∀ p ∈ Sp, p.Prime ∧ ¬ (p : ℤ) ∣ ν) :
    Nat.card (classes Sp ν lam) = ∏ p ∈ Sp,p*(p-1) := by
  rw [Nat.card_congr (crtClasses Sp (fun p hp => (h p hp).1) ν lam),Nat.card_pi]
  trans ∏ p : Sp,p.val*(p.val-1)
  · apply Finset.prod_congr rfl
    intro p _
    letI : Fact p.val.Prime := ⟨(h p.val p.property).1⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact EnginePosIVCount.count p.val ν (h p.val p.property).2 (lam p.val)
  · exact Finset.prod_coe_sort Sp (fun p : ℕ => p*(p-1))

lemma group_card (Sp : Finset ℕ) (h : ∀ p ∈ Sp,p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (modulus Sp))) =
      ∏ p ∈ Sp,p*(p^2-1) := by
  rw [Nat.card_congr (crtSL Sp h),Nat.card_pi]
  trans ∏ p : Sp,p.val*(p.val^2-1)
  · apply Finset.prod_congr rfl
    intro p _
    exact ClassSL504.card_sl_prime (h p.val p.property)
  · exact Finset.prod_coe_sort Sp (fun p : ℕ => p*(p^2-1))

end ClassCRT504

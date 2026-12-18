import TypeIPins

namespace PinsProof893
open Dirty TypeI Finset

lemma tauOne893 (n : ℕ) (hn : 1 ≤ n) : tau 1 n = 1 := by
  simpa [tau] using ArithmeticFunction.zeta_apply_ne (by omega : n ≠ 0)

lemma tauTwo893 (n : ℕ) (_hn : 1 ≤ n) : tau 2 n = n.divisors.card := by
  rw [tau, pow_two, ArithmeticFunction.zeta_mul_apply]
  calc ∑ i ∈ n.divisors, ArithmeticFunction.zeta i = ∑ _i ∈ n.divisors, 1 := by
        apply sum_congr rfl
        intro i hi
        exact ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Nat.pos_of_mem_divisors hi))
    _ = n.divisors.card := by simp

lemma singletonFb893 (X : Data) (r : Fin X.K → ℕ)
    (hr : ∀ i, (r i).Prime) (hb : ∀ i, X.band i = {r i})
    (ξ γ : ℕ → ℂ) (N : ℕ) :
    Fb X ξ γ N = if (∏ i, r i) ∣ N then ξ (∏ i, r i) * γ (N / ∏ i, r i) else 0 := by
  classical
  let b : (i : Fin X.K) → {p : ℕ // p ∈ P X i} :=
    fun i => ⟨r i, by simp [P, hb i, hr i]⟩
  have ha (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) (i : Fin X.K) :
      (a i).val = r i := by
    have hm := (mem_filter.mp (a i).property).1
    simpa [hb i] using hm
  have heq (a : (i : Fin X.K) → {p : ℕ // p ∈ P X i}) : a = b := by
    funext i
    apply Subtype.ext
    exact ha a i
  have hu : (univ : Finset ((i : Fin X.K) → {p : ℕ // p ∈ P X i})) = {b} := by
    ext a
    simp [heq a]
  have hav : av b = ∏ i, r i := by rfl
  simp only [Fb, hu, sum_singleton, hav]

lemma oneBand893 (X : Data) (p : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hK : X.K = 1) (hp : p.Prime) (hb : ∀ i : Fin X.K, X.band i = {p}) :
    Fb X ξ γ N = if p ∣ N then ξ p * γ (N / p) else 0 := by
  simpa [hK] using singletonFb893 X (fun _ => p) (fun _ => hp) hb ξ γ N

lemma injectiveAv893 (X : Data) (x θ f : ℝ) (hB : Bands X x θ f) :
    Function.Injective (av (X := X)) := by
  classical
  intro a b hab
  funext i
  apply Subtype.ext
  have hp : ((a i).val).Prime := (mem_filter.mp (a i).property).2
  have hd : (a i).val ∣ ∏ j, (b j).val := by
    change (a i).val ∣ av b
    rw [← hab]
    exact dvd_prod_of_mem (fun j => (a j).val) (mem_univ i)
  obtain ⟨j, _hj, hdj⟩ := (hp.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hd
  have hq : ((b j).val).Prime := (mem_filter.mp (b j).property).2
  have he : (a i).val = (b j).val := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdj
  have hij : i = j := by
    by_contra hne
    exact (Finset.disjoint_left.mp (hB.2.1 i j hne)) (a i).property (he.symm ▸ (b j).property)
  subst j
  exact he

lemma vrOne893 (Q N : ℕ) (hQ : 1 ≤ Q) :
    Vr Q (fun y => if y = 1 then 1 else 0) 1 N = 1 := by
  classical
  unfold Vr
  rw [sum_eq_single 1]
  · simp
  · intro b _hb hne
    simp [hne]
  · intro hn
    exact (hn (by simp [hQ])).elim

lemma floorRead893 (t : ℝ) (y : ℕ) : y ∈ Icc 1 ⌊t⌋₊ ↔ 1 ≤ y ∧ (y : ℝ) ≤ t := by
  rw [mem_Icc]
  constructor
  · rintro ⟨hy, ht⟩
    exact ⟨hy, (Nat.le_floor_iff' (by omega : y ≠ 0)).mp ht⟩
  · rintro ⟨hy, ht⟩
    exact ⟨hy, (Nat.le_floor_iff' (by omega : y ≠ 0)).mpr ht⟩

lemma floorEmpty893 (t : ℝ) (ht : t < 1) : Icc 1 ⌊t⌋₊ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy1, hyt⟩ := (floorRead893 t y).mp hy
  have : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  linarith

lemma rangeRead893 (t : ℝ) (j : ℕ) : j ∈ range ⌊t⌋₊ ↔ (j : ℝ) + 1 ≤ t := by
  rw [mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff' (by omega : j + 1 ≠ 0)]
  simp

lemma signedCast893 (r : ℕ) (ψ : DirichletCharacter ℂ r) (ν : ℤ) (N : ℕ)
    (h : (N : ℤ) ≡ ν [ZMOD (r : ℤ)]) : ψ (ν : ZMod r) = ψ (N : ZMod r) := by
  have hc := (ZMod.intCast_eq_intCast_iff (N : ℤ) ν r).mpr h
  simpa using congrArg ψ hc.symm

lemma conjugate893 (j : ℕ) (ψ : DirichletCharacter ℂ (j + 1)) (ν : ℤ)
    (h : Int.gcd ν (j + 1) = 1) :
    (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) * ψ (ν : ZMod (j + 1)) = 1 := by
  have hu : IsUnit (ν : ZMod (j + 1)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
    exact h
  rw [show (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) = ψ⁻¹ (ν : ZMod (j + 1)) from
    MulChar.star_apply' ψ _]
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]

lemma twoPrimeBand893 (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hK : X.K = 1) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hb : ∀ i : Fin X.K, X.band i = {p, q}) :
    Fb X ξ γ N = (if p ∣ N then ξ p * γ (N / p) else 0) +
      (if q ∣ N then ξ q * γ (N / q) else 0) := by
  classical
  let i0 : Fin X.K := ⟨0, by omega⟩
  let ap : (i : Fin X.K) → {r : ℕ // r ∈ P X i} :=
    fun i => ⟨p, by simp [P, hb i, hp]⟩
  let aq : (i : Fin X.K) → {r : ℕ // r ∈ P X i} :=
    fun i => ⟨q, by simp [P, hb i, hq]⟩
  have ha (a : (i : Fin X.K) → {r : ℕ // r ∈ P X i}) : a = ap ∨ a = aq := by
    have hm : (a i0).val = p ∨ (a i0).val = q := by
      have hm := (mem_filter.mp (a i0).property).1
      simpa [hb i0] using hm
    rcases hm with hm | hm
    · left
      funext i
      have hi : i = i0 := Fin.ext (by have := i.isLt; simp only [i0]; omega)
      subst i
      exact Subtype.ext hm
    · right
      funext i
      have hi : i = i0 := Fin.ext (by have := i.isLt; simp only [i0]; omega)
      subst i
      exact Subtype.ext hm
  have hne : ap ≠ aq := by
    intro he
    exact hpq (congrArg (fun a => (a i0).val) he)
  have hu : (univ : Finset ((i : Fin X.K) → {r : ℕ // r ∈ P X i})) = {ap, aq} := by
    ext a
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact ha a
  have hap : av ap = p := by simp [av, ap, hK]
  have haq : av aq = q := by simp [av, aq, hK]
  simp [Fb, hu, hne, hap, haq]

lemma twoBands893 (X : Data) (p q : ℕ) (ξ γ : ℕ → ℂ) (N : ℕ)
    (hK : X.K = 2) (hp : p.Prime) (hq : q.Prime)
    (hb : ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then {p} else {q}) :
    Fb X ξ γ N = if p * q ∣ N then ξ (p * q) * γ (N / (p * q)) else 0 := by
  classical
  let r : Fin X.K → ℕ := fun i => if (i : ℕ) = 0 then p else q
  have hr : ∀ i, (r i).Prime := by intro i; dsimp [r]; split_ifs <;> assumption
  have hbr : ∀ i, X.band i = {r i} := by
    intro i
    rw [hb i]
    dsimp [r]
    split_ifs <;> rfl
  have he : (∏ i, r i) = p * q := by
    calc (∏ i, r i) = ∏ i : Fin 2, (if (i : ℕ) = 0 then p else q) := by
           exact Fintype.prod_equiv (finCongr hK) r (fun i : Fin 2 => if (i : ℕ) = 0 then p else q) (by intro i; rfl)
         _ = p * q := by simp [Fin.prod_univ_succ]
  simpa [he] using singletonFb893 X r hr hbr ξ γ N

lemma levelTwo893 (χ : DirichletCharacter ℂ 2) : χ.conductor = 1 := by
  have he : χ = 1 := by
    ext a
    have ha : a = 1 := by
      apply Units.ext
      have : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
      exact this a
    subst a
    simp
  rw [he, DirichletCharacter.conductor_one]

lemma nontrivialThree893 : ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 := by
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (by decide : (2 : ZMod 3) ≠ 1)
  refine ⟨χ, ?_⟩
  intro he
  apply hχ
  rw [he]
  apply MulChar.one_apply
  exact (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)

lemma conductorThreeSix893 (χ : DirichletCharacter ℂ 3) (hχ : χ ≠ 1) :
    χ.conductor = 3 ∧
      (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).conductor = 3 ∧
      ¬ (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).IsPrimitive := by
  have hd := DirichletCharacter.conductor_dvd_level χ
  have hn : χ.conductor ≠ 1 := by
    intro he
    exact hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he)
  have hc : χ.conductor = 3 := (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd |>.resolve_left hn
  have h6 : (DirichletCharacter.changeLevel (by norm_num : (3 : ℕ) ∣ 6) χ).conductor = 3 := by
    rw [DirichletCharacter.conductor_changeLevel, hc]
  refine ⟨hc, h6, ?_⟩
  rw [DirichletCharacter.isPrimitive_def, h6]
  norm_num

lemma tauAtOne893 (k : ℕ) : tau k 1 = 1 := by
  induction k with
  | zero => simp [tau]
  | succ k ih => simpa [tau, pow_succ, ArithmeticFunction.mul_apply_one] using ih

lemma tauThreeFour893 : tau 3 4 = 6 := by
  decide

lemma reciprocalSqrt893 (f : ℝ) (hf : 0 < f) : f ^ (-(1 / 2 : ℝ)) = (Real.sqrt f)⁻¹ := by
  rw [Real.rpow_neg hf.le, Real.sqrt_eq_rpow]

lemma goal893 : TypeIPins.GoalPins := by
  refine ⟨tauOne893, tauTwo893, ?_, ?_, ?_, ?_, oneBand893, injectiveAv893, vrOne893⟩
  · intro k
    exact ArithmeticFunction.map_zero
  · intro j χ
    exact DirichletCharacter.isPrimitive_def χ
  · intro j
    exact DirichletCharacter.conductor_one
  · intro ψ
    have he := DirichletCharacter.level_one ψ
    refine ⟨he, ?_, ?_, ?_⟩
    · rw [he]
      exact DirichletCharacter.isPrimitive_one_level_one
    · intro N
      have hc : (N : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [hc, map_one]
    · intro ν
      have hc : (ν : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [hc, map_one]

lemma reading893 : TypeIPins.ReadPins := by
  refine ⟨floorRead893, floorEmpty893, rangeRead893, signedCast893, ?_, conjugate893,
    twoPrimeBand893, twoBands893, levelTwo893, nontrivialThree893, conductorThreeSix893,
    tauAtOne893, tauThreeFour893, ?_, reciprocalSqrt893⟩
  · decide
  · intro t k
    exact Real.rpow_natCast t k

theorem pins893 : TypeIPins.Pins := ⟨goal893, reading893⟩

end PinsProof893

import RootcountN
import RCCoreDefs
import RCSwapDefs
import RCRuBridge
import RCCanonicalRu
import RootcountDefs
import RootcountK
open scoped BigOperators

section CopiedSLCardProof

open Matrix

namespace RootcountSL

/-- SL(2,-) transported along a ring isomorphism. -/
def slCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    SpecialLinearGroup (Fin 2) R ≃ SpecialLinearGroup (Fin 2) S where
  toFun A := SpecialLinearGroup.map e.toRingHom A
  invFun B := SpecialLinearGroup.map e.symm.toRingHom B
  left_inv A := by
    ext i j
    simp
  right_inv B := by
    ext i j
    simp

/-- The entrywise pairing of two determinant-one matrices has determinant one. -/
theorem det_pair {R S : Type*} [CommRing R] [CommRing S]
    (B : SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S) :
    (Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j)).det = 1 := by
  have h1 := B.1.2
  have h2 := B.2.2
  rw [Matrix.det_fin_two] at h1 h2 ⊢
  ext
  · simpa using h1
  · simpa using h2

/-- SL(2, R × S) is SL(2,R) × SL(2,S) as a set. -/
def slProd (R S : Type*) [CommRing R] [CommRing S] :
    SpecialLinearGroup (Fin 2) (R × S) ≃
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S where
  toFun A := (SpecialLinearGroup.map (RingHom.fst R S) A,
    SpecialLinearGroup.map (RingHom.snd R S) A)
  invFun B := ⟨Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j), det_pair B⟩
  left_inv A := by
    ext i j <;> simp
  right_inv B := by
    rcases B with ⟨B1, B2⟩
    ext i j <;> rfl

/-- Multiplicativity of #SL(2, ZMod -) on coprime moduli (Chinese remainder theorem). -/
theorem card_sl_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (m * n))) =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod m)) *
        Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) := by
  rw [Nat.card_congr (slCongr (ZMod.chineseRemainder h)), Nat.card_congr (slProd _ _),
    Nat.card_prod]

/-- #SL(2, F_p) = p (p^2 - 1). -/
theorem card_sl_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hp2 := hp.two_le
  have hp1 : 0 < p - 1 := by omega
  apply Nat.div_eq_of_eq_mul_left hp1
  have hsub : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub, mul_one, sq]
  rw [hsub]
  ring

theorem card_sl_prime_real {p : ℕ} (hp : p.Prime) :
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) =
      (p : ℝ) ^ 3 * (1 - ((p : ℝ) ^ 2)⁻¹) := by
  rw [card_sl_prime hp]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast [Nat.cast_sub h1]
  field_simp

theorem card_sl_one : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 1)) = 1 := by
  let _ : Unique (SpecialLinearGroup (Fin 2) (ZMod 1)) :=
    { default := 1, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
  simp

theorem slFactor_one : Rootcount.slFactor 1 = 1 := by
  simp [Rootcount.slFactor]

theorem slFactor_prime_mul {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hpa : ¬p ∣ a) :
    Rootcount.slFactor (p * a) = (1 - ((p : ℝ) ^ 2)⁻¹) * Rootcount.slFactor a := by
  unfold Rootcount.slFactor
  rw [Nat.primeFactors_mul hp.ne_zero ha, hp.primeFactors, Finset.prod_union, Finset.prod_singleton]
  rw [Finset.disjoint_singleton_left]
  intro hmem
  exact hpa (Nat.dvd_of_mem_primeFactors hmem)

theorem slCard_aux (S : ℕ) : Squarefree S →
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ) = (S : ℝ) ^ 3 * Rootcount.slFactor S := by
  induction S using Nat.recOnPrimePow with
  | zero =>
    intro h
    exact absurd h not_squarefree_zero
  | one =>
    intro _
    rw [card_sl_one, slFactor_one]
    norm_num
  | prime_pow_mul a p n hp hpa hn ih =>
    intro hsq
    have hn1 : n = 1 := by
      by_contra hne
      have h2 : 2 ≤ n := by omega
      have hdvd : p * p ∣ p ^ n * a := by
        refine Dvd.dvd.mul_right ?_ a
        rw [← sq]
        exact pow_dvd_pow p h2
      exact hp.not_isUnit (hsq p hdvd)
    subst hn1
    rw [pow_one] at hsq ⊢
    have ha : Squarefree a := Squarefree.of_mul_right hsq
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact not_squarefree_zero ha
    have hcop : p.Coprime a := (Nat.Prime.coprime_iff_not_dvd hp).2 hpa
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [card_sl_mul hcop, Nat.cast_mul, card_sl_prime_real hp, ih ha,
      slFactor_prime_mul hp ha0 hpa]
    push_cast
    ring

theorem slCard : Rootcount.SLCard := fun S hS => slCard_aux S hS

end RootcountSL

end CopiedSLCardProof

section CopiedFiniteRootsProof455

/-! unit : proof of n70 `(∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)`.
Every root (u,c,v,d) lies in the box
 1 ≤ u ≤ ⌈16A⌉, 0 ≤ c ≤ ⌈16A⌉, 1 ≤ v ≤ ⌈16B⌉, 1 ≤ d ≤ ⌈16B⌉,
since u/A ≤ 16, v/B ≤ 16 (only the upper bounds of I1, I2 ⊆ [1,16] are used),
c < u, and u*d = 1 + c*v with 0 ≤ c ≤ u-1, v ≥ 1 gives 1 ≤ d ≤ v. -/

namespace RootcountCPlan

theorem finiteRoots_proof : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) := by
  intro A B hA hB S g0 I1 I2 I3 hI1 hI2
  have finiteBox :=
    (Set.finite_Icc (1 : ℤ) ⌈16 * A⌉).prod
      ((Set.finite_Icc (0 : ℤ) ⌈16 * A⌉).prod
        ((Set.finite_Icc (1 : ℤ) ⌈16 * B⌉).prod
          (Set.finite_Icc (1 : ℤ) ⌈16 * B⌉)))
  refine finiteBox.subset ?_
  rintro ⟨u, c, v, d⟩ hroot
  obtain ⟨hu, hv, hc, hcu, hdet, huI, hvI, -, -, -, -, -⟩ := hroot
  dsimp only at hu hv hc hcu hdet huI hvI
  -- real upper bounds from I1, I2 ⊆ [1,16]
  have huR : (u : ℝ) ≤ 16 * A := (div_le_iff₀ hA).mp (hI1 huI).2
  have hvR : (v : ℝ) ≤ 16 * B := (div_le_iff₀ hB).mp (hI2 hvI).2
  have huU : u ≤ ⌈16 * A⌉ := by
    have h : (u : ℝ) ≤ ((⌈16 * A⌉ : ℤ) : ℝ) := huR.trans (Int.le_ceil (16 * A))
    exact_mod_cast h
  have hvV : v ≤ ⌈16 * B⌉ := by
    have h : (v : ℝ) ≤ ((⌈16 * B⌉ : ℤ) : ℝ) := hvR.trans (Int.le_ceil (16 * B))
    exact_mod_cast h
  -- integer bounds on d from the determinant u*d - c*v = 1
  have hdet' : u * d = 1 + c * v := by linarith
  have hcv : 0 ≤ c * v := mul_nonneg hc (by omega)
  have hd1 : 1 ≤ d := by
    by_contra hnot
    have hd0 : d ≤ 0 := by omega
    have : u * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hd0
    linarith
  have hcv' : c * v ≤ (u - 1) * v := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hdv : d ≤ v := by
    by_contra hnot
    have hvd : v + 1 ≤ d := by omega
    have : u * (v + 1) ≤ u * d := mul_le_mul_of_nonneg_left hvd (by omega)
    nlinarith
  exact ⟨⟨hu, huU⟩, ⟨⟨hc, hcu.le.trans huU⟩, ⟨⟨hv, hvV⟩, ⟨hd1, hdv.trans hvV⟩⟩⟩⟩

end RootcountCPlan

end CopiedFiniteRootsProof455

section CopiedSwapCompletion456
namespace RootcountCPlan
lemma swapTuple_twice (q : Quad) : swapTuple (swapTuple q) = q := by
  rcases q with ⟨u,c,v,d⟩
  simp [swapTuple]

lemma root_forget_to_one {A B : ℝ} {S : ℕ} {g : SL S}
    {I1 I2 I3 : Set ℝ} {q : Quad}
    (h : q ∈ RootSet A B S g I1 I2 I3) :
    q ∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ := by
  rcases h with ⟨hu,hv,hc,hcu,hdet,huI,hvI,hcI,h00,h01,h10,h11⟩
  exact ⟨hu,hv,hc,hcu,hdet,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _⟩

theorem swapCompletionProof : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ))) := by
  intro q hq
  rcases q with ⟨u,c,v,d⟩
  rcases hq with ⟨hu,hv,hc,hcu,hdet,huI,hvI,hcI,h00,h01,h10,h11⟩
  dsimp only [Prod.fst,Prod.snd] at *
  have hu0 : (0 : ℤ) < u := by omega
  have hv0 : (0 : ℤ) < v := by omega
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d ≤ 0 := by omega
    have hp : u*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu0) hd0
    have hcv : 0 ≤ c*v := mul_nonneg hc (le_of_lt hv0)
    nlinarith
  have hp : 1 ≤ (u-c)*v := by
    have hx : 0 ≤ (u-c-1)*v := mul_nonneg (by omega) (le_of_lt hv0)
    nlinarith
  have hdv : d ≤ v := by
    by_contra h
    have hneg : v-d < 0 := by omega
    have hm : u*(v-d) < 0 := mul_neg_of_pos_of_neg hu0 hneg
    nlinarith
  have hswap : swapTuple (u,c,v,d) ∈
      RootSet 1 1 1 1 Set.univ Set.univ Set.univ := by
    change (v,v-d,u,u-c) ∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ
    dsimp only [RootSet,Set.mem_setOf_eq,Prod.fst,Prod.snd]
    refine ⟨hv,hu,by change 0 ≤ v-d; omega,by change v-d < v; omega,?_,Set.mem_univ _,Set.mem_univ _,
      Set.mem_univ _,Subsingleton.elim _ _,Subsingleton.elim _ _,
      Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    nlinarith
  have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu0)
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hv0)
  have hdetR : (u : ℝ)*(d : ℝ)-(c : ℝ)*(v : ℝ) = 1 := by
    exact_mod_cast hdet
  have hr : (((v-d : ℤ) : ℝ)/(v : ℝ)) =
      1-(c : ℝ)/(u : ℝ)-1/((u : ℝ)*(v : ℝ)) := by
    push_cast
    field_simp [huR,hvR]
    nlinarith [hdetR]
  exact ⟨hswap,swapTuple_twice _,hd,hdv,hr⟩


end RootcountCPlan

end CopiedSwapCompletion456

section CopiedSwapResidue456
namespace RootcountCPlan
def swapSL (S : ℕ) (g : SL S) : SL S :=
  ⟨!![g 1 0,g 1 0-g 1 1; g 0 0,g 0 0-g 0 1], by
    have h := g.2
    rw [Matrix.det_fin_two] at h ⊢
    change g 1 0*(g 0 0-g 0 1)-(g 1 0-g 1 1)*g 0 0 = 1
    calc
      _ = g 0 0*g 1 1-g 0 1*g 1 0 := by ring
      _ = 1 := h⟩

lemma swapSL_twice (S : ℕ) (g : SL S) : swapSL S (swapSL S g) = g := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapSL] <;> ring

theorem swapResidueProof : (∀ S : ℕ, ∃ e : RootcountCPlan.SL S ≃ RootcountCPlan.SL S, (∀ g : RootcountCPlan.SL S, RootcountCPlan.SwappedClass g (e g)) ∧ Function.Involutive e) := by
  intro S
  let e : SL S ≃ SL S :=
    { toFun := swapSL S
      invFun := swapSL S
      left_inv := swapSL_twice S
      right_inv := swapSL_twice S }
  refine ⟨e,?_,?_⟩
  · intro g
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro g
    exact swapSL_twice S g


end RootcountCPlan

end CopiedSwapResidue456

section CopiedSwapInterval456
namespace RootcountCPlan
theorem swapIntervalFactsProof : (∀ a b δ : ℝ, 0 ≤ δ → ∀ J : Set ℝ, RootcountCPlan.Interval a b J → RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ) ∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ) ∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) := by
  intro a b δ hδ J hJ
  rcases hJ with ⟨ha,hab,hb,hlo,hhi,hunit⟩
  have hi0 : 0 ≤ innerLeft a b δ := by dsimp [innerLeft]; linarith
  have hilr : innerLeft a b δ ≤ innerRight a b δ := le_max_left _ _
  have hir1 : innerRight a b δ ≤ 1 := by
    change max (1-b) (1-a-δ) ≤ 1
    exact max_le (by linarith) (by linarith)
  have ho0 : 0 ≤ outerLeft a b δ := le_max_left _ _
  have holr : outerLeft a b δ ≤ outerRight a b δ := by
    change max 0 (1-b-δ) ≤ 1-a
    exact max_le (by linarith) (by linarith)
  have hor1 : outerRight a b δ ≤ 1 := by dsimp [outerRight]; linarith
  have hi : Interval (innerLeft a b δ) (innerRight a b δ) (inner a b δ) := by
    refine ⟨hi0,hilr,hir1,?_,?_,?_⟩
    · exact Set.Subset.rfl
    · intro x hx
      exact ⟨hx.1.le,hx.2.le⟩
    · intro x hx
      exact ⟨le_trans hi0 hx.1.le,lt_of_lt_of_le hx.2 hir1⟩
  have ho : Interval (outerLeft a b δ) (outerRight a b δ) (outer a b δ) := by
    refine ⟨ho0,holr,hor1,?_,?_,?_⟩
    · intro x hx
      exact ⟨⟨hx.1.le,hx.2.le⟩,
        ⟨le_trans ho0 hx.1.le,lt_of_lt_of_le hx.2 hor1⟩⟩
    · intro x hx
      exact hx.1
    · intro x hx
      exact hx.2
  refine ⟨hi,ho,?_,?_⟩
  · dsimp [innerRight,innerLeft]
    by_cases h : b-a ≤ δ
    · have he : 1-a-δ ≤ 1-b := by linarith
      rw [max_eq_left he,sub_self,zero_sub,abs_neg,abs_of_nonneg (by linarith : 0 ≤ b-a)]
      exact h
    · have he : 1-b ≤ 1-a-δ := by linarith
      rw [max_eq_right he]
      have heq : 1-a-δ-(1-b)-(b-a) = -δ := by ring
      simpa only [heq,abs_neg,abs_of_nonneg hδ] using (le_rfl : δ ≤ δ)
  · dsimp [outerRight,outerLeft]
    by_cases h : δ ≤ 1-b
    · have he : 0 ≤ 1-b-δ := by linarith
      rw [max_eq_right he]
      have heq : 1-a-(1-b-δ)-(b-a) = δ := by ring
      simpa only [heq,abs_of_nonneg hδ] using (le_rfl : δ ≤ δ)
    · have he : 1-b-δ ≤ 0 := by linarith
      rw [max_eq_left he]
      have heq : 1-a-0-(b-a) = 1-b := by ring
      rw [heq,abs_of_nonneg (by linarith : 0 ≤ 1-b)]
      linarith


end RootcountCPlan

end CopiedSwapInterval456

section CopiedSwapSandwich456

namespace RootcountSwap456
open RootcountCPlan

lemma forget {A B : ℝ} {S : ℕ} {g : SL S} {I1 I2 I3 : Set ℝ} {q : Quad}
    (h : q ∈ RootSet A B S g I1 I2 I3) :
    q ∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ := by
  rcases h with ⟨hu,hv,hc,hcu,hdet,_,_,_,_,_,_,_⟩
  exact ⟨hu,hv,hc,hcu,hdet,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _⟩

lemma reverse_class {S : ℕ} {g0 g1 : SL S} (h : SwappedClass g0 g1) :
    SwappedClass g1 g0 := by
  rcases h with ⟨h00,h01,h10,h11⟩
  dsimp [SwappedClass]
  refine ⟨h10.symm,?_,h00.symm,?_⟩
  · rw [h10,h11]; ring
  · rw [h00,h01]; ring

lemma transport (h77 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))) {A B : ℝ} {S : ℕ} {g0 g1 : SL S}
    {I1 I2 I3 : Set ℝ} {q : Quad}
    (hg : SwappedClass g0 g1) (hq : q ∈ RootSet A B S g0 I1 I2 I3) :
    swapTuple q ∈ RootSet B A S g1 I2 I1 Set.univ := by
  have ht := (h77 q (forget hq)).1
  rcases q with ⟨u,c,v,d⟩
  rcases ht with ⟨hu,hv,hc,hcu,hdet,_,_,_,_,_,_,_⟩
  rcases hq with ⟨_,_,_,_,_,huI,hvI,_,h00,h01,h10,h11⟩
  rcases hg with ⟨g00,g01,g10,g11⟩
  dsimp only [Prod.fst,Prod.snd] at h00 h01 h10 h11 huI hvI
  refine ⟨hu,hv,hc,hcu,hdet,hvI,huI,Set.mem_univ _,?_,?_,?_,?_⟩
  · exact h10.trans g00.symm
  · change ((v-d : ℤ) : ZMod S) = g1 0 1
    rw [Int.cast_sub,h10,h11,g01]
  · exact h00.trans g10.symm
  · change ((u-c : ℤ) : ZMod S) = g1 1 1
    rw [Int.cast_sub,h00,h01,g11]

lemma reciprocal {A B U V : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hU : A ≤ U) (hV : B ≤ V) :
    0 < 1/(U*V) ∧ 1/(U*V) ≤ 1/(A*B) := by
  have hU0 := lt_of_lt_of_le hA hU
  have hV0 := lt_of_lt_of_le hB hV
  have hp : A*B ≤ U*V := mul_le_mul hU hV hB.le hU0.le
  refine ⟨div_pos zero_lt_one (mul_pos hU0 hV0),?_⟩
  apply (div_le_div_iff₀ (mul_pos hU0 hV0) (mul_pos hA hB)).2
  simpa using hp

theorem swapSandwich (h77 : (∀ q : RootcountCPlan.Quad, q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ → RootcountCPlan.swapTuple q ∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q) = q ∧ 1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ q.2.2.1 ∧ ((q.2.2.1-q.2.2.2 : ℤ) : ℝ)/(q.2.2.1 : ℝ) = 1-(q.2.1 : ℝ)/(q.1 : ℝ)-1/((q.1 : ℝ)*(q.2.2.1 : ℝ)))) : (∀ D : RootcountCPlan.Data, ∀ g1 : RootcountCPlan.SL D.S, RootcountCPlan.SwappedClass D.g0 g1 → RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D ∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) := by
  intro D g1 hg
  have hA : 0 < D.A := by linarith [D.hA]
  have hB : 0 < D.B := by linarith [D.hB]
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    have ht := transport h77 (reverse_class hg) hq
    have hr := (h77 q (forget hq)).2.2.2.2
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨_,_,_,_,_,huI,hvI,hcI,_,_,_,_⟩
    dsimp only [Prod.fst,Prod.snd] at huI hvI hcI
    have hu : D.B ≤ (u : ℝ) := by
      have hh : 1 ≤ (u : ℝ)/D.B := le_trans D.ha2 (D.hI2.2 huI).1
      simpa using (le_div_iff₀ hB).1 hh
    have hv : D.A ≤ (v : ℝ) := by
      have hh : 1 ≤ (v : ℝ)/D.A := le_trans D.ha1 (D.hI1.2 hvI).1
      simpa using (le_div_iff₀ hA).1 hh
    have hc := reciprocal hB hA hu hv
    rw [mul_comm D.B D.A] at hc
    have hlo : 1-D.b3 < (c : ℝ)/(u : ℝ) := hcI.1
    have hhi : (c : ℝ)/(u : ℝ) < 1-D.a3-1/(D.A*D.B) := by
      have hh := hcI.2
      change (c : ℝ)/(u : ℝ) < max (1-D.b3) (1-D.a3-1/(D.A*D.B)) at hh
      rcases lt_max_iff.mp hh with h | h
      · linarith
      · exact h
    have hratio : ((v-d : ℤ) : ℝ)/(v : ℝ) ∈ D.I3 := by
      apply D.hI3.1
      change D.a3 < ((v-d : ℤ) : ℝ)/(v : ℝ) ∧
        ((v-d : ℤ) : ℝ)/(v : ℝ) < D.b3
      dsimp only [Prod.fst,Prod.snd] at hr
      constructor <;> linarith [hc.1,hc.2]
    rcases ht with ⟨a,b,c0,e,f,i,j,_,k,l,m,n⟩
    exact ⟨a,b,c0,e,f,i,j,hratio,k,l,m,n⟩
  · rintro _ ⟨q,hq,rfl⟩
    have ht := transport h77 hg hq
    have hr := (h77 q (forget hq)).2.2.2.2
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨_,_,_,_,_,huI,hvI,hcI,_,_,_,_⟩
    dsimp only [Prod.fst,Prod.snd] at huI hvI hcI
    have hu : D.A ≤ (u : ℝ) := by
      have hh : 1 ≤ (u : ℝ)/D.A := le_trans D.ha1 (D.hI1.2 huI).1
      simpa using (le_div_iff₀ hA).1 hh
    have hv : D.B ≤ (v : ℝ) := by
      have hh : 1 ≤ (v : ℝ)/D.B := le_trans D.ha2 (D.hI2.2 hvI).1
      simpa using (le_div_iff₀ hB).1 hh
    have hc := reciprocal hA hB hu hv
    rcases ht with ⟨a,b,c0,e,f,i,j,_,k,l,m,n⟩
    change (0 : ℤ) ≤ v-d at c0
    change v-d < v at e
    have hv0 : (0 : ℝ) < v := lt_of_lt_of_le hB hv
    have hy0 : 0 ≤ ((v-d : ℤ) : ℝ)/(v : ℝ) := by
      apply div_nonneg _ hv0.le
      exact_mod_cast c0
    have hy1 : ((v-d : ℤ) : ℝ)/(v : ℝ) < 1 := by
      apply (div_lt_iff₀ hv0).2
      simpa using (show ((v-d : ℤ) : ℝ) < (v : ℝ) by exact_mod_cast e)
    have hratio : ((v-d : ℤ) : ℝ)/(v : ℝ) ∈ outer D.a3 D.b3 (1/(D.A*D.B)) := by
      have hx := D.hI3.2 hcI
      dsimp only [Prod.fst,Prod.snd] at hr
      refine ⟨⟨max_le hy0 ?_,?_⟩,hy0,hy1⟩
      · linarith [hx.2,hc.2]
      · change ((v-d : ℤ) : ℝ)/(v : ℝ) ≤ 1-D.a3
        linarith [hx.1,hc.1]
    exact ⟨a,b,c0,e,f,i,j,hratio,k,l,m,n⟩

end RootcountSwap456

end CopiedSwapSandwich456

section CopiedFiberDecompositionProof454

/-! unit : proof of n73 `(∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))`, assuming n70's
frozen `(∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)` (gate: `--uses n70`).
The map q = (u,c,v,d) ↦ ⟨u.toNat, (c,v,d)⟩ is an equivalence
 roots D ≃ Σ n : uRange D, fiber D.B n D.S D.g0 D.I2 D.I3.
* Forward: u ≥ 1, so (u.toNat : ℤ) = u. u/A ∈ I1 ⊆ Icc a1 b1 with b1 ≤ 16 gives u ≤ 16A,
 hence u.toNat ≤ ⌊16A⌋₊; the residue and the I1 condition transfer through
 Int.cast_natCast. In the fibre the I1 condition is (u:ℝ)/1 ∈ univ (vacuous); every other
 condition of RootSet is literally the same.
* Backward: n ∈ uRange D supplies 1 ≤ n and (n:ℝ)/A ∈ I1; the fibre supplies the rest.
* roots D is finite by (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite) (A, B > 0, I1, I2 ⊆ Icc 1 16), so the sigma type is
 finite and so is every fibre (Sigma.mk is injective). Nat.card_sigma and
 Finset.sum_coe_sort give the sum. -/

namespace RootcountCPlan

open scoped BigOperators

theorem mem_uRange_iff' (D : Data) (u : ℕ) : u ∈ uRange D ↔
    (1 ≤ u ∧ u ≤ ⌊16 * D.A⌋₊) ∧ ((u : ZMod D.S) = D.g0 0 0 ∧ (u : ℝ) / D.A ∈ D.I1) := by
  classical
  unfold uRange
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem root_fwd (D : Data) {q : Quad} (hq : q ∈ roots D) :
    q.1.toNat ∈ uRange D ∧
      (q.2.1, q.2.2.1, q.2.2.2) ∈ fiber D.B q.1.toNat D.S D.g0 D.I2 D.I3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hq
  have hn : ((q.1.toNat : ℕ) : ℤ) = q.1 := Int.toNat_of_nonneg (by omega)
  have hnR : ((q.1.toNat : ℕ) : ℝ) = (q.1 : ℝ) := by
    rw [← Int.cast_natCast, hn]
  have hnZ : ((q.1.toNat : ℕ) : ZMod D.S) = (q.1 : ZMod D.S) := by
    rw [← Int.cast_natCast, hn]
  have hA : (0 : ℝ) < D.A := by linarith [D.hA]
  refine ⟨?_, ?_⟩
  · rw [mem_uRange_iff']
    refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
    · apply Nat.le_floor
      rw [hnR]
      have h16 := (D.hI1.2 h6).2
      rw [div_le_iff₀ hA] at h16
      have hb16 : D.b1 * D.A ≤ 16 * D.A := mul_le_mul_of_nonneg_right D.hb1 hA.le
      linarith
    · rw [hnZ]; exact h9
    · rw [hnR]; exact h6
  · show (((q.1.toNat : ℕ) : ℤ), q.2.1, q.2.2.1, q.2.2.2) ∈
      RootSet 1 D.B D.S D.g0 Set.univ D.I2 D.I3
    rw [hn]
    exact ⟨h1, h2, h3, h4, h5, Set.mem_univ _, h7, h8, h9, h10, h11, h12⟩

theorem root_bwd (D : Data) {u : ℕ} {r : ℤ × ℤ × ℤ} (hu : u ∈ uRange D)
    (hr : r ∈ fiber D.B u D.S D.g0 D.I2 D.I3) :
    ((u : ℤ), r.1, r.2.1, r.2.2) ∈ roots D := by
  rw [mem_uRange_iff'] at hu
  obtain ⟨-, -, hI1u⟩ := hu
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12⟩ := hr
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11, h12⟩
  show (((u : ℕ) : ℤ) : ℝ) / D.A ∈ D.I1
  rw [Int.cast_natCast]
  exact hI1u

theorem fiberDecomposition_proof (h70 : (∀ A B : ℝ, 0 < A → 0 < B → ∀ S : ℕ, ∀ g0 : RootcountCPlan.SL S, ∀ I1 I2 I3 : Set ℝ, I1 ⊆ Set.Icc 1 16 → I2 ⊆ Set.Icc 1 16 → (_root_.RootSet A B S g0 I1 I2 I3).Finite)) : (∀ D : RootcountCPlan.Data, Nat.card (RootcountCPlan.roots D) = ∑ u ∈ RootcountCPlan.uRange D, Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) := by
  intro D
  have hA : (0 : ℝ) < D.A := by linarith [D.hA]
  have hB : (0 : ℝ) < D.B := by linarith [D.hB]
  have hI1 : D.I1 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans D.ha1 (D.hI1.2 hx).1, le_trans (D.hI1.2 hx).2 D.hb1⟩
  have hI2 : D.I2 ⊆ Set.Icc 1 16 := fun x hx =>
    ⟨le_trans D.ha2 (D.hI2.2 hx).1, le_trans (D.hI2.2 hx).2 D.hb2⟩
  have hfin : (roots D).Finite := h70 D.A D.B hA hB D.S D.g0 D.I1 D.I2 D.I3 hI1 hI2
  let e : ↥(roots D) ≃ Σ n : ↥(uRange D), ↥(fiber D.B (n : ℕ) D.S D.g0 D.I2 D.I3) :=
    { toFun := fun q => ⟨⟨q.1.1.toNat, (root_fwd D q.2).1⟩,
                         ⟨(q.1.2.1, q.1.2.2.1, q.1.2.2.2), (root_fwd D q.2).2⟩⟩
      invFun := fun p => ⟨((p.1.1 : ℤ), p.2.1.1, p.2.1.2.1, p.2.1.2.2), root_bwd D p.1.2 p.2.2⟩
      left_inv := by
        rintro ⟨q, hq⟩
        apply Subtype.ext
        have h0 : (0 : ℤ) ≤ q.1 := by
          obtain ⟨h1, -⟩ := hq
          omega
        show (((q.1.toNat : ℕ) : ℤ), q.2.1, q.2.2.1, q.2.2.2) = q
        rw [Int.toNat_of_nonneg h0]
      right_inv := by
        rintro ⟨⟨n, hn⟩, ⟨r, hr⟩⟩
        apply Sigma.subtype_ext
        · apply Subtype.ext
          show ((n : ℤ)).toNat = n
          exact Int.toNat_natCast n
        · rfl }
  have : Finite ↥(roots D) := hfin.to_subtype
  have : Finite (Σ n : ↥(uRange D), ↥(fiber D.B (n : ℕ) D.S D.g0 D.I2 D.I3)) :=
    Finite.of_equiv _ e
  have : ∀ n : ↥(uRange D), Finite ↥(fiber D.B (n : ℕ) D.S D.g0 D.I2 D.I3) := fun n =>
    Finite.of_injective _
      (@sigma_mk_injective _ (fun m : ↥(uRange D) => ↥(fiber D.B (m : ℕ) D.S D.g0 D.I2 D.I3)) n)
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_coe_sort (uRange D) (fun u => Nat.card ↥(fiber D.B u D.S D.g0 D.I2 D.I3))

end RootcountCPlan

end CopiedFiberDecompositionProof454

section CopiedRuBridgeProof

namespace RootcountCPlan

theorem ruBridge_proof : RuBridge := by
  intro u S c0 v0 d0
  ext q
  simp only [ruPairs, Finset.coe_filter, Finset.mem_product, Finset.mem_Ico, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.2
  · intro h
    have h' := h
    simp only [Rootcount.Ru, Set.mem_ofPred_eq, Nat.cast_mul] at h'
    exact ⟨⟨⟨h'.1, h'.2.1⟩, ⟨h'.2.2.1, h'.2.2.2.1⟩⟩, h⟩

end RootcountCPlan

end CopiedRuBridgeProof

section CopiedCanonicalRuProof

namespace RootcountCPlan

theorem canonicalRu_proof (hRB : RuBridge) : CanonicalRu := by
  have hB : ∀ (u S : ℕ) (c0 v0 d0 : ℤ),
      (ruPairs u S c0 v0 d0 : Set (ℤ × ℤ)) = Rootcount.Ru u S c0 v0 d0 := hRB
  intro u S hNZ hu hS c0 v0 d0
  -- reduction modulo u*S is injective on the box [0, u*S)^2, hence on ruPairs
  have hinj : Set.InjOn (fun q : ℤ × ℤ => ((q.1 : ZMod (u*S)), (q.2 : ZMod (u*S))))
      (ruPairs u S c0 v0 d0 : Set (ℤ × ℤ)) := by
    intro a ha b hb hab
    rw [hB] at ha hb
    obtain ⟨ha1, ha2, ha3, ha4, -⟩ := ha
    obtain ⟨hb1, hb2, hb3, hb4, -⟩ := hb
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    rw [ZMod.intCast_eq_intCast_iff'] at h1 h2
    rw [Int.emod_eq_of_lt ha1 ha2, Int.emod_eq_of_lt hb1 hb2] at h1
    rw [Int.emod_eq_of_lt ha3 ha4, Int.emod_eq_of_lt hb3 hb4] at h2
    exact Prod.ext h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hB, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  · exact Finset.card_image_of_injOn hinj
  · intro h k
    have key : ∀ x : ℤ, ZMod.stdAddChar (x : ZMod (u*S)) =
        Complex.exp (2 * Real.pi * Complex.I * x / ((u*S : ℕ) : ℂ)) := fun x => by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
    unfold ruModPairs
    rw [Finset.sum_image hinj]
    unfold ruExp
    refine Finset.sum_congr rfl (fun q _ => ?_)
    dsimp only
    have e : ((h : ZMod (u*S)) * (q.1 : ZMod (u*S)) + (k : ZMod (u*S)) * (q.2 : ZMod (u*S))) =
        ((h*q.1 + k*q.2 : ℤ) : ZMod (u*S)) := by push_cast; ring
    rw [e, key]
    congr 1
    push_cast
    ring

end RootcountCPlan

end CopiedCanonicalRuProof

section CopiedNaEquiv

/-! Second conjunct of `Rootcount.Na`: the congruence conditions defining `Ru` are equivalent to
the determinant-one integer matrix condition with `d = (1 + c*v)/u` (Int division).
Only `1 ≤ u` is used. -/

namespace Rootcount
namespace NaProof

theorem equiv_part (u S : ℕ) (hu : 1 ≤ u) (c0 v0 d0 c v : ℤ) :
    (Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧
      Int.ModEq (u*S) (c*v) ((u : ℤ)*d0-1)) ↔
    ((u : ℤ)*((1+c*v)/(u : ℤ))-c*v=1 ∧
      Int.ModEq S c c0 ∧ Int.ModEq S v v0 ∧ Int.ModEq S ((1+c*v)/(u : ℤ)) d0) := by
  have hu0 : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  constructor
  · rintro ⟨hc, hv, h⟩
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
    have hd : (1 + c*v) / (u : ℤ) = d0 - (S : ℤ) * m := by
      have h1 : 1 + c*v = (u : ℤ) * (d0 - (S : ℤ) * m) := by linear_combination -hm
      rw [h1, Int.mul_ediv_cancel_left _ hu0]
    refine ⟨?_, hc, hv, ?_⟩
    · rw [hd]; linear_combination hm
    · rw [hd]; exact Int.modEq_iff_dvd.mpr ⟨m, by ring⟩
  · rintro ⟨hdet, hc, hv, hd⟩
    refine ⟨hc, hv, ?_⟩
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hd
    exact Int.modEq_iff_dvd.mpr ⟨m, by linear_combination (u : ℤ) * hm + hdet⟩

end NaProof
end Rootcount

end CopiedNaEquiv

section CopiedNaFiber

/-! Na1: `Ru` is a finset, and projecting to the first coordinate is a bijection onto the
`c ∈ [0, uS)` with `c ≡ c0 (mod S)` and `gcd(c, u) = 1`. -/

namespace Rootcount
namespace NaProof

open Finset

/-- `Ru` as an explicit finset. -/
def RuF (u S : ℕ) (c0 v0 d0 : ℤ) : Finset (ℤ × ℤ) :=
  (Ico (0:ℤ) ((u * S : ℕ) : ℤ) ×ˢ Ico (0:ℤ) ((u * S : ℕ) : ℤ)).filter
    (fun q => Int.ModEq S q.1 c0 ∧ Int.ModEq S q.2 v0 ∧
      Int.ModEq (u * S) (q.1 * q.2) ((u : ℤ) * d0 - 1))

/-- The first coordinates. -/
def GF (u S : ℕ) (c0 : ℤ) : Finset ℤ :=
  (Ico (0:ℤ) ((u * S : ℕ) : ℤ)).filter (fun c => Int.ModEq S c c0 ∧ Int.gcd c u = 1)

theorem Ru_eq_coe (u S : ℕ) (c0 v0 d0 : ℤ) :
    Ru u S c0 v0 d0 = ↑(RuF u S c0 v0 d0) := by
  ext q
  simp only [Ru, RuF, Set.mem_ofPred_eq, coe_filter, mem_product, mem_Ico]
  tauto

/-- If `c*v ≡ u*d0 - 1 (mod uS)` then `c` is coprime to `u`. -/
theorem isCoprime_of_mem (u S : ℕ) (d0 c v : ℤ)
    (h : Int.ModEq (u * S) (c * v) ((u : ℤ) * d0 - 1)) : IsCoprime c (u : ℤ) := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨-v, d0 - (S : ℤ) * m, by linear_combination hm⟩

theorem fiber_card (u S : ℕ) (hu : 1 ≤ u) (hS : 1 ≤ S) (u0 c0 v0 d0 : ℤ)
    (huu0 : Int.ModEq S (u : ℤ) u0) (hdet : Int.ModEq S (u0*d0-c0*v0) 1) :
    (RuF u S c0 v0 d0).card = (GF u S c0).card := by
  have hSpos : (0:ℤ) < S := by exact_mod_cast hS
  have hupos : (0:ℤ) < u := by exact_mod_cast hu
  have hN : ((u * S : ℕ) : ℤ) = (u : ℤ) * (S : ℤ) := by push_cast; ring
  apply Finset.card_nbij Prod.fst
  · -- maps into GF
    intro q hq
    simp only [RuF, coe_filter, mem_product, mem_Ico, Set.mem_ofPred_eq] at hq
    obtain ⟨⟨⟨h1, h2⟩, -⟩, hc, -, hm⟩ := hq
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨h1, h2⟩, hc, Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_of_mem u S d0 _ _ hm)⟩
  · -- injective on RuF
    intro q hq q' hq' hqq
    simp only [RuF, coe_filter, mem_product, mem_Ico, Set.mem_ofPred_eq] at hq hq'
    obtain ⟨⟨-, ⟨hv1, hv2⟩⟩, -, hv, hm⟩ := hq
    obtain ⟨⟨-, ⟨hv1', hv2'⟩⟩, -, hv', hm'⟩ := hq'
    have hcop := isCoprime_of_mem u S d0 _ _ hm
    rw [← hqq] at hm'
    -- v - v' = S * t
    obtain ⟨t, ht⟩ : (S : ℤ) ∣ q.2 - q'.2 := by
      have := (Int.ModEq.trans hv hv'.symm)
      have := Int.modEq_iff_dvd.mp this.symm
      exact this
    -- u * S ∣ c * (v - v') = S * (c * t)
    have h2 : (u : ℤ) * S ∣ (S : ℤ) * (q.1 * t) := by
      have := Int.modEq_iff_dvd.mp (Int.ModEq.trans hm' hm.symm)
      have e : q.1 * q.2 - q.1 * q'.2 = (S : ℤ) * (q.1 * t) := by
        linear_combination q.1 * ht
      rw [← e]; exact this
    have h3 : (u : ℤ) ∣ q.1 * t := by
      rw [mul_comm (u : ℤ) (S : ℤ)] at h2
      exact (mul_dvd_mul_iff_left hSpos.ne').mp h2
    obtain ⟨s, hs⟩ := hcop.symm.dvd_of_dvd_mul_left h3
    have hmod : Int.ModEq ((u * S : ℕ) : ℤ) q.2 q'.2 := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-s, by rw [hN]; linear_combination -ht - (S : ℤ) * hs⟩
    unfold Int.ModEq at hmod
    rw [Int.emod_eq_of_lt hv1 hv2, Int.emod_eq_of_lt hv1' hv2'] at hmod
    exact Prod.ext hqq hmod
  · -- surjective onto GF
    intro c hc
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq] at hc
    obtain ⟨⟨hc1, hc2⟩, hcc, hg⟩ := hc
    obtain ⟨α, β, hαβ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
    set b : ℤ := v0 % (S : ℤ) with hb
    have hb0 : 0 ≤ b := Int.emod_nonneg _ hSpos.ne'
    have hbS : b < S := Int.emod_lt_of_pos _ hSpos
    have hb' : b = v0 - (S : ℤ) * (v0 / (S : ℤ)) := Int.emod_def _ _
    -- c*b - u*d0 + 1 = S * r
    obtain ⟨x1, h1⟩ := Int.modEq_iff_dvd.mp hcc
    obtain ⟨x3, h3⟩ := Int.modEq_iff_dvd.mp huu0
    obtain ⟨x4, h4⟩ := Int.modEq_iff_dvd.mp hdet
    set r : ℤ := x4 - c0 * (v0 / (S : ℤ)) - x1 * v0 + (S : ℤ) * x1 * (v0 / (S : ℤ)) + x3 * d0
      with hr_def
    have hr : c * b - (u : ℤ) * d0 + 1 = (S : ℤ) * r := by
      rw [hr_def]
      linear_combination (-b) * h1 + (c0 - (S : ℤ) * x1) * hb' + d0 * h3 + h4
    set t : ℤ := (-r * α) % (u : ℤ) with ht_def
    have ht0 : 0 ≤ t := Int.emod_nonneg _ hupos.ne'
    have htu : t < u := Int.emod_lt_of_pos _ hupos
    have ht : t = -r * α - (u : ℤ) * ((-r * α) / (u : ℤ)) := Int.emod_def _ _
    refine ⟨(c, b + (S : ℤ) * t), ?_, rfl⟩
    simp only [RuF, coe_filter, mem_product, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨⟨hc1, hc2⟩, ⟨by positivity, ?_⟩⟩, hcc, ?_, ?_⟩
    · rw [hN]
      have : (S : ℤ) * t ≤ (S : ℤ) * ((u : ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hSpos.le
      nlinarith
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨(v0 / (S : ℤ)) - t, by rw [hb']; ring⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨c * ((-r * α) / (u : ℤ)) - r * β, ?_⟩
      linear_combination (-1 : ℤ) * hr - (S : ℤ) * c * ht + (S : ℤ) * r * hαβ

end NaProof
end Rootcount

end CopiedNaFiber

section CopiedNaParam

/-! The `c ∈ [0, uS)` with `c ≡ c0 (mod S)` are `c = a + S*j`, `0 ≤ j < u`, with
`a = c0 mod S` (as a natural number). -/

namespace Rootcount
namespace NaProof

open Finset

theorem param_card (u S : ℕ) (hS : 1 ≤ S) (c0 : ℤ) :
    (GF u S c0).card =
      ((range u).filter (fun j => Nat.Coprime ((c0 % (S : ℤ)).toNat + S * j) u)).card := by
  have hSpos : (0:ℤ) < S := by exact_mod_cast hS
  set a : ℕ := (c0 % (S : ℤ)).toNat with ha_def
  have ha : (a : ℤ) = c0 % (S : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hSpos.ne')
  have haS : a < S := by
    have := Int.emod_lt_of_pos c0 hSpos
    omega
  symm
  apply Finset.card_nbij (fun j : ℕ => ((a + S * j : ℕ) : ℤ))
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    obtain ⟨hju, hcop⟩ := hj
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
    · have : a + S * j < u * S := by
        have : S * (j + 1) ≤ S * u := Nat.mul_le_mul_left S hju
        nlinarith
      exact_mod_cast this
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨c0 / (S : ℤ) - j, ?_⟩
      push_cast
      rw [ha, Int.emod_def]
      ring
    · rw [Int.gcd_natCast_natCast]
      exact hcop
  · intro j _ j' _ hjj
    simp only at hjj
    have : a + S * j = a + S * j' := by exact_mod_cast hjj
    have : S * j = S * j' := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · intro c hc
    simp only [GF, coe_filter, mem_Ico, Set.mem_ofPred_eq] at hc
    obtain ⟨⟨hc1, hc2⟩, hcc, hg⟩ := hc
    have hq0 : 0 ≤ c / (S : ℤ) := Int.ediv_nonneg hc1 hSpos.le
    have hcS : c % (S : ℤ) = c0 % (S : ℤ) := hcc
    have hdecomp : c = (S : ℤ) * (c / (S : ℤ)) + c % (S : ℤ) := (Int.mul_ediv_add_emod c _).symm
    have hcj : ((a + S * (c / (S : ℤ)).toNat : ℕ) : ℤ) = c := by
      push_cast
      rw [Int.toNat_of_nonneg hq0, ha, ← hcS]
      linarith
    refine ⟨(c / (S : ℤ)).toNat, ?_, hcj⟩
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rw [Int.toNat_lt hq0]
      rw [Int.ediv_lt_iff_lt_mul hSpos]
      have : ((u * S : ℕ) : ℤ) = (u : ℤ) * (S : ℤ) := by push_cast; ring
      linarith
    · rw [← hcj, Int.gcd_natCast_natCast] at hg
      exact hg

end NaProof
end Rootcount

end CopiedNaParam

section CopiedNaCount

/-! Na2: `#{j < u : gcd(a + S*j, u) = 1} = u * primeWeight u S` when no prime dividing both
`S` and `u` divides `a`. No CRT and no Möbius: with `w` the product of the primes of `u`
not dividing `S`, coprimality to `u` is coprimality to `w`; multiplying by `S⁻¹ mod w`
turns the condition into `gcd(e + j, w) = 1`; and `u/w` blocks of length `w` each contain
`φ(w)` such `j`. Euler's product for `φ(w)` gives `u * primeWeight u S`. -/

namespace Rootcount
namespace NaProof

open Finset

/-- The product of the primes of `u` that do not divide `S`. -/
def wOf (u S : ℕ) : ℕ := ∏ p ∈ u.primeFactors.filter (fun p => ¬p ∣ S), p

theorem wOf_dvd (u S : ℕ) : wOf u S ∣ u :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd u)

theorem wOf_primeFactors (u S : ℕ) :
    (wOf u S).primeFactors = u.primeFactors.filter (fun p => ¬p ∣ S) :=
  Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1)

theorem wOf_coprime (u S : ℕ) : Nat.Coprime (wOf u S) S :=
  Nat.Coprime.prod_left (fun p hp => by
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact (Nat.Prime.coprime_iff_not_dvd (Nat.mem_primeFactors.mp hp1).1).mpr hp2)

theorem wOf_pos (u S : ℕ) : 0 < wOf u S :=
  Finset.prod_pos (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos)

/-- Coprimality to `u` is coprimality to `w`, when no prime of `gcd(u, S)` divides `a`. -/
theorem coprime_u_iff_w (u S a : ℕ) (hu : 1 ≤ u)
    (hA : ∀ p, p.Prime → p ∣ S → p ∣ u → ¬ p ∣ a) (j : ℕ) :
    Nat.Coprime (a + S * j) u ↔ Nat.Coprime (a + S * j) (wOf u S) := by
  constructor
  · intro h
    exact Nat.Coprime.coprime_dvd_right (wOf_dvd u S) h
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpc hpu
    by_cases hpS : p ∣ S
    · exact hA p hp hpS hpu ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpS j)).mp hpc)
    · have hmem : p ∈ u.primeFactors.filter (fun p => ¬p ∣ S) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩, hpS⟩
      have hpw : p ∣ wOf u S := Finset.dvd_prod_of_mem (fun p => p) hmem
      have h1 : p ∣ Nat.gcd (a + S * j) (wOf u S) := Nat.dvd_gcd hpc hpw
      rw [Nat.Coprime.gcd_eq_one h] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

/-- Multiplying by an inverse of `S` modulo `w` turns `a + S*j` into a shift `e + j`. -/
theorem coprime_shift (S w a : ℕ) (hw : 0 < w) (hcop : Nat.Coprime S w) :
    ∃ e : ℕ, ∀ j : ℕ, Nat.Coprime (a + S * j) w ↔ Nat.Coprime (e + j) w := by
  obtain ⟨T, -, hT⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop hw.ne'
  refine ⟨T * a, fun j => ?_⟩
  have h1 : S * T ≡ 1 [MOD w] := hT
  have h2 : S * T * a + S * j ≡ 1 * a + S * j [MOD w] := (h1.mul_right a).add_right (S * j)
  have e1 : S * T * a + S * j = S * (T * a + j) := by ring
  have e2 : 1 * a + S * j = a + S * j := by ring
  rw [e1, e2] at h2
  have hg : Nat.gcd (S * (T * a + j)) w = Nat.gcd (a + S * j) w := h2.gcd_eq
  constructor
  · intro h
    have h' : Nat.Coprime (S * (T * a + j)) w := by
      unfold Nat.Coprime; rw [hg]; exact h
    exact (Nat.coprime_mul_iff_left.mp h').2
  · intro h
    have h' : Nat.Coprime (S * (T * a + j)) w := Nat.coprime_mul_iff_left.mpr ⟨hcop, h⟩
    unfold Nat.Coprime at h' ⊢
    rw [← hg]; exact h'

theorem shift_card (w e u : ℕ) :
    ((range u).filter (fun j => Nat.Coprime (e + j) w)).card =
      ((Ico e (e + u)).filter (fun x => w.Coprime x)).card := by
  apply Finset.card_nbij (fun j => e + j)
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨by omega, by omega⟩, Nat.coprime_comm.mp hj.2⟩
  · intro j _ j' _ h
    simp only at h
    omega
  · intro x hx
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx
    refine ⟨x - e, ?_, by simp only; omega⟩
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, ?_⟩
    have : e + (x - e) = x := by omega
    rw [this]
    exact Nat.coprime_comm.mp hx.2

theorem block_card (w e : ℕ) : ∀ k : ℕ,
    ((Ico e (e + w * k)).filter (fun x => w.Coprime x)).card = k * Nat.totient w := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Ico e (e + w * (k + 1)) =
        Ico e (e + w * k) ∪ Ico (e + w * k) (e + w * k + w) := by
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      congr 1
      ring
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

theorem count_w (u w e : ℕ) (hwu : w ∣ u) :
    ((range u).filter (fun j => Nat.Coprime (e + j) w)).card = (u / w) * Nat.totient w := by
  obtain ⟨k, rfl⟩ := hwu
  rw [shift_card w e (w * k)]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  · rw [Nat.mul_div_cancel_left k hw]
    exact block_card w e k

theorem coprime_count (u S a : ℕ) (hu : 1 ≤ u)
    (hA : ∀ p, p.Prime → p ∣ S → p ∣ u → ¬ p ∣ a) :
    (((range u).filter (fun j => Nat.Coprime (a + S * j) u)).card : ℝ) =
      (u : ℝ) * primeWeight u S := by
  have hwpos : 0 < wOf u S := wOf_pos u S
  have hwu : wOf u S ∣ u := wOf_dvd u S
  obtain ⟨e, he⟩ := coprime_shift S (wOf u S) a hwpos (wOf_coprime u S).symm
  have h1 : ((range u).filter (fun j => Nat.Coprime (a + S * j) u)) =
      ((range u).filter (fun j => Nat.Coprime (e + j) (wOf u S))) := by
    apply Finset.filter_congr
    intro j _
    rw [coprime_u_iff_w u S a hu hA j, he j]
  rw [h1, count_w u (wOf u S) e hwu]
  have h3 : (Nat.totient (wOf u S) : ℝ) =
      (wOf u S : ℝ) * ∏ p ∈ u.primeFactors.filter (fun p => ¬p ∣ S), (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors (wOf u S))
    rw [wOf_primeFactors] at h
    push_cast at h
    exact h
  have hw0 : (wOf u S : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
  rw [Nat.cast_mul, Nat.cast_div hwu hw0, h3, ← mul_assoc, div_mul_cancel₀ _ hw0]
  unfold primeWeight
  simp only [one_div]

end NaProof
end Rootcount

end CopiedNaCount

section CopiedNaMain

/-! `Rootcount.Na` (node n18), from the equivalence (NaEquiv), the fiber bijection (NaFiber),
the parametrization (NaParam) and the coprime count (NaCount). -/

namespace Rootcount
namespace NaProof

/-- A prime dividing both `S` and `u` does not divide `c0`, by the determinant hypothesis. -/
theorem not_dvd_c0 (S u : ℕ) (u0 c0 v0 d0 : ℤ) (huu0 : Int.ModEq S (u : ℤ) u0)
    (hdet : Int.ModEq S (u0*d0-c0*v0) 1) (p : ℕ) (hp : p.Prime) (hpS : p ∣ S)
    (hpu : p ∣ u) : ¬ (p : ℤ) ∣ c0 := by
  intro hpc
  have hpS' : (p : ℤ) ∣ (S : ℤ) := Int.natCast_dvd_natCast.mpr hpS
  have hpu' : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
  have h1 : (p : ℤ) ∣ u0 - u := hpS'.trans (Int.modEq_iff_dvd.mp huu0)
  have h2 : (p : ℤ) ∣ u0 := by have := dvd_add h1 hpu'; simpa using this
  have h3 : (p : ℤ) ∣ 1 - (u0*d0 - c0*v0) := hpS'.trans (Int.modEq_iff_dvd.mp hdet)
  have h4 : (p : ℤ) ∣ u0*d0 - c0*v0 :=
    dvd_sub (dvd_mul_of_dvd_left h2 d0) (dvd_mul_of_dvd_left hpc v0)
  have h5 : (p : ℤ) ∣ 1 := by have := dvd_add h3 h4; simpa using this
  have h6 : p ∣ 1 := by exact_mod_cast h5
  exact hp.one_lt.ne' (Nat.dvd_one.mp h6)

theorem hA_of (S u : ℕ) (hS : 1 ≤ S) (u0 c0 v0 d0 : ℤ) (huu0 : Int.ModEq S (u : ℤ) u0)
    (hdet : Int.ModEq S (u0*d0-c0*v0) 1) :
    ∀ p, p.Prime → p ∣ S → p ∣ u → ¬ p ∣ (c0 % (S : ℤ)).toNat := by
  intro p hp hpS hpu hpa
  apply not_dvd_c0 S u u0 c0 v0 d0 huu0 hdet p hp hpS hpu
  have hSpos : (0:ℤ) < S := by exact_mod_cast hS
  have ha : (((c0 % (S : ℤ)).toNat : ℕ) : ℤ) = c0 % (S : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hSpos.ne')
  have h1 : (p : ℤ) ∣ c0 % (S : ℤ) := by rw [← ha]; exact Int.natCast_dvd_natCast.mpr hpa
  have h2 : (p : ℤ) ∣ (S : ℤ) * (c0 / (S : ℤ)) :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpS) _
  have := dvd_add h2 h1
  rwa [Int.mul_ediv_add_emod] at this

theorem count_part (u S : ℕ) (hu : 1 ≤ u) (hSq : Squarefree S) (u0 c0 v0 d0 : ℤ)
    (huu0 : Int.ModEq S (u : ℤ) u0) (hdet : Int.ModEq S (u0*d0-c0*v0) 1) :
    (Ru u S c0 v0 d0).Finite ∧
      (Nat.card (Ru u S c0 v0 d0) : ℝ) = (u : ℝ) * primeWeight u S := by
  have hS : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hSq.ne_zero
  rw [Ru_eq_coe]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset,
    fiber_card u S hu hS u0 c0 v0 d0 huu0 hdet, param_card u S hS c0]
  exact coprime_count u S _ hu (hA_of S u hS u0 c0 v0 d0 huu0 hdet)

theorem na : Na :=
  ⟨fun u S hu hSq u0 c0 v0 d0 huu0 hdet => count_part u S hu hSq u0 c0 v0 d0 huu0 hdet,
   fun u S hu _ c0 v0 d0 c v => equiv_part u S hu c0 v0 d0 c v⟩

end NaProof
end Rootcount

end CopiedNaMain

section CopiedTauCompareProof446

namespace RootcountCPlan

theorem tauCompare_proof : (∀ m : ℕ, _root_.tau3 m ≤ m.divisors.card^2) := by
  intro m
  by_cases hm : m = 0
  · subst m
    simp [tau3]
  unfold tau3
  calc
    (∑ d ∈ m.divisors, (m / d).divisors.card) ≤ ∑ _d ∈ m.divisors, m.divisors.card := by
      apply Finset.sum_le_sum
      intro d hd
      exact Finset.card_le_card
        (Nat.divisors_subset_of_dvd hm (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1))
    _ = m.divisors.card ^ 2 := by simp [pow_two]

end RootcountCPlan

end CopiedTauCompareProof446

section CopiedOrdDivPowerProof446
/-
The factorization argument adapts Yuma Mizuno's Apache-2.0 licensed
LeanPool/MarkoffModP/BGS/NumberTheory/ExplicitDivisorBound.lean, lines 23-93
(revision b634835ce57618a1331f62c3dae458c88df868d8), as first ported in the
n32 scratch proof DivisorScratchProof.lean.
-/

namespace RootcountCPlan

theorem polynomial_bound446 (k : ℕ) (hk : 0 < k) (a : ℕ) :
    (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  let q := a / k
  have h1 : a + 1 ≤ k * (q + 1) := Nat.succ_le_of_lt (by
    simpa [q, Nat.mul_comm] using Nat.lt_mul_div_succ a hk)
  have h2 : q + 1 ≤ 2 ^ q := Nat.succ_le_of_lt q.lt_two_pow_self
  calc
    (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left h1 _
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = k ^ k * 2 ^ (q * k) := by rw [pow_mul]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self a k)

theorem ordinaryDivisorPower_proof : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → m.divisors.card^k ≤ (k^k)^(2^k)*m) := by
  intro k hk n hn
  let D := k ^ k
  have hD : 0 < D := pow_pos hk _
  have hfactor : ∀ p ∈ n.primeFactors,
      (n.factorization p + 1) ^ k ≤ (if p < 2 ^ k then D else 1) * p ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < 2 ^ k
    · rw [ite_eq_left hsmall]
      exact (polynomial_bound446 k hk (n.factorization p)).trans <|
        Nat.mul_le_mul_left D (Nat.pow_le_pow_left hp2 _)
    · rw [ite_eq_right hsmall, one_mul]
      have hsucc : n.factorization p + 1 ≤ 2 ^ n.factorization p :=
        Nat.succ_le_of_lt (n.factorization p).lt_two_pow_self
      calc
        (n.factorization p + 1) ^ k ≤ (2 ^ n.factorization p) ^ k := Nat.pow_le_pow_left hsucc k
        _ = (2 ^ k) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left (le_of_not_gt hsmall) _
  have hsmallcard : (n.primeFactors.filter fun p => p < 2 ^ k).card ≤ 2 ^ k := by
    calc
      _ ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = 2 ^ k := Finset.card_range _
  rw [Nat.card_divisors hn, ← Finset.prod_pow]
  calc
    (∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k) ≤
        ∏ p ∈ n.primeFactors, ((if p < 2 ^ k then D else 1) * p ^ n.factorization p) :=
      Finset.prod_le_prod hfactor
    _ = D ^ (n.primeFactors.filter fun p => p < 2 ^ k).card * n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
      simp [Finset.prod_ite]
    _ ≤ D ^ (2 ^ k) * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right hD hsmallcard)
    _ = (k ^ k) ^ (2 ^ k) * n := rfl

end RootcountCPlan

end CopiedOrdDivPowerProof446

section CopiedRCAssembleTauPower
namespace RootcountCAssembly
open RootcountCPlan
theorem tauPower_of (hc : (∀ m : ℕ, _root_.tau3 m ≤ m.divisors.card^2)) (ho : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → m.divisors.card^k ≤ (k^k)^(2^k)*m)) : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) := by
  intro k hk m hm
  calc
    tau3 m^k ≤ (m.divisors.card^2)^k := Nat.pow_le_pow_left (hc m) k
    _ = m.divisors.card^(2*k) := by rw [pow_mul]
    _ ≤ ((2*k)^(2*k))^(2^(2*k))*m := ho (2*k) (by omega) m hm
end RootcountCAssembly

end CopiedRCAssembleTauPower

section CopiedRootcountOrthProof

open ComplexConjugate

namespace Rootcount
namespace OrthAux

variable (m : ℕ) [NeZero m]

/-- The Kloosterman sum with residue arguments (auxiliary; `Kl_val` links it to `Kl`). -/
noncomputable def KZ (a b : ZMod m) : ℂ :=
  ∑ y : (ZMod m)ˣ, ZMod.stdAddChar (a * (y : ZMod m) + b * ((y⁻¹ : (ZMod m)ˣ) : ZMod m))

theorem Kl_val (a b : ZMod m) : Kl m (a.val : ℤ) (b.val : ℤ) = KZ m a b := by
  simp only [Kl, KZ, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- One-variable orthogonality of the standard additive character. -/
theorem sum_char (X : ZMod m) :
    ∑ a : ZMod m, ZMod.stdAddChar (a * X) = if X = 0 then (m : ℂ) else 0 := by
  rw [AddChar.sum_mulShift X (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  split_ifs <;> simp

/-- The two linear forms of a quadruple of units. -/
def Xq (q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ) : ZMod m :=
  ((q.1 : ZMod m) + (q.2.1 : ZMod m)) - ((q.2.2.1 : ZMod m) + (q.2.2.2 : ZMod m))

def Yq (q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ) : ZMod m :=
  (((q.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.1⁻¹ : (ZMod m)ˣ) : ZMod m)) -
    (((q.2.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.2.2⁻¹ : (ZMod m)ˣ) : ZMod m))

theorem norm_pow_four (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 4 = z * z * conj z * conj z := by
  have h := Complex.mul_conj' z
  calc ((‖z‖ : ℝ) : ℂ) ^ 4 = (((‖z‖ : ℝ) : ℂ) ^ 2) ^ 2 := by ring
    _ = (z * conj z) ^ 2 := by rw [h]
    _ = z * z * conj z * conj z := by ring

theorem mul4 (f g h k : (ZMod m)ˣ → ℂ) :
    (∑ y, f y) * (∑ y, g y) * (∑ y, h y) * (∑ y, k y) =
      ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
        f q.1 * g q.2.1 * h q.2.2.1 * k q.2.2.2 := by
  simp only [Fintype.sum_prod_type]
  calc (∑ y, f y) * (∑ y, g y) * (∑ y, h y) * (∑ y, k y)
      = ((∑ y, f y) * (∑ y, g y)) * ((∑ y, h y) * (∑ y, k y)) := by ring
    _ = (∑ y1, ∑ y2, f y1 * g y2) * (∑ z1, ∑ z2, h z1 * k z2) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    _ = ∑ y1, ∑ y2, ∑ z1, ∑ z2, f y1 * g y2 * h z1 * k z2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y1 _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y2 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z2 _ => ?_)
        ring

theorem expand4 (a b : ZMod m) :
    KZ m a b * KZ m a b * conj (KZ m a b) * conj (KZ m a b) =
      ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
        ZMod.stdAddChar (a * Xq m q + b * Yq m q) := by
  have hconj : conj (KZ m a b) = ∑ z : (ZMod m)ˣ,
      ZMod.stdAddChar (-(a * (z : ZMod m) + b * ((z⁻¹ : (ZMod m)ˣ) : ZMod m))) := by
    rw [KZ, map_sum]
    simp only [AddChar.map_neg_eq_conj]
  rw [hconj, KZ, mul4]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [Xq, Yq]
  ring

theorem card_eq_Tm :
    ((Finset.univ.filter (fun q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ =>
        Xq m q = 0 ∧ Yq m q = 0)).card : ℂ) = (Tm m : ℂ) := by
  congr 1
  rw [Tm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  refine Finset.filter_congr (fun q _ => ?_)
  simp only [Xq, Yq, sub_eq_zero]

theorem orth_complex :
    ∑ a : ZMod m, ∑ b : ZMod m, ((‖KZ m a b‖ : ℝ) : ℂ) ^ 4 = (m : ℂ) ^ 2 * (Tm m : ℂ) := by
  calc ∑ a : ZMod m, ∑ b : ZMod m, ((‖KZ m a b‖ : ℝ) : ℂ) ^ 4
      = ∑ a : ZMod m, ∑ b : ZMod m, ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          ZMod.stdAddChar (a * Xq m q + b * Yq m q) := by
        simp only [norm_pow_four, expand4]
    _ = ∑ a : ZMod m, ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ, ∑ b : ZMod m,
          ZMod.stdAddChar (a * Xq m q + b * Yq m q) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ, ∑ a : ZMod m, ∑ b : ZMod m,
          ZMod.stdAddChar (a * Xq m q + b * Yq m q) := Finset.sum_comm
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (∑ a : ZMod m, ZMod.stdAddChar (a * Xq m q)) *
            (∑ b : ZMod m, ZMod.stdAddChar (b * Yq m q)) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [AddChar.map_add_eq_mul]
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (if Xq m q = 0 then (m : ℂ) else 0) * (if Yq m q = 0 then (m : ℂ) else 0) := by
        simp only [sum_char]
    _ = ∑ q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (if (Xq m q = 0 ∧ Yq m q = 0) then (m : ℂ) ^ 2 else 0) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [ite_zero_mul_ite_zero, sq]
    _ = ((Finset.univ.filter (fun q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ =>
          Xq m q = 0 ∧ Yq m q = 0)).card : ℂ) * (m : ℂ) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℂ) ^ 2 * (Tm m : ℂ) := by
        rw [card_eq_Tm, mul_comm]

end OrthAux

/-- n15: the fourth-moment orthogonality identity
`∑_{h,k mod m} ‖Kl m h k‖^4 = m^2 Tm m`. -/
theorem orthogonality_proof : Orthogonality := by
  intro m _ _
  simp only [OrthAux.Kl_val]
  apply Complex.ofReal_injective
  push_cast
  exact OrthAux.orth_complex m

end Rootcount

end CopiedRootcountOrthProof

section CopiedRootcountUnitInvProof

namespace Rootcount

/-- n16: unit invariance of the Kloosterman sum, `Kl m (h s) (k s⁻¹) = Kl m h k`. -/
theorem unitInvariance_proof : UnitInvariance := by
  intro m _ _ h k s
  unfold Kl
  have hs : ((((s : ZMod m).val : ℕ) : ℤ) : ZMod m) = (s : ZMod m) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hs' : (((((s⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℤ) : ZMod m) =
      ((s⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [Int.cast_mul, hs, hs']
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun y => ?_)
  congr 1
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_inv]
  ring

end Rootcount

end CopiedRootcountUnitInvProof

section CopiedTmAlgebra425
namespace Rootcount
abbrev Tquad (m : ℕ) := {q : (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ //
    (q.1 : ZMod m) + (q.2.1 : ZMod m) = (q.2.2.1 : ZMod m) + (q.2.2.2 : ZMod m) ∧
    ((q.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) =
    ((q.2.2.1⁻¹ : (ZMod m)ˣ) : ZMod m) + ((q.2.2.2⁻¹ : (ZMod m)ˣ) : ZMod m)}
abbrev Ztriple (m : ℕ) := {q : ZMod m × ZMod m × ZMod m // q.1 * q.2.1 * q.2.2 = 0}

theorem elim_units425 {R : Type*} [CommRing R] (a b c d : Rˣ)
    (hs : (a : R) + b = (c : R) + d)
    (hi : (↑a⁻¹ : R) + ↑b⁻¹ = (↑c⁻¹ : R) + ↑d⁻¹) :
    ((a : R) + b) * ((c : R) - a) * ((c : R) - b) = 0 := by
  have ha : (a : R) * ↑a⁻¹ = 1 := by simp
  have hb : (b : R) * ↑b⁻¹ = 1 := by simp
  have hc : (c : R) * ↑c⁻¹ = 1 := by simp
  have hd : (d : R) * ↑d⁻¹ = 1 := by simp
  have he : ((a : R) + b) * c * d - ((c : R) + d) * a * b = 0 := by
    calc
      _ = (a : R) * b * c * d * (↑a⁻¹ + ↑b⁻¹ - ↑c⁻¹ - ↑d⁻¹) := by
        linear_combination -(b : R) * c * d * ha - (a : R) * c * d * hb +
          (a : R) * b * d * hc + (a : R) * b * c * hd
      _ = 0 := by rw [show (↑a⁻¹ : R) + ↑b⁻¹ - ↑c⁻¹ - ↑d⁻¹ = 0 by rw [hi]; ring]; ring
  linear_combination -he + ((a : R) * b - ((a : R) + b) * c) * hs

def triple425 {m : ℕ} (q : Tquad m) : Ztriple m :=
  ⟨(↑q.1.1 + ↑q.1.2.1, ↑q.1.2.2.1 - ↑q.1.1, ↑q.1.2.2.1 - ↑q.1.2.1),
    elim_units425 _ _ _ _ q.2.1 q.2.2⟩

theorem two_val425 {m : ℕ} [NeZero m] (x y : ZMod m)
    (he : 2*x = 2*y) (hq : (2*x.val)/m = (2*y.val)/m) : x = y := by
  have hm : (2*x.val)%m = (2*y.val)%m := by
    have h : ((2*x.val : ℕ) : ZMod m) = ((2*y.val : ℕ) : ZMod m) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using he
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  apply ZMod.val_injective m
  have hx := Nat.mod_add_div (2*x.val) m
  have hy := Nat.mod_add_div (2*y.val) m
  rw [hm, hq] at hx
  omega

theorem tm_le_twice425 (m : ℕ) [NeZero m] :
    Tm m ≤ 2 * Nat.card (Ztriple m) := by
  classical
  let f : Tquad m → Ztriple m × Fin 2 := fun q =>
    (triple425 q, ⟨(2*(q.1.1 : ZMod m).val)/m,
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).2
        (by have := ZMod.val_lt (q.1.1 : ZMod m); omega)⟩)
  have hf : Function.Injective f := by
    intro q r h
    have ht := congrArg (fun t : Ztriple m × Fin 2 => t.1.1) h
    have hq := congrArg (fun t : Ztriple m × Fin 2 => t.2.val) h
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg (fun t => t.2.1) ht
    have h3 := congrArg (fun t => t.2.2) ht
    dsimp [f, triple425] at h1 h2 h3 hq
    have hy : (q.1.1 : ZMod m) = (r.1.1 : ZMod m) := by
      apply two_val425 _ _ _ hq
      linear_combination h1 - h2 + h3
    have hb : (q.1.2.1 : ZMod m) = (r.1.2.1 : ZMod m) := by linear_combination h1 - hy
    have hc : (q.1.2.2.1 : ZMod m) = (r.1.2.2.1 : ZMod m) := by linear_combination h2 + hy
    have hd : (q.1.2.2.2 : ZMod m) = (r.1.2.2.2 : ZMod m) := by
      linear_combination -q.2.1 + r.2.1 + hy + hb - hc
    apply Subtype.ext
    exact Prod.ext (Units.ext hy) (Prod.ext (Units.ext hb) (Prod.ext (Units.ext hc) (Units.ext hd)))
  have h := Nat.card_le_card_of_injective f hf
  simpa only [Tm, Nat.card_prod, Nat.card_fin, Nat.mul_comm] using h
end Rootcount

end CopiedTmAlgebra425

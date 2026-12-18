import H613Lists
import H613Chain
set_option maxHeartbeats 800000
namespace HeadV613
open Reg Count Dirty Engine EngineRoot Finset
-- Natural prime selections before embedding in the full bands.
lemma balanced_arrays (J : ℕ) (N : Fin 21 → ℕ) (hN : ∀ i, 0 < N i) :
    ∃ a b : Fin 21 → ℕ,
      (∀ i, (a i).Prime ∧ (b i).Prime) ∧
      (∀ i, N i < a i ∧ N i < b i) ∧
      (∀ i, a i ≠ b i) ∧
      (∀ i, chain (N i) J < a i ∧ chain (N i) J < b i) ∧
      (∀ i, a i ≤ 2^(J+22)*N i ∧ b i ≤ 2^(J+22)*N i) ∧
      (∏ i, b i) < (∏ i, a i) ∧ (∏ i, a i) ≤ 2*(∏ i, b i) := by
  classical
  let I : Finset (Fin 21) := univ.erase 0
  let aa (i : Fin 21) := chain (N i) (J+1)
  let bb (i : Fin 21) := chain (N i) (J+2)
  let Ap : ℕ := ∏ i ∈ I, aa i
  let Bp : ℕ := ∏ i ∈ I, bb i
  let b0 := aa 0
  have hap : 0 < Ap := Finset.prod_pos (fun i _ => chain_pos _ (hN i) _)
  have hbp : 0 < Bp := Finset.prod_pos (fun i _ => chain_pos _ (hN i) _)
  have hb0 : 0 < b0 := chain_pos _ (hN 0) _
  have hle : Ap ≤ Bp := Finset.prod_le_prod (fun i _ => (chain_step _ (hN i) (J+1)).2.1.le)
  have hup : Bp ≤ 2^20*Ap := by
    calc
      Bp ≤ ∏ i ∈ I, 2*aa i := Finset.prod_le_prod (fun i _ => (chain_step _ (hN i) (J+1)).2.2)
      _ = 2^20*Ap := by simp [Finset.prod_mul_distrib, I, Ap]
  have hAB : Ap ≤ b0*Bp := by nlinarith
  obtain ⟨a0,ha0,hlo,hhi,_,_⟩ := balancing (b0*Bp) Ap hap hAB
  have ha0b : b0 < a0 := by
    have ht : b0*Ap < a0*Ap := lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hlo
    exact (Nat.mul_lt_mul_right hap).mp ht
  have ha0up : a0 ≤ 2^21*b0 := by
    apply (Nat.mul_le_mul_right_iff hap).mp
    calc
      a0*Ap ≤ 2*(b0*Bp) := hhi
      _ ≤ 2*(b0*(2^20*Ap)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hup)
      _ = (2^21*b0)*Ap := by ring
  let a (i : Fin 21) := if i = 0 then a0 else aa i
  let b (i : Fin 21) := if i = 0 then b0 else bb i
  have aprod : (∏ i, a i) = a0*Ap := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 21))]
    simp only [a, if_pos rfl]
    congr 1

  have bprod : (∏ i, b i) = b0*Bp := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 21))]
    simp only [b, if_pos rfl]
    congr 1

  refine ⟨a,b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      exact ⟨ha0, chain_prime _ (hN 0) _ (by omega)⟩
    · simp only [a,b,if_neg hi]
      exact ⟨chain_prime _ (hN i) _ (by omega), chain_prime _ (hN i) _ (by omega)⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      have h := chain_base_lt _ (hN 0) (J+1) (by omega)
      exact ⟨h.trans ha0b,h⟩
    · simp only [a,b,if_neg hi]
      exact ⟨chain_base_lt _ (hN i) _ (by omega),chain_base_lt _ (hN i) _ (by omega)⟩
  · intro i
    by_cases hi : i = 0
    · subst i; exact ha0b.ne'
    · simp only [a,b,if_neg hi]
      exact (chain_step _ (hN i) (J+1)).2.1.ne
  · intro i
    by_cases hi : i = 0
    · subst i
      have h := (chain_step _ (hN 0) J).2.1
      exact ⟨h.trans ha0b,h⟩
    · simp only [a,b,if_neg hi]
      exact ⟨(chain_step _ (hN i) J).2.1,chain_strict _ (hN i) (by omega)⟩
  · intro i
    have h1 : 2^(J+1)*N i ≤ 2^(J+22)*N i :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2^(J+2)*N i ≤ 2^(J+22)*N i :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases hi : i = 0
    · subst i
      constructor
      · calc
          a 0 = a0 := if_pos rfl
          _ ≤ 2^21*b0 := ha0up
          _ ≤ 2^21*(2^(J+1)*N 0) := Nat.mul_le_mul_left _ (chain_bound _ (hN 0) _)
          _ = 2^(J+22)*N 0 := by
            rw [← mul_assoc, ← pow_add]
            have he : 21+(J+1) = J+22 := by omega
            rw [he]
      · exact (chain_bound _ (hN 0) _).trans h1
    · simp only [a,b,if_neg hi]
      exact ⟨(chain_bound _ (hN i) _).trans h1, (chain_bound _ (hN i) _).trans h2⟩
  · rw [aprod,bprod]; exact hlo
  · rw [aprod,bprod]; exact hhi

lemma packet (X : Data) (hK : X.K = 21) (N : Fin X.K → ℕ)
    (hN : ∀ i, 0 < N i)
    (hband : ∀ i p, p.Prime → N i < p → p ≤ 2^(X.J+22)*N i → p ∈ P X i) :
    ∃ F : ListPair X, F.bp < F.ap ∧ F.ap ≤ 2*F.bp ∧
      (∀ i, N i < (F.a i).val ∧ N i < (F.b i).val) := by
  classical
  obtain ⟨a,b,hprime,hbase,hdiff,hcommon,hupper,hbal1,hbal2⟩ :=
    balanced_arrays X.J (fun i => N (Fin.cast hK.symm i)) (fun i => hN _)
  let a' (i : Fin X.K) := a (Fin.cast hK i)
  let b' (i : Fin X.K) := b (Fin.cast hK i)
  have hmemA (i : Fin X.K) : a' i ∈ P X i := by
    apply hband i _ (hprime _).1
    · simpa [a'] using (hbase (Fin.cast hK i)).1
    · simpa [a'] using (hupper (Fin.cast hK i)).1
  have hmemB (i : Fin X.K) : b' i ∈ P X i := by
    apply hband i _ (hprime _).2
    · simpa [b'] using (hbase (Fin.cast hK i)).2
    · simpa [b'] using (hupper (Fin.cast hK i)).2
  have hcmem (i : Fin X.K) (j : Fin X.J) : chain (N i) (j.val+1) ∈ P X i := by
    apply hband i _ (chain_prime _ (hN i) _ (by omega))
      (chain_base_lt _ (hN i) _ (by omega))
    exact (chain_bound _ (hN i) _).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  let cp (i : Fin X.K) (j : Fin X.J) : Band X i := ⟨chain (N i) (j.val+1),hcmem i j⟩
  let cs (i : Fin X.K) := univ.image (cp i)
  have hcard (i : Fin X.K) : (cs i).card = X.J := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin X.J
    · intro j k he
      have hjk := (chain_strict _ (hN i)).injective (congrArg Subtype.val he)
      exact Fin.ext (by omega)
  have ha_new (i : Fin X.K) : (⟨a' i,hmemA i⟩ : Band X i) ∉ cs i := by
    intro hm
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
    have hle : chain (N i) (j.val+1) ≤ chain (N i) X.J :=
      (chain_strict _ (hN i)).monotone (by omega)
    have hgt : chain (N i) X.J < a' i := by simpa [a'] using (hcommon (Fin.cast hK i)).1
    have hv := congrArg Subtype.val he
    dsimp [cp] at hv
    omega
  have hb_new (i : Fin X.K) : (⟨b' i,hmemB i⟩ : Band X i) ∉ cs i := by
    intro hm
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
    have hle : chain (N i) (j.val+1) ≤ chain (N i) X.J :=
      (chain_strict _ (hN i)).monotone (by omega)
    have hgt : chain (N i) X.J < b' i := by simpa [b'] using (hcommon (Fin.cast hK i)).2
    have hv := congrArg Subtype.val he
    dsimp [cp] at hv
    omega
  let F : ListPair X := ⟨cs, fun i => ⟨a' i,hmemA i⟩, fun i => ⟨b' i,hmemB i⟩,
    hcard, ha_new, hb_new, fun i he => hdiff _ (congrArg Subtype.val he)⟩
  have hap : F.ap = ∏ i, a i := by
    change (∏ i : Fin X.K, a (Fin.cast hK i)) = _
    exact Fintype.prod_equiv (finCongr hK) _ _ (fun _ => rfl)
  have hbp : F.bp = ∏ i, b i := by
    change (∏ i : Fin X.K, b (Fin.cast hK i)) = _
    exact Fintype.prod_equiv (finCongr hK) _ _ (fun _ => rfl)
  refine ⟨F, by simpa [hap,hbp] using hbal1, by simpa [hap,hbp] using hbal2, ?_⟩
  intro i
  simpa [F,a',b'] using hbase (Fin.cast hK i)
end HeadV613

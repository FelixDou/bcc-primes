import RootcountDefs
namespace Rootcount
 theorem kl_one (h k : ℤ) : Kl 1 h k = 1 := by
  simp [Kl, Subsingleton.elim (h : ZMod 1) 0, Subsingleton.elim (k : ZMod 1) 0]
 theorem kl_zero (m : ℕ) [NeZero m] : Kl m 0 0 = (Nat.totient m : ℂ) := by
  simp [Kl, ZMod.card_units_eq_totient]
 theorem tau_pins : tau3 1 = 1 ∧ tau3 2 = 3 ∧ tau3 12 = 18 := by
  decide
 theorem sl_pins : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
     Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  constructor <;> rw [Matrix.card_SL_field] <;> norm_num [Fin.prod_univ_two, ZMod.card]
 theorem completion_unique (A B : ℝ) (S : ℕ)
  (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3 : Set ℝ)
  (q r : ℤ × ℤ × ℤ × ℤ)
  (hq : q ∈ RootSet A B S g0 I1 I2 I3) (hr : r ∈ RootSet A B S g0 I1 I2 I3)
  (huv : q.1 = r.1) (hvv : q.2.2.1 = r.2.2.1) : q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2 := by
  rcases q with ⟨u,c,v,d⟩
  rcases r with ⟨u',c',v',d'⟩
  dsimp at huv hvv ⊢
  subst u'
  subst v'
  rcases hq with ⟨hu,hv,hc,hcu,heq,hrest⟩
  rcases hr with ⟨hu',hv',hc',hcu',heq',hrest'⟩
  dsimp at *
  have hdvd : u ∣ c-c' := ⟨c*d'-c'*d, by nlinarith [heq,heq']⟩
  have hc_eq : c = c' := by
    rcases le_total c' c with h | h
    · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr h)
        (show c-c' < u by omega) hdvd
      omega
    · have hdvd' : u ∣ c'-c := by simpa using dvd_neg.mpr hdvd
      have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (sub_nonneg.mpr h)
        (show c'-c < u by omega) hdvd'
      omega
  constructor
  · exact hc_eq
  · nlinarith
 theorem root_singleton (S : ℕ) (g0 : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
  (hmem : (2,1,3,2) ∈ RootSet 2 2 S g0 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1)) :
  RootSet 2 2 S g0 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} := by
  ext q
  constructor
  · intro hq
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨hu,hv,hc,hcu,hdet,huI,hvI,hcI,hres⟩
    have hu2 : u=2 := by
      have hh : (u : ℝ)=2 := by
        rcases huI with ⟨hlo,hhi⟩
        dsimp at hlo hhi
        linarith
      exact_mod_cast hh
    have hv3 : v=3 := by
      have hh : (v : ℝ)=3 := by
        rcases hvI with ⟨hlo,hhi⟩
        dsimp at hlo hhi
        linarith
      exact_mod_cast hh
    subst u
    subst v
    dsimp at hc hcu hdet
    have hc1 : c=1 := by omega
    have hd2 : d=2 := by omega
    simp [hc1,hd2]
  · intro hq
    simpa only [Set.mem_singleton_iff.mp hq] using hmem
 theorem root_one : RootSet 2 2 1 1 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} := by
  apply root_singleton
  norm_num [RootSet, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] <;> decide
 theorem root_two : RootSet 2 2 2 sampleG2 (Set.Icc 1 1) (Set.Icc (3/2) (3/2)) (Set.Ico 0 1) = {(2,1,3,2)} := by
  apply root_singleton
  norm_num [RootSet, sampleG2, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply] <;> decide
 theorem kl_three : Kl 3 1 1 = -1 := by
  have hu : (Finset.univ : Finset (ZMod 3)ˣ) = {1,-1} := by decide
  have hz : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  have hs := AddChar.sum_mulShift (1 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)
  norm_num [hz] at hs
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hs
  simp only [AddChar.map_zero_eq_one] at hs
  have hk : Kl 3 1 1 = ZMod.stdAddChar (2 : ZMod 3) + ZMod.stdAddChar (1 : ZMod 3) := by
    rw [Kl,hu,Finset.sum_pair (by decide)]
    congr 1 <;> congr 1 <;> decide
  rw [hk]
  linear_combination hs
 theorem binding_pins : BindingPins := by
  exact ⟨kl_one, kl_zero, kl_three, tau_pins.1, tau_pins.2.1, tau_pins.2.2,
    completion_unique, root_one, root_two, riemannZeta_two, sl_pins.1, sl_pins.2⟩
end Rootcount

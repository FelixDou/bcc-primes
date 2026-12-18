import NMass559

set_option backward.isDefEq.respectTransparency false
namespace PairNorm559
open Reg Count Dirty Engine EngineRoot Finset
open Classical

noncomputable def d (X : Data) (G : Finset (Site X)) : ℕ := ∏ q ∈ G, Dirty.val q

lemma val_prime {X : Data} (q : Site X) : Nat.Prime (Dirty.val q) :=
  (mem_filter.mp q.2.property).2

lemma d_pos (X : Data) (G : Finset (Site X)) : 0 < d X G :=
  prod_pos fun q _ => (val_prime q).pos

lemma d_dvd (X : Data) (G : Finset (Site X)) (n : ℤ)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q')
    (h : ∀ q ∈ G, (Dirty.val q : ℤ) ∣ n) : (d X G : ℤ) ∣ n := by
  unfold d
  push_cast
  apply Finset.prod_dvd_of_coprime ?_ h
  intro q hq r hr hne
  exact Nat.Coprime.isCoprime ((Nat.coprime_primes (val_prime q) (val_prime r)).mpr
    (fun he => hne (hinj q r he)))

lemma dens_eq (X : Data) (G : Finset (Site X)) : densG X G = (d X G : ℝ)⁻¹ := by
  simp [densG, d, a, Finset.prod_inv_distrib]

noncomputable def pts (X : Data) (A B : ℝ) (G : Finset (Site X)) : Finset Vec :=
  (boxPts A B).filter (fun P => ∀ q ∈ G, (Dirty.val q : ℤ) ∣ P.1)

lemma box_bounds {A B : ℝ} {P : Vec} (hP : P ∈ boxPts A B) :
    A ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16*A ∧ B ≤ (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2*B := by
  obtain ⟨hP, _⟩ := mem_filter.mp hP
  obtain ⟨h1,h2⟩ := mem_product.mp hP
  obtain ⟨h11,h12⟩ := mem_Icc.mp h1
  obtain ⟨h21,h22⟩ := mem_Icc.mp h2
  exact ⟨(Int.ceil_le).mp h11, (Int.le_floor).mp h12,
    (Int.ceil_le).mp h21, (Int.le_floor).mp h22⟩

lemma interval_card (T : ℝ) (hT : 0 ≤ T) : ((Icc (1:ℤ) ⌊T⌋).card : ℝ) ≤ T := by
  rw [Int.card_Icc]
  simp only [add_sub_cancel_right]
  have hf : (0 : ℤ) ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT
  have he : (⌊T⌋.toNat : ℝ) = (⌊T⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hf
  rw [he]
  exact Int.floor_le T

lemma pts_bound (X : Data) (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hinj : ∀ q q' : Site X, Dirty.val q = Dirty.val q' → q = q')
    (G : Finset (Site X)) :
    ((pts X A B G).card : ℝ) ≤ 32*A*B*densG X G := by
  have hd : 0 < (d X G : ℤ) := by exact_mod_cast d_pos X G
  have hdr : 0 < (d X G : ℝ) := by exact_mod_cast d_pos X G
  let t : Finset Vec := (Icc (1:ℤ) ⌊16*A/(d X G : ℝ)⌋) ×ˢ (Icc (1:ℤ) ⌊2*B⌋)
  let f : Vec → Vec := fun P => (P.1 / (d X G : ℤ), P.2)
  have mapmem (P : Vec) (hP : P ∈ pts X A B G) : f P ∈ t := by
    obtain ⟨hb,hm⟩ := mem_filter.mp hP
    obtain ⟨h1,h2,h3,h4⟩ := box_bounds hb
    have hdiv := d_dvd X G P.1 hinj hm
    have hpos : 0 < P.1 := by exact_mod_cast (show (0:ℝ) < P.1 by linarith)
    have he : ((P.1 / (d X G : ℤ) : ℤ) : ℝ) * (d X G : ℝ) = (P.1 : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel hdiv
    dsimp [t,f]
    rw [mem_product, mem_Icc, mem_Icc]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact Int.ediv_pos_of_pos_of_dvd hpos hd.le hdiv
    · apply Int.le_floor.mpr
      apply (le_div_iff₀ hdr).mpr
      linarith
    · apply Int.cast_le.mp (show ((1:ℤ):ℝ) ≤ (P.2:ℝ) by norm_num; linarith)
    · exact Int.le_floor.mpr h4
  have finj : Set.InjOn f (pts X A B G) := by
    intro P hP Q hQ he
    have hp := d_dvd X G P.1 hinj (mem_filter.mp hP).2
    have hq := d_dvd X G Q.1 hinj (mem_filter.mp hQ).2
    have he1 : P.1 / (d X G : ℤ) = Q.1 / (d X G : ℤ) := congrArg Prod.fst he
    have he2 := congrArg (fun v : Vec => v.2) he
    change P.2 = Q.2 at he2
    apply Prod.ext ?_ he2
    calc P.1 = P.1 / (d X G : ℤ) * (d X G : ℤ) := (Int.ediv_mul_cancel hp).symm
      _ = Q.1 / (d X G : ℤ) * (d X G : ℤ) := by rw [he1]
      _ = Q.1 := Int.ediv_mul_cancel hq
  have hc : ((pts X A B G).card : ℝ) ≤ (t.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn f mapmem finj
  calc ((pts X A B G).card : ℝ) ≤ (t.card : ℝ) := hc
    _ = ((Icc (1:ℤ) ⌊16*A/(d X G : ℝ)⌋).card : ℝ) * ((Icc (1:ℤ) ⌊2*B⌋).card : ℝ) := by
      simp only [t, card_product, Nat.cast_mul]
    _ ≤ (16*A/(d X G : ℝ))*(2*B) := mul_le_mul
      (interval_card _ (by positivity)) (interval_card _ (by linarith))
      (Nat.cast_nonneg _) (by positivity)
    _ = 32*A*B*densG X G := by rw [dens_eq]; ring

end PairNorm559

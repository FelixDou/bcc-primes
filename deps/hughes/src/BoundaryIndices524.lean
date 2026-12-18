import BoundaryCount524

set_option backward.isDefEq.respectTransparency false

namespace BoundaryProof524
open Reg Count Dirty Engine EngineRoot RootEdge487 Finset
open Classical

abbrev Index1 (X : Data) := Selector X × ℕ
abbrev Choices2 (X : Data) := Selector X × Selector X × Tuple X × Tuple X × Tuple X
abbrev Index2 (X : Data) := Sigma (fun _ : Subsets X => Choices2 X)

noncomputable def indices1 (X : Data) (G : Finset (Site X)) (k : Kern) : Finset (Index1 X) :=
  O X G ×ˢ Icc 1 ⌊k.Y^(1/5:ℝ)⌋₊

noncomputable def choices2 (X : Data) (G : Finset (Site X)) (I : Subsets X) : Finset (Choices2 X) :=
  O X G ×ˢ O X G ×ˢ TfTuples X I.val ×ˢ
    ZTuples X I.val (I.val.max' I.property) ×ˢ ZTuples X I.val (I.val.max' I.property)

noncomputable def indices2 (X : Data) (G : Finset (Site X)) : Finset (Index2 X) :=
  univ.sigma (choices2 X G)

noncomputable def freq1 (X : Data) (G : Finset (Site X)) (ν : ℤ) (p : Index1 X) : ℤ :=
  -ν * (p.2:ℤ) * (D X G p.1:ℤ)

def rawfreq2 {X : Data} (ν : ℤ) (d d' : ℕ) (x y y' : Fin X.K → ℕ) : ℤ :=
  -ν * (((d * ∏ i, y i : ℕ):ℤ) - ((d' * ∏ i, y' i : ℕ):ℤ)) * ((∏ i, x i:ℕ):ℤ)

noncomputable def freq2 (X : Data) (G : Finset (Site X)) (ν : ℤ) (p : Index2 X) : ℤ :=
  rawfreq2 ν (D X G p.2.1) (D X G p.2.2.1) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

noncomputable def threshold2 (X : Data) (p : Index2 X) : ℝ :=
  100 * Real.exp (-(X.w (p.1.val.max' p.1.property)))

theorem card_indices1 (X : Data) (G : Finset (Site X)) (k : Kern)
    (hG : IsG (setup X) G) (hY : 0 ≤ k.Y) :
    ((indices1 X G k).card:ℝ) ≤ ((X.J:ℝ)+1)^X.K * k.Y^(1/5:ℝ) := by
  unfold indices1
  rw [card_product,O_card X G hG]
  have hI : (Icc 1 ⌊k.Y^(1/5:ℝ)⌋₊).card = ⌊k.Y^(1/5:ℝ)⌋₊ := by simp
  rw [hI]
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hY _)) (by positivity)

theorem subsets_card (X : Data) : Fintype.card (Subsets X) ≤ 2^X.K := by
  have h := Fintype.card_le_of_injective (Subtype.val : Subsets X → Finset (Fin X.K))
    Subtype.val_injective
  simpa using h

theorem choices2_card_bound (X : Data) (G : Finset (Site X)) (c : ℝ)
    (hG : IsG (setup X) G) (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i)) (I : Subsets X) :
    ((choices2 X G I).card:ℝ) ≤ ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c) := by
  have he : ((choices2 X G I).card:ℝ) = ((X.J:ℝ)+1)^(2*X.K) *
      (((TfTuples X I.val).card:ℝ) * ((ZTuples X I.val (I.val.max' I.property)).card:ℝ)^2) := by
    unfold choices2
    simp only [card_product,O_card X G hG,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [show 2*X.K = X.K+X.K by omega, pow_add]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (tuple_card_bound X c hc hP I.val (I.val.max' I.property)) (by positivity)

theorem card_indices2 (X : Data) (G : Finset (Site X)) (c : ℝ)
    (hG : IsG (setup X) G) (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i)) :
    ((indices2 X G).card:ℝ) ≤ 2^X.K * ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c) := by
  unfold indices2
  rw [card_sigma]
  push_cast
  calc (∑ I : Subsets X, ((choices2 X G I).card:ℝ))
      ≤ ∑ _I : Subsets X, ((X.J:ℝ)+1)^(2*X.K) * Real.exp (2*H X c) :=
        sum_le_sum (fun I _ => choices2_card_bound X G c hG hc hP I)
    _ = (Fintype.card (Subsets X):ℝ) * (((X.J:ℝ)+1)^(2*X.K)*Real.exp (2*H X c)) := by simp
    _ ≤ (2:ℝ)^X.K * (((X.J:ℝ)+1)^(2*X.K)*Real.exp (2*H X c)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast subsets_card X) (by positivity)
    _ = _ := by ring

theorem freq1_bound (X : Data) (G : Finset (Site X)) (k : Kern) (ν : ℤ) (c : ℝ)
    (hG : IsG (setup X) G) (hY : 0 ≤ k.Y)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (p : Index1 X) (hp : p ∈ indices1 X G k) :
    |(freq1 X G ν p:ℝ)| ≤ |(ν:ℝ)| * Real.exp ((X.J:ℝ)*H X c)*k.Y^(1/5:ℝ) := by
  have hs := mem_product.mp hp
  have hell : (p.2:ℝ) ≤ k.Y^(1/5:ℝ) :=
    (show (p.2:ℝ) ≤ (⌊k.Y^(1/5:ℝ)⌋₊:ℝ) by exact_mod_cast (mem_Icc.mp hs.2).2).trans
      (Nat.floor_le (Real.rpow_nonneg hY _))
  have hD := D_bound X G c hG hP p.1 hs.1
  have he : |(freq1 X G ν p:ℝ)| = |(ν:ℝ)| * (D X G p.1:ℝ)*(p.2:ℝ) := by
    unfold freq1
    push_cast
    have hella : |(p.2:ℝ)| = (p.2:ℝ) := abs_of_nonneg (Nat.cast_nonneg p.2)
    have hda : |(D X G p.1:ℝ)| = (D X G p.1:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul,abs_mul,abs_neg,hella,hda]
    ring
  rw [he]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hD (abs_nonneg _)) hell
    (Nat.cast_nonneg _) (by positivity)

theorem freq2_bound (X : Data) (G : Finset (Site X)) (ν : ℤ) (c : ℝ)
    (hG : IsG (setup X) G) (hc : ∀ i : Fin X.K, 0 ≤ c*X.w i)
    (hP : ∀ i : Fin X.K, ∀ p ∈ P X i, (p:ℝ) ≤ Real.exp (c*X.w i))
    (p : Index2 X) (hp : p ∈ indices2 X G) :
    |(freq2 X G ν p:ℝ)| ≤ |(ν:ℝ)| * Real.exp (((X.J:ℝ)+1)*H X c) := by
  rcases p with ⟨I,o,o',x,y,y'⟩
  have hm := (mem_sigma.mp hp).2
  rcases mem_product.mp hm with ⟨ho,hm⟩
  rcases mem_product.mp hm with ⟨ho',hm⟩
  rcases mem_product.mp hm with ⟨hx,hm⟩
  rcases mem_product.mp hm with ⟨hy,hy'⟩
  have cap (o : Selector X) (ho : o ∈ O X G) (y : Tuple X)
      (hy : y ∈ ZTuples X I.val (I.val.max' I.property)) :
      (D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) ≤
        Real.exp (((X.J:ℝ)+1)*H X c) := by
    calc (D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)
        = (D X G o:ℝ)*(((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)) := by ring
      _ ≤ Real.exp ((X.J:ℝ)*H X c)*Real.exp (H X c) :=
        mul_le_mul (D_bound X G c hG hP o ho)
          (tuple_product_bound X c hc hP I.val (I.val.max' I.property) x y hx hy)
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have ha := cap o ho y hy
  have hb := cap o' ho' y' hy'
  have hab : |(D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) -
      (D X G o':ℝ)*((∏ i,y' i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)| ≤
      Real.exp (((X.J:ℝ)+1)*H X c) := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith [show 0 ≤ (D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) by positivity,
      show 0 ≤ (D X G o':ℝ)*((∏ i,y' i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) by positivity]
  have he : (freq2 X G ν ⟨I,o,o',x,y,y'⟩:ℝ) = -(ν:ℝ)*
      ((D X G o:ℝ)*((∏ i,y i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ) -
       (D X G o':ℝ)*((∏ i,y' i:ℕ):ℝ)*((∏ i,x i:ℕ):ℝ)) := by
    unfold freq2 rawfreq2
    push_cast
    ring
  rw [he,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

end BoundaryProof524

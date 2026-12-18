import SlabCore506
import RootPathClassMap479
import RootClassEstimate479
import RootGoodConst479
import RootSandwich479
import RootVMeas479
import RootSlabEstimate479

/-! Gate proof of n71 SlabEstimate from the frozen statements of n63 PathClassMap, n66 ClassEstimate,
n68 GoodConst, n69 Sandwich and n70 VMeas; the derivation is n98's L1-L7.
`C0` is n66's constant. The arithmetic points are `φ Q = (Q₁/A, Q₂/B, cOf Q/Q₁)` for `Q ∈ boxPts A B`
with the prescribed lines; n63 turns `LineCond` into the prime conditions of `lineCount` (the band
values are injective because the bands are disjoint), so n66 counts every box. The slabs
`[i/M, i/M + 1/M)` containing a breakpoint of n68 (at most `(2R+1)·L`) or an end of the convex window
`{r : 1/16 ≤ τ_j(r) ≤ 16 ∀ j}` (at most 2) are bad; on the others either `Vset` has no point, or the
goodness tests are constant (n68) and n69 sandwiches the section between two boxes. n70 gives the
measurability for the additivity of volume. The bookkeeping is `SlabCore506.slab_sum`. -/

namespace SlabProof506
open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479 SlabCore506 MeasureTheory

/-- The real point of an integer point of the box. -/
noncomputable def phi (A B : ℝ) (Q : Vec) : ℝ × ℝ × ℝ :=
  ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1)

section
variable {X : Data}

lemma val_injective (hdisj : ∀ i j, i ≠ j → Disjoint (X.band i) (X.band j)) :
    Function.Injective (val (X := X)) := by
  rintro ⟨i, q, hq⟩ ⟨i', q', hq'⟩ h
  simp only [val] at h
  subst h
  by_cases hii : i = i'
  · subst hii
    rfl
  · exfalso
    exact Finset.disjoint_left.1 (hdisj i i' hii) (mem_filter'.1 hq).1 (mem_filter'.1 hq').1

lemma val_mem_band (q : Site X) : val q ∈ X.band q.1 := (mem_filter'.1 q.2.2).1

lemma val_prime (q : Site X) : (val q).Prime := (mem_filter'.1 q.2.2).2

lemma card_of_isG {G : Finset (Site X)} (hG : IsG (setup X) G) : G.card = X.K * (X.J + 1) := by
  calc G.card = ∑ i : Fin X.K, (G.filter (fun q : Site X => q.1 = i)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    _ = ∑ _i : Fin X.K, (X.J + 1) := Finset.sum_congr rfl (fun i _ => hG i)
    _ = X.K * (X.J + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma card_sitesOf_le {R : ℕ} (p : PathV X R) (hG : ∀ j, IsG (setup X) (p j).2) :
    (sitesOf X R p).card ≤ (2 * R + 1) * X.K * (X.J + 1) := by
  unfold sitesOf
  calc _ ≤ ∑ j : Fin (2 * R + 1), ((p j).2).card := Finset.card_biUnion_le
    _ = ∑ _j : Fin (2 * R + 1), X.K * (X.J + 1) :=
        Finset.sum_congr rfl (fun j _ => card_of_isG (hG j))
    _ = (2 * R + 1) * X.K * (X.J + 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

lemma modulus_le {R : ℕ} (p : PathV X R) {Pmax : ℝ} (hPmax : 1 ≤ Pmax)
    (hinj : Function.Injective (val (X := X))) (hle : ∀ q : Site X, (val q : ℝ) ≤ Pmax)
    (hG : ∀ j, IsG (setup X) (p j).2) :
    ((modulus (primesOf X R p) : ℕ) : ℝ) ≤ Pmax ^ ((2 * R + 1) * X.K * (X.J + 1)) := by
  unfold modulus primesOf
  rw [Finset.prod_image (fun x _ y _ h => hinj h), Nat.cast_prod]
  calc ∏ q ∈ sitesOf X R p, ((val q : ℕ) : ℝ) ≤ ∏ _q ∈ sitesOf X R p, Pmax :=
        Finset.prod_le_prod₀ (fun q _ => Nat.cast_nonneg _) (fun q _ => hle q)
    _ = Pmax ^ (sitesOf X R p).card := Finset.prod_const _
    _ ≤ Pmax ^ ((2 * R + 1) * X.K * (X.J + 1)) := pow_le_pow_right₀ hPmax (card_sitesOf_le p hG)

lemma prod_inv_eq {R : ℕ} (p : PathV X R) (hinj : Function.Injective (val (X := X))) :
    ∏ q ∈ primesOf X R p, ((q : ℝ) + 1)⁻¹ = ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹ := by
  unfold primesOf
  rw [Finset.prod_image (fun x _ y _ h => hinj h)]

lemma node_of_mem {ν : ℤ} {T : ℝ} {R : ℕ} {p : PathV X R} (hp : p ∈ closedPaths X ν T R)
    (j : Fin (2 * R + 1)) : Cnu ν (p j).1 ∧ (p j).1 ∈ boxT T ∧ IsG (setup X) (p j).2 := by
  have h1 := (mem_filter'.1 hp).1
  have h2 := Fintype.mem_piFinset.1 h1 j
  have h3 := Finset.mem_product.1 h2
  have h4 := mem_filter'.1 h3.1
  exact ⟨h4.2, h4.1, (mem_filter'.1 h3.2).2⟩

end

lemma abs_le_of_boxT {T : ℝ} {z : Vec} (h : z ∈ boxT T) :
    |(z.1 : ℝ)| ≤ T ∧ |(z.2 : ℝ)| ≤ T ∧ 0 ≤ T := by
  unfold boxT at h
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hT : (⌊T⌋ : ℝ) ≤ T := Int.floor_le T
  have h1' : (-(⌊T⌋ : ℝ)) ≤ z.1 := by exact_mod_cast h1
  have h2' : (z.1 : ℝ) ≤ ⌊T⌋ := by exact_mod_cast h2
  have h3' : (-(⌊T⌋ : ℝ)) ≤ z.2 := by exact_mod_cast h3
  have h4' : (z.2 : ℝ) ≤ ⌊T⌋ := by exact_mod_cast h4
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

lemma phi_mem_rootBox {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {Q : Vec} (hQ : Q ∈ boxPts A B) :
    phi A B Q ∈ rootBox := by
  have h := (mem_filter'.1 hQ).1
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : A ≤ (Q.1 : ℝ) := Int.ceil_le.1 h1
  have h2' : (Q.1 : ℝ) ≤ 16 * A := Int.le_floor.1 h2
  have h3' : B ≤ (Q.2 : ℝ) := Int.ceil_le.1 h3
  have h4' : (Q.2 : ℝ) ≤ 2 * B := Int.le_floor.1 h4
  have hQ1r : (0 : ℝ) < Q.1 := lt_of_lt_of_le hA h1'
  have hQ1 : (0 : ℤ) < Q.1 := by exact_mod_cast hQ1r
  have hc0 : 0 ≤ cOf Q := Int.emod_nonneg _ (ne_of_gt hQ1)
  have hc1 : cOf Q < Q.1 := Int.emod_lt_of_pos _ hQ1
  simp only [phi, rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith
  · rw [le_div_iff₀ hB]; linarith
  · rw [div_le_iff₀ hB]; linarith
  · exact div_nonneg (by exact_mod_cast hc0) hQ1r.le
  · rw [div_lt_one hQ1r]; exact_mod_cast hc1

lemma tau_window_of_InW {ν : ℤ} {A B s t0 r : ℝ} {z : Vec} (hA : 0 < A) (hs1 : 1 ≤ s)
    (hs16 : s ≤ 16) (h : InW A B (gEr ν A B s t0 r z)) :
    1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16 := by
  obtain ⟨h1, h2, -, -⟩ := h
  have h1' : A ≤ A * s * tau ((ν : ℝ) * r) z := h1
  have h2' : A * s * tau ((ν : ℝ) * r) z ≤ 16 * A := h2
  generalize tau ((ν : ℝ) * r) z = τ at h1' h2' ⊢
  have e1 : A * 1 ≤ A * (s * τ) := by linarith [mul_assoc A s τ]
  have hsτ1 : 1 ≤ s * τ := le_of_mul_le_mul_left e1 hA
  have e2 : A * (s * τ) ≤ A * 16 := by linarith [mul_assoc A s τ]
  have hsτ2 : s * τ ≤ 16 := le_of_mul_le_mul_left e2 hA
  have hτ0 : 0 < τ := by nlinarith
  constructor
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 16 - s) hτ0.le]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) hτ0.le]

lemma tau_mid (ν : ℤ) (z : Vec) {x y w : ℝ} (hxy : x ≤ y) (hyw : y ≤ w)
    (hx : 1 / 16 ≤ tau ((ν : ℝ) * x) z ∧ tau ((ν : ℝ) * x) z ≤ 16)
    (hw : 1 / 16 ≤ tau ((ν : ℝ) * w) z ∧ tau ((ν : ℝ) * w) z ≤ 16) :
    1 / 16 ≤ tau ((ν : ℝ) * y) z ∧ tau ((ν : ℝ) * y) z ≤ 16 := by
  unfold tau at *
  rcases le_total 0 ((ν : ℝ) * z.2) with hc | hc
  · have e1 := mul_le_mul_of_nonneg_right hxy hc
    have e2 := mul_le_mul_of_nonneg_right hyw hc
    constructor <;> nlinarith
  · have e1 := mul_le_mul_of_nonpos_right hxy hc
    have e2 := mul_le_mul_of_nonpos_right hyw hc
    constructor <;> nlinarith

theorem slabEstimate (h63 : PathClassMap) (h66 : ClassEstimate) (h68 : GoodConst)
    (h69 : Sandwich) (h70 : VMeas) : SlabEstimate := by
  classical
  obtain ⟨C0, hC0, hCE⟩ := h66
  refine ⟨C0, hC0, ?_⟩
  intro X k ν A B T Pmax R M p hA hB hν hY hM hPmax _hR hband hdisj hp hcoh
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hAB : (0 : ℝ) < A * B := mul_pos hA0 hB0
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hnode := node_of_mem hp
  have hT0 : 0 ≤ T := (abs_le_of_boxT (hnode 0).2.1).2.2
  have hz2 : ∀ j, |(((p j).1.2 : ℤ) : ℝ)| ≤ T := fun j => (abs_le_of_boxT (hnode j).2.1).2.1
  have hG : ∀ j, IsG (setup X) (p j).2 := fun j => (hnode j).2.2
  have hinj := val_injective hdisj
  have hle : ∀ q : Site X, (val q : ℝ) ≤ Pmax := fun q => (hband q.1 (val q) (val_mem_band q)).2.1
  -- n63: the prescribed lines are conditions at the actual primes
  have hline := h63.1 X ν R p hinj hcoh
  have hSp : ∀ q ∈ primesOf X R p, q.Prime ∧ ¬ (q : ℤ) ∣ ν := by
    intro q hq
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨val_prime s, (hband s.1 (val s) (val_mem_band s)).2.2⟩
  -- the constants
  obtain ⟨Smax, hSmax⟩ : ∃ S : ℝ, S = Pmax ^ ((2 * R + 1) * X.K * (X.J + 1)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = A * B / (Real.pi ^ 2 / 6) * w := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C0 * A * B * Smax ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 4 * (4096 * |(ν : ℝ)| * T / M) +
      60 * (512 * |(ν : ℝ)| * T / M + 16 * |(ν : ℝ)| * T / (A * B)) +
      16 * (4096 * |(ν : ℝ)| * T / M) * (512 * |(ν : ℝ)| * T / M + 16 * |(ν : ℝ)| * T / (A * B)) :=
    ⟨_, rfl⟩
  have hSmax1 : 1 ≤ Smax := by rw [hSmax]; exact one_le_pow₀ hPmax
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact Finset.prod_nonneg (fun q _ => by positivity)
  have hw1 : w ≤ 1 := by
    rw [hw]
    exact Finset.prod_le_one₀ (fun q _ => by positivity)
      (fun q _ => inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    have := Real.pi_gt_three
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hpi0 : (0 : ℝ) < Real.pi ^ 2 / 6 := lt_of_lt_of_le one_pos hpi
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (div_nonneg hAB.le hpi0.le) hw0
  have hDle : D ≤ A * B := by
    rw [hD]
    calc A * B / (Real.pi ^ 2 / 6) * w ≤ A * B / (Real.pi ^ 2 / 6) * 1 :=
          mul_le_mul_of_nonneg_left hw1 (div_nonneg hAB.le hpi0.le)
      _ ≤ A * B := by rw [mul_one]; exact div_le_self hAB.le hpi
  have hmin : 0 ≤ (min A B) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg (le_min hA0.le hB0.le) _
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 hA0.le) hB0.le)
      (pow_nonneg (by linarith) 4)) hmin
  have hH0 : 0 ≤ H := by
    have hνT : 0 ≤ |(ν : ℝ)| * T := mul_nonneg (abs_nonneg _) hT0
    have t1 : 0 ≤ 4096 * |(ν : ℝ)| * T / M := by
      rw [mul_assoc]; exact div_nonneg (mul_nonneg (by norm_num) hνT) hM0.le
    have t2 : 0 ≤ 512 * |(ν : ℝ)| * T / M := by
      rw [mul_assoc]; exact div_nonneg (mul_nonneg (by norm_num) hνT) hM0.le
    have t3 : 0 ≤ 16 * |(ν : ℝ)| * T / (A * B) := by
      rw [mul_assoc]; exact div_nonneg (mul_nonneg (by norm_num) hνT) hAB.le
    have t4 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) t1) (add_nonneg t2 t3)
    rw [hH]
    linarith
  -- the counted points
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset Vec, Ω = (boxPts A B).filter (fun Q => LineCond X ν R p Q) :=
    ⟨_, rfl⟩
  have hN : ((Ncount X k ν A B R p : ℕ) : ℝ) = cnt Ω (phi A B) (Vset X k ν A B R p) := by
    congr 1
    unfold Ncount cnt
    rw [hΩ, Finset.filter_filter]
    congr 1
    apply filter_congr'
    intro Q hQ
    have hb := phi_mem_rootBox hA0 hB0 hQ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, show phi A B Q ∈ rootBox ∧ Vcond X k ν A B R p (phi A B Q) from ⟨hb, h1⟩⟩
    · rintro ⟨h2, h3⟩
      exact ⟨(show phi A B Q ∈ rootBox ∧ Vcond X k ν A B R p (phi A B Q) from h3).2, h2⟩
  have hmain : mainN X k ν A B R p = D * (volume (Vset X k ν A B R p)).toReal := by
    unfold mainN
    rw [hD, hw]
  -- n66 on every box
  have hlc : ∀ I1 I2 I3 : Set ℝ, lineCount A B ν (primesOf X R p) (lambdaOf X R p) I1 I2 I3 =
      cnt Ω (phi A B) (I1 ×ˢ I2 ×ˢ I3) := by
    intro I1 I2 I3
    unfold lineCount cnt
    rw [hΩ, Finset.filter_filter]
    congr 1
    apply filter_congr'
    intro Q _
    rw [hline Q]
    simp only [phi, Set.mem_prod]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h4, h1, h2, h3⟩
    · rintro ⟨h4, h1, h2, h3⟩
      exact ⟨h1, h2, h3, h4⟩
  have hbox : ∀ a1 b1 a2 b2 : ℝ, 1 ≤ a1 → b1 ≤ 16 → 1 ≤ a2 → b2 ≤ 2 → ∀ i < M,
      |(cnt Ω (phi A B) (Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i) : ℝ) -
        D * (max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M))| ≤ E := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 i hi
    by_cases h12 : a1 ≤ b1 ∧ a2 ≤ b2
    · have key := hCE A B ν (primesOf X R p) (lambdaOf X R p) a1 b1 a2 b2 ((i : ℝ) / M)
        ((i : ℝ) / M + 1 / M) (Set.Icc a1 b1) (Set.Icc a2 b2) (slab M i) hA hB hSp ha1 h12.1 hb1
        ha2 h12.2 hb2 (div_nonneg (Nat.cast_nonneg _) hM0.le) (by linarith [div_pos one_pos hM0])
        (slab_end_le_one hM hi) Set.Ioo_subset_Icc_self subset_rfl Set.Ioo_subset_Icc_self
        subset_rfl Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self (slab_sub hM hi)
      rw [hlc, prod_inv_eq p hinj] at key
      have hmod : ((modulus (primesOf X R p) : ℕ) : ℝ) ^ 4 ≤ Smax ^ 4 := by
        rw [hSmax]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (modulus_le p hPmax hinj hle hG) 4
      have herr : C0 * A * B * ((modulus (primesOf X R p) : ℕ) : ℝ) ^ 4 *
          (min A B) ^ (-(1 / 100 : ℝ)) ≤ E := by
        rw [hE]
        have h2 : 0 ≤ C0 * A * B := mul_nonneg (mul_nonneg hC0 hA0.le) hB0.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmod h2) hmin
      have hmt : A * B * (b1 - a1) * (b2 - a2) * ((i : ℝ) / M + 1 / M - (i : ℝ) / M) /
          (Real.pi ^ 2 / 6) * ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹ =
          D * (max 0 (b1 - a1) * max 0 (b2 - a2) * (1 / M)) := by
        rw [max_eq_right (sub_nonneg.2 h12.1), max_eq_right (sub_nonneg.2 h12.2), hD, hw]
        ring
      have key2 := key.trans herr
      rwa [hmt] at key2
    · have hempty : Set.Icc a1 b1 ×ˢ Set.Icc a2 b2 ×ˢ slab M i = ∅ := by
        rcases not_and_or.1 h12 with h | h
        · rw [Set.Icc_eq_empty h, Set.empty_prod]
        · rw [Set.Icc_eq_empty h, Set.empty_prod, Set.prod_empty]
      have hmax : max 0 (b1 - a1) * max 0 (b2 - a2) = 0 := by
        rcases not_and_or.1 h12 with h | h
        · rw [max_eq_left (show b1 - a1 ≤ 0 by linarith [not_le.1 h]), zero_mul]
        · rw [max_eq_left (show b2 - a2 ≤ 0 by linarith [not_le.1 h]), mul_zero]
      rw [hempty, cnt_empty, hmax, zero_mul, mul_zero, Nat.cast_zero, sub_zero, abs_zero]
      exact hE0
  -- n68: breakpoints, and the window of the positions
  choose Bpj hBpcard hBpconst using fun j : Fin (2 * R + 1) =>
    h68 X k ν Pmax (p j).1 (p j).2 hν hY hPmax (hnode j).1.1 (hG j)
      (fun i q hq => (hband i q hq).2.1)
  obtain ⟨Lc, hLc⟩ : ∃ L : ℕ, L = (2 * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1) * (X.K + 1) *
      (2 * (256 * ν.natAbs * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1)) := ⟨_, rfl⟩
  have hBpL : ∀ j, (Bpj j).card ≤ Lc := fun j => by rw [hLc]; exact hBpcard j
  obtain ⟨Bp, hBp⟩ : ∃ Bp : Finset ℝ, Bp = Finset.univ.biUnion Bpj := ⟨_, rfl⟩
  have hmemBp : ∀ (j : Fin (2 * R + 1)) (r : ℝ), r ∈ Bpj j → r ∈ Bp := by
    intro j r h
    rw [hBp]
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h⟩
  have hBpcard' : Bp.card ≤ (2 * R + 1) * Lc := by
    rw [hBp]
    calc _ ≤ ∑ j : Fin (2 * R + 1), (Bpj j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (2 * R + 1), Lc := Finset.sum_le_sum (fun j _ => hBpL j)
      _ = (2 * R + 1) * Lc := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨Cτ, hCτ⟩ : ∃ C : Set ℝ, C = {r : ℝ | ∀ j : Fin (2 * R + 1),
      1 / 16 ≤ tau ((ν : ℝ) * r) (p j).1 ∧ tau ((ν : ℝ) * r) (p j).1 ≤ 16} := ⟨_, rfl⟩
  have hCconv : ∀ x y z : ℝ, x ≤ y → y ≤ z → x ∈ Cτ → z ∈ Cτ → y ∈ Cτ := by
    intro x y z hxy hyz hx hz
    simp only [hCτ, Set.mem_ofPred_eq] at hx hz ⊢
    exact fun j => tau_mid ν (p j).1 hxy hyz (hx j) (hz j)
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset ℕ, Bad = (Finset.range M).filter (fun i =>
      (∃ b ∈ Bp, b ∈ slab M i) ∨ ((∃ x ∈ slab M i, x ∈ Cτ) ∧ (∃ y ∈ slab M i, y ∉ Cτ))) :=
    ⟨_, rfl⟩
  have hBadcard : Bad.card ≤ nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) := by
    have hsub : Bad ⊆ (Finset.range M).filter (fun i => ∃ b ∈ Bp, b ∈ slab M i) ∪
        (Finset.range M).filter (fun i => (∃ x ∈ slab M i, x ∈ Cτ) ∧ (∃ y ∈ slab M i, y ∉ Cτ)) := by
      intro i hi
      rw [hBad] at hi
      obtain ⟨hi1, hi2⟩ := mem_filter'.1 hi
      rcases hi2 with h | h
      · exact Finset.mem_union_left _ (mem_filter'.2 ⟨hi1, h⟩)
      · exact Finset.mem_union_right _ (mem_filter'.2 ⟨hi1, h⟩)
    calc Bad.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ Bp.card + 2 := Nat.add_le_add (breakpoint_count Bp M hM) (boundary_count Cτ hCconv M hM)
      _ ≤ (2 * R + 1) * Lc + 4 := Nat.add_le_add hBpcard' (by norm_num)
      _ = _ := by rw [hLc]; rfl
  -- the slabs outside Bad
  have hgood : ∀ i < M, i ∉ Bad → Vset X k ν A B R p ∩ slabSet M i = ∅ ∨
      ∃ sI tI sO tO : ℝ × ℝ, 1 ≤ sO.1 ∧ sO.2 ≤ 16 ∧ 1 ≤ tO.1 ∧ tO.2 ≤ 2 ∧
        sO.1 ≤ sI.1 ∧ sI.2 ≤ sO.2 ∧ tO.1 ≤ tI.1 ∧ tI.2 ≤ tO.2 ∧
        Set.Icc sI.1 sI.2 ×ˢ Set.Icc tI.1 tI.2 ×ˢ slab M i ⊆ Vset X k ν A B R p ∧
        Vset X k ν A B R p ∩ slabSet M i ⊆ Set.Icc sO.1 sO.2 ×ˢ Set.Icc tO.1 tO.2 ×ˢ slab M i ∧
        max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) - max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1)
          ≤ H := by
    intro i hi hnb
    have hnb' : ¬ ((∃ b ∈ Bp, b ∈ slab M i) ∨
        ((∃ x ∈ slab M i, x ∈ Cτ) ∧ (∃ y ∈ slab M i, y ∉ Cτ))) := by
      intro h
      exact hnb (by rw [hBad]; exact mem_filter'.2 ⟨Finset.mem_range.2 hi, h⟩)
    obtain ⟨hnoBp, hnbd⟩ := not_or.1 hnb'
    have hVC : ∀ q ∈ Vset X k ν A B R p, q.2.2 ∈ Cτ := by
      rintro ⟨s, t0, r⟩ hq
      have hq' : (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r) := hq
      obtain ⟨hbx, hV⟩ := hq'
      simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at hbx
      simp only [hCτ, Set.mem_ofPred_eq]
      exact fun j => tau_window_of_InW hA0 hbx.1.1 hbx.1.2 (hV j).1
    by_cases hin : ∃ x ∈ slab M i, x ∈ Cτ
    · have hall : ∀ y ∈ slab M i, y ∈ Cτ := by
        intro y hy
        by_contra hyC
        exact hnbd ⟨hin, ⟨y, hy, hyC⟩⟩
      have hwin : ∀ j : Fin (2 * R + 1), ∀ r ∈ slab M i,
          1 / 16 ≤ tau ((ν : ℝ) * r) (p j).1 ∧ tau ((ν : ℝ) * r) (p j).1 ≤ 16 := by
        intro j r hr
        have h := hall r hr
        simp only [hCτ, Set.mem_ofPred_eq] at h
        exact h j
      have hconst : ∀ j : Fin (2 * R + 1), ∀ r ∈ slab M i, ∀ r' ∈ slab M i,
          ((Test1r X k (p j).2 (rhoR ν r (p j).1) ∧ Test2r X (p j).2 (rhoR ν r (p j).1)) ↔
            (Test1r X k (p j).2 (rhoR ν r' (p j).1) ∧ Test2r X (p j).2 (rhoR ν r' (p j).1))) := by
        intro j
        exact hBpconst j ((i : ℝ) / M) ((i : ℝ) / M + 1 / M)
          (div_nonneg (Nat.cast_nonneg _) hM0.le) (slab_end_le_one hM hi) (hwin j)
          (fun r hr hrB => hnoBp ⟨r, hmemBp j r hrB, hr⟩)
      by_cases hgall : ∀ r ∈ slab M i, ∀ j : Fin (2 * R + 1),
          Test1r X k (p j).2 (rhoR ν r (p j).1) ∧ Test2r X (p j).2 (rhoR ν r (p j).1)
      · right
        obtain ⟨sI, tI, sO, tO, h1, h2, h3, h4, h5, h6, h7, h8, hIn, hOut, hgap⟩ :=
          h69 ν A B T ((i : ℝ) / M) (1 / M) (2 * R + 1) (fun j => (p j).1) hA0 hB0
            (div_pos one_pos hM0) hT0 hz2 hwin
        refine ⟨sI, tI, sO, tO, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_⟩
        · rintro ⟨s, t0, r⟩ ⟨hs, ht, hr⟩
          show (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r)
          refine ⟨?_, fun j => ⟨hIn r hr s hs t0 ht j, hgall r hr j⟩⟩
          simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico]
          exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            slab_nonneg hr, slab_lt_one hM hi hr⟩
        · rintro ⟨s, t0, r⟩ ⟨hq, hr⟩
          have hq' : (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r) := hq
          obtain ⟨hbx, hV⟩ := hq'
          simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at hbx
          obtain ⟨hsO, htO⟩ := hOut r hr s t0 hbx.1.1 hbx.1.2 hbx.2.1.1 hbx.2.1.2
            (fun j => (hV j).1)
          exact ⟨hsO, htO, hr⟩
        · calc _ ≤ _ := hgap
            _ = H := by rw [hH]; simp only [mul_one_div]
      · left
        obtain ⟨r0, hr0, j0, hj0⟩ : ∃ r0 ∈ slab M i, ∃ j0 : Fin (2 * R + 1),
            ¬ (Test1r X k (p j0).2 (rhoR ν r0 (p j0).1) ∧
              Test2r X (p j0).2 (rhoR ν r0 (p j0).1)) := by
          by_contra hcon
          exact hgall (fun r hr j => by_contra (fun hn => hcon ⟨r, hr, j, hn⟩))
        apply Set.eq_empty_of_forall_notMem
        rintro ⟨s, t0, r⟩ ⟨hq, hr⟩
        have hq' : (s, t0, r) ∈ rootBox ∧ Vcond X k ν A B R p (s, t0, r) := hq
        exact hj0 ((hconst j0 r hr r0 hr0).1 (hq'.2 j0).2)
    · left
      apply Set.eq_empty_of_forall_notMem
      rintro q ⟨hq, hr⟩
      exact hin ⟨q.2.2, hr, hVC q hq⟩
  -- assemble
  have hsum := slab_sum Ω (phi A B) (Vset X k ν A B R p) (h70 X k ν A B R p)
    (fun q hq => (show q ∈ rootBox ∧ Vcond X k ν A B R p q from hq).1) M hM
    D (A * B) E H _ Bad hD0 hDle hE0 hH0 hbox hBadcard hgood
  rw [hN, hmain]
  calc _ ≤ _ := hsum
    _ = A * B * slabErr C0 A B (Pmax ^ ((2 * R + 1) * X.K * (X.J + 1))) T M
          (nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K))) ν := by
      unfold slabErr
      rw [← hSmax, hE, hH]
      ring

end SlabProof506

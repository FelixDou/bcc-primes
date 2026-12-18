import CleanDefs

/-!
# module 2 of the proof of `Clean.EnlErr` (n22): combinatorics of `Above H`.

For every `Reg.Setup D` and every shared `H` (`Clean.IsShared`):
* `band_one`: for `G ⊇ H` with `IsG D G`, `G \ H` meets every band in exactly one site;
* `exists_transversal`, `transversal_inj`: such a set is the image of `o : Fin K → S` with `band (o i) = i`
 (from Dirty R271Gen);
* `prod_band`: `∏_{p ∈ G \ H} φ (band p) = ∏_i φ i`; `sum_le_K`: `∑_{p ∈ G \ H} f p ≤ K c` if `f ≤ c`;
* `group_sum`: if `ν ≥ 0` has mass `≤ 1` on every band, then for `x ∉ H`,
 `∑_{G ⊇ H, IsG G, x ∈ G} ∏_{p ∈ G \ H} ν p ≤ ν x` (line 771: `∑_p ν_i(p) ≤ 1`).
-/

namespace Clean.Enl

open Reg

variable {D : Setup}

/-- If `G` meets every band in `J+1` sites and `G ∩ H` in `J`, then `G \ H` meets every band once. -/
theorem card_sdiff_band (G H : Finset D.S) (hG : IsG D G)
    (hJ : ∀ i : Fin D.K, ((G ∩ H).filter (fun p => D.band p = i)).card = D.J) (i : Fin D.K) :
    ((G \ H).filter (fun p => D.band p = i)).card = 1 := by
  have hsub : (G ∩ H).filter (fun p => D.band p = i) ⊆ G.filter (fun p => D.band p = i) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : (G \ H).filter (fun p => D.band p = i) =
      G.filter (fun p => D.band p = i) \ (G ∩ H).filter (fun p => D.band p = i) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, hG i, hJ i]
  omega

/-- Above a shared `H`, `G \ H` meets every band once. -/
theorem band_one {H G : Finset D.S} (hH : IsShared D H) (hG : IsG D G) (hHG : H ⊆ G)
    (i : Fin D.K) : ((G \ H).filter (fun p => D.band p = i)).card = 1 := by
  apply card_sdiff_band G H hG _ i
  intro j
  rw [Finset.inter_eq_right.2 hHG]
  exact hH j

/-- A set meeting every band once is the image of a transversal `o` with `band (o i) = i`. -/
theorem exists_transversal (A : Finset D.S)
    (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1) :
    ∃ o : Fin D.K → D.S, (∀ i, o i ∈ A ∧ D.band (o i) = i) ∧ A = Finset.univ.image o ∧
      (∀ i, A.filter (fun p => D.band p = i) = {o i}) := by
  have h : ∀ i, ∃ a, A.filter (fun p => D.band p = i) = {a} := fun i => Finset.card_eq_one.1 (hA i)
  choose o ho using h
  have hmem : ∀ i, o i ∈ A ∧ D.band (o i) = i := by
    intro i
    have : o i ∈ A.filter (fun p => D.band p = i) := by rw [ho i]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.1 this
  refine ⟨o, hmem, ?_, ho⟩
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hq
    refine ⟨D.band q, ?_⟩
    have : q ∈ A.filter (fun p => D.band p = D.band q) := Finset.mem_filter.2 ⟨hq, rfl⟩
    rw [ho] at this
    exact (Finset.mem_singleton.1 this).symm
  · rintro ⟨i, rfl⟩
    exact (hmem i).1

/-- A transversal is injective. -/
theorem transversal_inj {o : Fin D.K → D.S} (ho : ∀ i, D.band (o i) = i) :
    Function.Injective o := by
  intro i j h
  rw [← ho i, ← ho j, h]

/-- Over a set meeting every band once, a product of a function of the band is the product over bands. -/
theorem prod_band {M : Type} [CommMonoid M] (A : Finset D.S)
    (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1) (φ : Fin D.K → M) :
    ∏ p ∈ A, φ (D.band p) = ∏ i, φ i := by
  obtain ⟨o, ho, hAo, -⟩ := exists_transversal A hA
  rw [hAo, Finset.prod_image (fun i _ j _ h => transversal_inj (fun i => (ho i).2) h)]
  exact Finset.prod_congr rfl (fun i _ => by rw [(ho i).2])

/-- A set meeting every band once has `K` elements. -/
theorem card_band_one (A : Finset D.S)
    (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1) : A.card = D.K := by
  obtain ⟨o, ho, hAo, -⟩ := exists_transversal A hA
  rw [hAo, Finset.card_image_of_injective _ (transversal_inj (fun i => (ho i).2))]
  simp

/-- Over a set meeting every band once, a sum of terms `≤ c` is `≤ K c`. -/
theorem sum_le_K (A : Finset D.S) (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1)
    (f : D.S → ℝ) (c : ℝ) (hf : ∀ p ∈ A, f p ≤ c) : ∑ p ∈ A, f p ≤ (D.K : ℝ) * c := by
  calc ∑ p ∈ A, f p ≤ ∑ _p ∈ A, c := Finset.sum_le_sum hf
    _ = (D.K : ℝ) * c := by rw [Finset.sum_const, card_band_one A hA, nsmul_eq_mul]

open Classical in
/-- The groups above `H` containing `x`. -/
noncomputable def grpsX (H : Finset D.S) (x : D.S) : Finset (Finset D.S) :=
  Finset.univ.filter (fun G : Finset D.S => IsG D G ∧ H ⊆ G ∧ x ∈ G)

open Classical in
/-- The group sum (line 771): `∑_{G ⊇ H, x ∈ G} ∏_{p ∈ G \ H} ν p ≤ ν x` when every band has
`ν`-mass at most `1`. -/
theorem group_sum (H : Finset D.S) (hH : IsShared D H) (ν : D.S → ℝ) (hν : ∀ p, 0 ≤ ν p)
    (hmass : ∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), ν p ≤ 1)
    (x : D.S) (hx : x ∉ H) :
    ∑ G ∈ grpsX H x, ∏ p ∈ G \ H, ν p ≤ ν x := by
  -- the factor sets
  let T : Fin D.K → Finset D.S := fun i =>
    if i = D.band x then {x} else Finset.univ.filter (fun p => D.band p = i ∧ p ∉ H)
  let Φ : (Fin D.K → D.S) → Finset D.S := fun o => H ∪ Finset.univ.image o
  have hTband : ∀ o ∈ Fintype.piFinset T, ∀ i, D.band (o i) = i ∧ o i ∉ H := by
    intro o ho i
    have hi := Fintype.mem_piFinset.1 ho i
    by_cases h : i = D.band x
    · simp only [T, if_pos h, Finset.mem_singleton] at hi
      rw [hi, h]; exact ⟨rfl, hx⟩
    · simp only [T, if_neg h, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
  -- every group above `H` containing `x` is some `Φ o`
  have hsub : grpsX H x ⊆ (Fintype.piFinset T).image Φ := by
    intro G hG
    simp only [grpsX, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨hIs, hHG, hxG⟩ := hG
    obtain ⟨o, ho, hAo, hfil⟩ := exists_transversal (G \ H) (band_one hH hIs hHG)
    refine Finset.mem_image.2 ⟨o, Fintype.mem_piFinset.2 (fun i => ?_), ?_⟩
    · by_cases h : i = D.band x
      · simp only [T, if_pos h, Finset.mem_singleton]
        have hx' : x ∈ (G \ H).filter (fun p => D.band p = i) :=
          Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hxG, hx⟩, h.symm⟩
        rw [hfil i] at hx'
        exact (Finset.mem_singleton.1 hx').symm
      · simp only [T, if_neg h, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(ho i).2, (Finset.mem_sdiff.1 (ho i).1).2⟩
    · simp only [Φ]
      rw [← hAo]
      exact Finset.union_sdiff_of_subset hHG
  -- the weight of `Φ o` is `∏_i ν (o i)`
  have hw : ∀ o ∈ Fintype.piFinset T, ∏ p ∈ Φ o \ H, ν p = ∏ i, ν (o i) := by
    intro o ho
    have hdis : Φ o \ H = Finset.univ.image o := by
      ext p
      simp only [Φ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inr ⟨i, rfl⟩, (hTband o ho i).2⟩
    rw [hdis, Finset.prod_image (fun i _ j _ h => transversal_inj (fun i => (hTband o ho i).1) h)]
  have hnn : ∀ G : Finset D.S, 0 ≤ ∏ p ∈ G \ H, ν p := fun G =>
    Finset.prod_nonneg (fun p _ => hν p)
  calc ∑ G ∈ grpsX H x, ∏ p ∈ G \ H, ν p
      ≤ ∑ G ∈ (Fintype.piFinset T).image Φ, ∏ p ∈ G \ H, ν p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun G _ _ => hnn G)
    _ ≤ ∑ o ∈ Fintype.piFinset T, ∏ p ∈ Φ o \ H, ν p :=
        Finset.sum_image_le_of_nonneg (fun G _ => hnn G)
    _ = ∑ o ∈ Fintype.piFinset T, ∏ i, ν (o i) := Finset.sum_congr rfl hw
    _ = ∏ i, ∑ p ∈ T i, ν p := (Finset.prod_univ_sum T (fun _ p => ν p)).symm
    _ ≤ ∏ i, (if i = D.band x then ν x else 1) := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.sum_nonneg (fun p _ => hν p)
        · intro i _
          by_cases h : i = D.band x
          · simp only [T, if_pos h, Finset.sum_singleton, le_refl]
          · simp only [T, if_neg h]
            refine le_trans ?_ (hmass i)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact hp.1
            · intro p _ _; exact hν p
    _ = ν x := Fintype.prod_ite_eq' (D.band x) (fun _ => ν x)

end Clean.Enl

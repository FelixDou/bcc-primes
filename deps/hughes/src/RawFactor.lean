import DirtyDefs

/-! Prototype. Unique-factorization split of line 806:
the integer `DZ` fixes `D` (the common sites `G ∩ G'`, hence the omission) and `Z` (the promoted
sites of the bands `I \ {i*}`), because the primes of `D` lie in `G'` and those of `Z` in `E'`,
which is disjoint from `G'`. Uses only the disjointness of the bands (through injectivity of
`val`); primality comes from the definition of the sites. -/

namespace Dirty
namespace RawProto

open Reg Count

/-- Disjoint bands make the prime of a site determine the site. -/
theorem val_injective (X : Data) (hB : BandHyp X) : Function.Injective (val (X := X)) := by
  rintro ⟨i1, p1, hp1⟩ ⟨i2, p2, hp2⟩ h
  simp only [val] at h
  subst h
  have hi : i1 = i2 := by
    by_contra hne
    exact Finset.disjoint_left.1 (hB.2 i1 i2 hne) (Finset.mem_filter.1 hp1).1
      (Finset.mem_filter.1 hp2).1
  subst hi
  rfl

/-- Every site is a prime. -/
theorem val_prime (X : Data) (q : Site X) : (val q).Prime := (Finset.mem_filter.1 q.2.2).2

/-- A product of distinct primes determines its set (generic). -/
theorem prod_inj {α : Type*} [DecidableEq α] (v : α → ℕ) (S1 S2 : Finset α)
    (hinj : Function.Injective v) (hpr : ∀ q, (v q).Prime)
    (h : ∏ q ∈ S1, v q = ∏ q ∈ S2, v q) : S1 = S2 := by
  have e : ∀ S : Finset α, (∏ q ∈ S, v q).primeFactors = S.image v := by
    intro S
    have : ∏ q ∈ S, v q = ∏ x ∈ S.image v, x := by
      rw [Finset.prod_image (fun a _ b _ hab => hinj hab)]
    rw [this, Nat.primeFactors_prod]
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hp
    exact hpr q
  have himg : S1.image v = S2.image v := by rw [← e S1, ← e S2, h]
  exact Finset.image_injective hinj himg

/-- Splitting a set `C ∪ Z` with `C ⊆ A` and `Z` disjoint from `A` (generic). -/
theorem split_eq {α : Type*} [DecidableEq α] (A C1 C2 Z1 Z2 : Finset α)
    (hC1 : C1 ⊆ A) (hC2 : C2 ⊆ A) (hZ1 : Disjoint Z1 A) (hZ2 : Disjoint Z2 A)
    (h : C1 ∪ Z1 = C2 ∪ Z2) : C1 = C2 ∧ Z1 = Z2 := by
  have eC : ∀ C Z : Finset α, C ⊆ A → Disjoint Z A → (C ∪ Z) ∩ A = C := by
    intro C Z hC hZ
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hC,
      Finset.disjoint_iff_inter_eq_empty.1 hZ, Finset.union_empty]
  have eZ : ∀ C Z : Finset α, C ⊆ A → Disjoint Z A → (C ∪ Z) \ A = Z := by
    intro C Z hC hZ
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hC, Finset.empty_union,
      Finset.sdiff_eq_self_of_disjoint hZ]
  exact ⟨by rw [← eC C1 Z1 hC1 hZ1, ← eC C2 Z2 hC2 hZ2, h],
    by rw [← eZ C1 Z1 hC1 hZ1, ← eZ C2 Z2 hC2 hZ2, h]⟩

/-- Line 806 against the frozen sites: if `D₁Z₁ = D₂Z₂` where `Dₖ = ∏_{Cₖ} val`, `Cₖ ⊆ A` (for the paper
`Cₖ = G ∩ G'`, `A = G'`) and `Zₖ = ∏_{Sₖ} val` with `Sₖ` disjoint from `A` (`Sₖ ⊆ E'`), then `C₁ = C₂`
and `S₁ = S₂`. -/
theorem dz_split (X : Data) (hB : BandHyp X) (A C1 C2 S1 S2 : Finset (Site X))
    (hC1 : C1 ⊆ A) (hC2 : C2 ⊆ A) (hS1 : Disjoint S1 A) (hS2 : Disjoint S2 A)
    (h : (∏ q ∈ C1, val q) * (∏ q ∈ S1, val q) = (∏ q ∈ C2, val q) * (∏ q ∈ S2, val q)) :
    C1 = C2 ∧ S1 = S2 := by
  have d1 : Disjoint C1 S1 := Finset.disjoint_of_subset_left hC1 hS1.symm
  have d2 : Disjoint C2 S2 := Finset.disjoint_of_subset_left hC2 hS2.symm
  rw [← Finset.prod_union d1, ← Finset.prod_union d2] at h
  exact split_eq A C1 C2 S1 S2 hC1 hC2 hS1 hS2
    (prod_inj (val (X := X)) _ _ (val_injective X hB) (val_prime X) h)

/-- The same for the frozen `Dprod`: two rows `s₁, s₂` of one column `t` with
`Dprod s₁ t · Z₁ = Dprod s₂ t · Z₂` (`Zₖ` supported off `G'`) have the same common sites. -/
theorem dprod_split (X : Data) (hB : BandHyp X) (s1 s2 t : State (setup X))
    (S1 S2 : Finset (Site X)) (hS1 : Disjoint S1 (grp t)) (hS2 : Disjoint S2 (grp t))
    (h : Dprod X s1 t * (∏ q ∈ S1, val q) = Dprod X s2 t * (∏ q ∈ S2, val q)) :
    grp s1 ∩ grp t = grp s2 ∩ grp t ∧ S1 = S2 :=
  dz_split X hB (grp t) _ _ S1 S2 Finset.inter_subset_right Finset.inter_subset_right hS1 hS2 h

/-- `p* ∤ P`: a site outside `G'` does not divide `∏ G'` (line 801, "because `E' ∩ G' = ∅`"). -/
theorem not_dvd_prod (X : Data) (hB : BandHyp X) (A : Finset (Site X)) (q : Site X) (hq : q ∉ A) :
    ¬ (val q ∣ ∏ r ∈ A, val r) := by
  intro hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff (val_prime X q).prime _).1 hd
  have := (Nat.prime_dvd_prime_iff_eq (val_prime X q) (val_prime X r)).1 hqr
  exact hq (val_injective X hB this ▸ hr)

end RawProto
end Dirty

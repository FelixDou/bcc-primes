import PairPins537

namespace PairPinsProof537
open Reg Count Dirty Engine EngineRoot EnginePair Matrix
noncomputable section

-- The singleton model fixture follows the construction used in RootStatePinsProof,
-- in a fresh namespace. Arithmetic states below use the original frozen AState.
def point : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst z
    norm_num [Primitive, e1]
  root_mem := by simp
  ratio_bounds := by
    intro z hz z' hz'
    simp only [Finset.mem_singleton] at hz hz'
    subst z
    subst z'
    norm_num [tau, e1]

def fixture : Data where
  K := 1
  J := 0
  band := fun _ => {2}
  w := fun _ => 0
  ρ := 0
  Zz := point
  W := ⟨fun _ => (0, 1), by
    intro z
    have hz : z.val = e1 := by simpa [point] using z.property
    simp [hz, Count.det, e1]⟩

def site : Site fixture :=
  ⟨⟨0, by decide⟩, 2, by change 2 ∈ ({2} : Finset ℕ).filter Nat.Prime; norm_num⟩

theorem index_eq (i : Fin fixture.K) : i = site.1 := by
  apply Fin.ext
  have hi := i.isLt
  change i.val < 1 at hi
  change i.val = 0
  omega

theorem site_eq (q : Site fixture) : q = site := by
  rcases q with ⟨i, p, hp⟩
  have hi := index_eq i
  cases hi
  change p ∈ ({2} : Finset ℕ).filter Nat.Prime at hp
  have hp2 : p = 2 := (Finset.mem_filter.mp hp).1 |> Finset.mem_singleton.mp
  subst p
  rfl

theorem singleton_isG : IsG (setup fixture) {site} := by
  change ∀ i : Fin fixture.K,
    (({site} : Finset (Site fixture)).filter (fun q => q.1 = i)).card = 1
  intro i
  have hi := index_eq i
  have hf : (({site} : Finset (Site fixture)).filter (fun q => q.1 = i)) = {site} := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    have hqs : q = site := Finset.mem_singleton.mp hq
    subst q
    exact hi.symm
  exact (congrArg Finset.card hf).trans (Finset.card_singleton site)

def mkState {B : ℝ} (b : ℤ) (hp : (2, b) ∈ boxPts (1/8) B) : AState fixture (1/8) B :=
  ⟨(⟨(2, b), hp⟩, {site}), singleton_isG, by
    intro q hq
    have hqs : q = site := Finset.mem_singleton.mp hq
    subst q
    change (2 : ℤ) ∣ 2
    decide⟩

def s1 : AState fixture (1/8) 1 := mkState 1 (by norm_num [boxPts, Primitive])
def s3 : AState fixture (1/8) 3 := mkState 3 (by norm_num [boxPts, Primitive])
def s5 : AState fixture (1/8) 3 := mkState 5 (by norm_num [boxPts, Primitive])

theorem group_eq {A B : ℝ} (x : AState fixture A B) : grpA x = {site} := by
  have h := x.property.1 site.1
  change ((grpA x).filter (fun q => q.1 = site.1)).card = 1 at h
  have hf : (grpA x).filter (fun q => q.1 = site.1) = grpA x := by
    apply Finset.filter_eq_self.mpr
    intro q _
    exact index_eq q.1
  rw [hf] at h
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (grpA x).card by omega)
  have hs : site ∈ grpA x := (site_eq q) ▸ hq
  ext q
  rw [site_eq q]
  simp [hs]

theorem pos_injective {A B : ℝ} (x y : AState fixture A B)
    (h : posA x = posA y) : x = y := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext h
  · exact (group_eq x).trans (group_eq y).symm

theorem first_coord {B : ℝ} (x : AState fixture (1/8) B) : (posA x).1 = 2 := by
  have hp := x.val.1.property
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  have hlo := hp.1.1.1
  have hhi := hp.1.1.2
  norm_num at hlo hhi
  have hmem : site ∈ grpA x := by rw [group_eq]; simp
  have hd := x.property.2 site hmem
  change (2 : ℤ) ∣ (posA x).1 at hd
  change (1 : ℤ) ≤ (posA x).1 at hlo
  change (posA x).1 ≤ (2 : ℤ) at hhi
  omega

theorem pos_one (x : AState fixture (1/8) 1) : posA x = (2, 1) := by
  have hp := x.val.1.property
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  have hlow := hp.1.2.1
  have hhigh := hp.1.2.2
  have hprim := hp.2
  change Int.gcd (posA x).1 (posA x).2 = 1 at hprim
  rw [first_coord x] at hprim
  norm_num at hlow hhigh
  change (1 : ℤ) ≤ (posA x).2 at hlow
  change (posA x).2 ≤ (2 : ℤ) at hhigh
  have hb : (posA x).2 = 1 := by
    have hcases : (posA x).2 = 1 ∨ (posA x).2 = 2 := by omega
    rcases hcases with h | h
    · exact h
    · rw [h] at hprim; norm_num at hprim
  exact Prod.ext (first_coord x) hb

theorem pos_two (x : AState fixture (1/8) 3) : posA x = (2, 3) ∨ posA x = (2, 5) := by
  have hp := x.val.1.property
  simp only [boxPts, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  have hlow := hp.1.2.1
  have hhigh := hp.1.2.2
  have hprim := hp.2
  change Int.gcd (posA x).1 (posA x).2 = 1 at hprim
  rw [first_coord x] at hprim
  norm_num at hlow hhigh
  change (3 : ℤ) ≤ (posA x).2 at hlow
  change (posA x).2 ≤ (6 : ℤ) at hhigh
  have hc : (posA x).2 = 3 ∨ (posA x).2 = 4 ∨ (posA x).2 = 5 ∨ (posA x).2 = 6 := by omega
  rcases hc with h | h | h | h
  · exact Or.inl (Prod.ext (first_coord x) h)
  · rw [h] at hprim; norm_num at hprim
  · exact Or.inr (Prod.ext (first_coord x) h)
  · rw [h] at hprim; norm_num at hprim

open Classical in
theorem univ_one : (Finset.univ : Finset (AState fixture (1/8) 1)) = {s1} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  apply pos_injective
  exact pos_one x

theorem s3_ne_s5 : s3 ≠ s5 := by
  intro h
  have := congrArg posA h
  norm_num [s3, s5, mkState, posA] at this

open Classical in
theorem univ_two : (Finset.univ : Finset (AState fixture (1/8) 3)) = {s3, s5} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases pos_two x with h | h
  · exact Or.inl (pos_injective x s3 h)
  · exact Or.inr (pos_injective x s5 h)

theorem scale : C (setup fixture) ^ 2 = 2 := by
  have hV : ∀ i : Fin fixture.K, Vb fixture i = (1/2 : ℝ) := by
    intro i
    change (∑ p ∈ ({2} : Finset ℕ).filter Nat.Prime, (1 : ℝ) / p) = 1/2
    norm_num [Finset.filter_singleton]
  unfold Reg.C
  change (∏ i : Fin fixture.K, Real.sqrt (((Vb fixture i) ^ (fixture.J + 1))⁻¹ *
    ((fixture.J + 1).factorial : ℝ))) ^ 2 = 2
  simp_rw [hV]
  change (∏ i : Fin 1, Real.sqrt (((1/2 : ℝ) ^ (0+1 : ℕ))⁻¹ *
    ((0+1 : ℕ).factorial : ℝ))) ^ 2 = 2
  norm_num [Fin.prod_univ_succ, Real.sq_sqrt]

theorem norm_one : normStar fixture (pinOneF537 fixture) = 10 := by
  rw [normStar, scale, univ_one]
  norm_num [pinOneF537, Complex.sq_norm, Complex.normSq_apply]

theorem pair_one : pairStar fixture (pinOneM537 fixture) (pinOneF537 fixture) =
    20 - 30 * Complex.I := by
  rw [pairStar, scale, univ_one]
  norm_num [pinOneF537, pinOneM537]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem norm_two : normStar fixture (pinTwoF537 fixture) = 14 := by
  rw [normStar, scale, univ_two]
  norm_num [s3_ne_s5, pinTwoF537, s3, s5, mkState, posA, Complex.sq_norm, Complex.normSq_apply]

theorem pair_two : pairStar fixture (pinTwoM537 fixture) (pinTwoF537 fixture) =
    -20 - 18 * Complex.I := by
  rw [pairStar, scale, univ_two]
  norm_num [s3_ne_s5, pinTwoF537, pinTwoM537, s3, s5, mkState, posA]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

open Classical in
theorem identity_pin (X : Data) (A B : ℝ) (f : AState X A B → ℂ) :
    pairStar X 1 f = (normStar X f : ℂ) := by
  simp [pairStar, normStar, Matrix.one_apply, Complex.mul_conj', Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]

theorem owner_type : MomentAR = OwnerMomentType537 := rfl

theorem pins : Pins537 := by
  classical
  refine ⟨?_, identity_pin, owner_type⟩
  refine ⟨fixture, rfl, rfl, (fun _ => rfl), (fun _ => rfl), rfl, rfl,
    (fun _ => rfl), scale, ?_, ?_, ⟨s1, rfl⟩, ⟨s3, s5, rfl, rfl, s3_ne_s5⟩,
    norm_one, pair_one, norm_two, pair_two⟩
  · rw [← Finset.card_univ, univ_one]; simp
  · rw [← Finset.card_univ, univ_two]; simp [s3_ne_s5]

end
end PairPinsProof537

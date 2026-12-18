import NoShiuPins

/-! Proof of the frozen pin `NoShiuPins.WXValues` (NoShiu): `CofPlan.WX` on the two-band family
`{2, 3}`, `{5, 7}`. A `Dirty.Data` with these bands exists (position set `{e1}` at `ρ = 0`, companion `(0, 1)`).
For any such data, `piFinTwoEquiv` turns the sum over tuples into the double sum over the two bands, whose
primes are `{2, 3}` and `{5, 7}`; the values follow by evaluating the four products `10, 14, 15, 21`. -/

namespace PinWX1192

open Dirty EngineEnd

/-- The bands of the family. -/
def bands : Fin 2 → Finset ℕ := fun i => if (i : ℕ) = 0 then ({2, 3} : Finset ℕ) else {5, 7}

/-- The position set `{e1}` at `ρ = 0`. -/
def pos0 : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    simp [Count.Primitive, Count.e1]
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz
    subst hz'
    norm_num [Count.tau, Count.e1]

/-- The companion `(0, 1)` of `e1`. -/
def comp0 : Count.CompanionChoice pos0 where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = Count.e1 := Finset.mem_singleton.1 hz
    subst hz'
    simp [Count.det, Count.e1]

/-- A `Dirty.Data` with `K = 2` and the two bands. -/
def X0 : Data where
  K := 2
  J := 0
  band := bands
  w := fun _ => 0
  ρ := 0
  Zz := pos0
  W := comp0

theorem exists_data : ∃ X : Data, X.K = 2 ∧
    ∀ i : Fin X.K, X.band i = if (i : ℕ) = 0 then ({2, 3} : Finset ℕ) else {5, 7} :=
  ⟨X0, rfl, fun _ => rfl⟩

/-- The primes of the two bands. -/
theorem P0 (J : ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : Count.PositionSet ρ) (W : Count.CompanionChoice Zz) :
    P ⟨2, J, bands, w, ρ, Zz, W⟩ 0 = {2, 3} := by
  simp [P, bands, Finset.filter_insert, Finset.filter_singleton, Nat.prime_two, Nat.prime_three]

theorem P1 (J : ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : Count.PositionSet ρ) (W : Count.CompanionChoice Zz) :
    P ⟨2, J, bands, w, ρ, Zz, W⟩ 1 = {5, 7} := by
  have h7 : Nat.Prime 7 := by norm_num
  simp [P, bands, Finset.filter_insert, Finset.filter_singleton, Nat.prime_five, h7]

open Classical in
/-- `W_X(N)` for the family is the double sum over the primes of the two bands. -/
theorem wx_eq (J : ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : Count.PositionSet ρ) (W : Count.CompanionChoice Zz)
    (N : ℤ) :
    CofPlan.WX ⟨2, J, bands, w, ρ, Zz, W⟩ N =
      ∑ p ∈ P ⟨2, J, bands, w, ρ, Zz, W⟩ 0, ∑ q ∈ P ⟨2, J, bands, w, ρ, Zz, W⟩ 1,
        if ((p * q : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0 := by
  unfold CofPlan.WX
  rw [Fintype.sum_equiv (piFinTwoEquiv _) _
      (fun pq => if ((pq.1.1 * pq.2.1 : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0)
      (fun a => by simp [aval, Fin.prod_univ_two, piFinTwoEquiv_apply])]
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_coe_sort (P ⟨2, J, bands, w, ρ, Zz, W⟩ 0)]
  refine Fintype.sum_congr _ _ (fun x => ?_)
  conv_rhs => rw [← Finset.sum_coe_sort (P ⟨2, J, bands, w, ρ, Zz, W⟩ 1)]

open Classical in
/-- `W_X(N) = 1_{10 ∣ N} + 1_{14 ∣ N} + 1_{15 ∣ N} + 1_{21 ∣ N}` for the family. -/
theorem wx_eq4 (J : ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : Count.PositionSet ρ) (W : Count.CompanionChoice Zz)
    (N : ℤ) :
    CofPlan.WX ⟨2, J, bands, w, ρ, Zz, W⟩ N =
      ((if (10 : ℤ) ∣ N then (1 : ℝ) else 0) + (if (14 : ℤ) ∣ N then (1 : ℝ) else 0)) +
        ((if (15 : ℤ) ∣ N then (1 : ℝ) else 0) + (if (21 : ℤ) ∣ N then (1 : ℝ) else 0)) := by
  rw [wx_eq, P0, P1, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  norm_num

/-- The products of the tuples. -/
theorem image_eq (J : ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : Count.PositionSet ρ) (W : Count.CompanionChoice Zz) :
    Finset.univ.image (fun a : Tup ⟨2, J, bands, w, ρ, Zz, W⟩ => aval a) = {10, 14, 15, 21} := by
  have key : Finset.univ.image (fun a : Tup ⟨2, J, bands, w, ρ, Zz, W⟩ => aval a) =
      (P ⟨2, J, bands, w, ρ, Zz, W⟩ 0 ×ˢ P ⟨2, J, bands, w, ρ, Zz, W⟩ 1).image
        (fun pq : ℕ × ℕ => pq.1 * pq.2) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(a 0).1, (a 1).1, ⟨(a 0).2, (a 1).2⟩, by simp [aval, Fin.prod_univ_two]⟩
    · rintro ⟨p, q, ⟨hp, hq⟩, rfl⟩
      exact ⟨(piFinTwoEquiv _).symm (⟨p, hp⟩, ⟨q, hq⟩), by simp [aval, Fin.prod_univ_two]⟩
  rw [key, P0, P1]
  decide

/-- There are four tuples. -/
theorem card_eq (J : ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : Count.PositionSet ρ) (W : Count.CompanionChoice Zz) :
    Fintype.card (Tup ⟨2, J, bands, w, ρ, Zz, W⟩) = 4 := by
  rw [Fintype.card_pi, Fin.prod_univ_two]
  simp only [Fintype.card_coe]
  rw [P0, P1]
  rfl

/-- The primes of distinct bands are disjoint. -/
theorem disj (J : ℕ) (w : Fin 2 → ℝ) (ρ : ℝ) (Zz : Count.PositionSet ρ) (W : Count.CompanionChoice Zz) :
    ∀ i j : Fin 2, i ≠ j →
      Disjoint (P ⟨2, J, bands, w, ρ, Zz, W⟩ i) (P ⟨2, J, bands, w, ρ, Zz, W⟩ j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [P0, P1]; decide
  · simp only [Fin.zero_eta, Fin.mk_one]
    rw [P0, P1]; decide
  · exact absurd rfl hij

theorem wx_values : NoShiuPins.WXValues := by
  refine ⟨exists_data, ?_⟩
  rintro ⟨K, J, band, w, ρ, Zz, W⟩ hK hb
  dsimp only at hK
  subst hK
  have hb' : band = bands := funext hb
  subst hb'
  refine ⟨disj J w ρ Zz W, image_eq J w ρ Zz W, card_eq J w ρ Zz W, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [wx_eq4] <;> norm_num

end PinWX1192

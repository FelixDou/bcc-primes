import EndBijRemaining577

namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators

noncomputable def slices (X : Data) (G : Finset (Site X)) (i : Fin X.K) : Finset ℕ :=
  (G.filter (fun q => q.1 = i)).image val

noncomputable def liftSets (X : Data) (T : Fin X.K → Finset ℕ) : Finset (Site X) :=
  Finset.univ.filter (fun q => val q ∈ T q.1)

theorem slices_sub (X : Data) (G : Finset (Site X)) (i : Fin X.K) :
    slices X G i ⊆ P X i := by
  classical
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_, hqi⟩ := Finset.mem_filter.mp hq
  exact hqi ▸ q.2.2

theorem slices_card (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) (i : Fin X.K) :
    (slices X G i).card = (G.filter (fun q => q.1 = i)).card := by
  classical
  exact Finset.card_image_of_injective _ hv

theorem slices_mem (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) (q : Site X) : val q ∈ slices X G q.1 ↔ q ∈ G := by
  classical
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
    have : r = q := hv he
    subst r
    exact (Finset.mem_filter.mp hr).1
  · intro h
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

theorem slices_injective (X : Data) (hv : Function.Injective (val (X := X))) :
    Function.Injective (slices X) := by
  intro G H he
  ext q
  rw [← slices_mem X hv G q, ← slices_mem X hv H q, he]

theorem lift_slices (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) : liftSets X (slices X G) = G := by
  classical
  ext q
  simp [liftSets, slices_mem X hv]

theorem slices_lift (X : Data) (T : Fin X.K → Finset ℕ)
    (hT : ∀ i, T i ⊆ P X i) : slices X (liftSets X T) = T := by
  classical
  funext i
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hi⟩ := Finset.mem_filter.mp hq
    have hm : val q ∈ T q.1 := (Finset.mem_filter.mp hq).2
    exact hi ▸ hm
  · intro hp
    let q : Site X := ⟨i, ⟨p, hT i hp⟩⟩
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩

theorem slices_inter (X : Data) (hv : Function.Injective (val (X := X)))
    (G H : Finset (Site X)) (i : Fin X.K) :
    slices X (G ∩ H) i = slices X G i ∩ slices X H i := by
  classical
  ext p
  simp only [slices, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨q, ⟨⟨hG, hH⟩, hi⟩, he⟩
    exact ⟨⟨q, ⟨hG, hi⟩, he⟩, ⟨q, ⟨hH, hi⟩, he⟩⟩
  · rintro ⟨⟨q, ⟨hG, hi⟩, he⟩, ⟨r, ⟨hH, _⟩, hr⟩⟩
    have : r = q := hv (hr.trans he.symm)
    subst r
    exact ⟨q, ⟨⟨hG, hH⟩, hi⟩, he⟩

theorem slices_sdiff (X : Data) (hv : Function.Injective (val (X := X)))
    (G H : Finset (Site X)) (i : Fin X.K) :
    slices X (G \ H) i = slices X G i \ slices X H i := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hG, hH⟩ := Finset.mem_sdiff.mp hq
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hG, hi⟩, rfl⟩, ?_⟩
    intro hm
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hm
    have : r = q := hv he
    subst r
    exact hH (Finset.mem_filter.mp hr).1
  · intro hp
    obtain ⟨hG, hH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨hG, hi⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hG, ?_⟩, hi⟩, rfl⟩
    intro hm
    exact hH (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hm, hi⟩, rfl⟩)

theorem lift_inter (X : Data) (S T : Fin X.K → Finset ℕ) :
    liftSets X S ∩ liftSets X T = liftSets X (fun i => S i ∩ T i) := by
  classical
  ext q
  simp [liftSets]

theorem lift_sdiff (X : Data) (S T : Fin X.K → Finset ℕ) :
    liftSets X S \ liftSets X T = liftSets X (fun i => S i \ T i) := by
  classical
  ext q
  simp [liftSets]

theorem prod_slices (X : Data) (hv : Function.Injective (val (X := X)))
    (G : Finset (Site X)) :
    (∏ i, ∏ p ∈ slices X G i, p) = ∏ q ∈ G, val q := by
  classical
  calc
    _ = ∏ i, ∏ q ∈ G.filter (fun q => q.1 = i), val q := by
      apply Finset.prod_congr rfl
      intro i _
      exact Finset.prod_image (fun _ _ _ _ h => hv h)
    _ = _ := Finset.prod_fiberwise G (fun q => q.1) val

theorem prod_lift (X : Data) (hv : Function.Injective (val (X := X)))
    (T : Fin X.K → Finset ℕ) (hT : ∀ i, T i ⊆ P X i) :
    (∏ q ∈ liftSets X T, val q) = ∏ i, ∏ p ∈ T i, p := by
  rw [← prod_slices X hv, slices_lift X T hT]

theorem lift_card (X : Data) (hv : Function.Injective (val (X := X)))
    (T : Fin X.K → Finset ℕ) (hT : ∀ i, T i ⊆ P X i) (i : Fin X.K) :
    ((liftSets X T).filter (fun q => q.1 = i)).card = (T i).card := by
  rw [← slices_card X hv, congrFun (slices_lift X T hT) i]

theorem coprime_iff (X : Data) (hv : Function.Injective (val (X := X)))
    (a b : Tup X) :
    Nat.Coprime (aval a) (aval b) ↔ ∀ i, (a i).1 ≠ (b i).1 := by
  classical
  have hp : ∀ (c : Tup X) i, Nat.Prime (c i).1 :=
    fun c i => (Finset.mem_filter.mp (c i).2).2
  simp only [aval, Nat.coprime_prod_left_iff, Nat.coprime_prod_right_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro h i
    exact (Nat.coprime_primes (hp a i) (hp b i)).mp (h i i)
  · intro h j i
    apply (Nat.coprime_primes (hp a i) (hp b j)).mpr
    intro he
    have hq : (⟨i, a i⟩ : Site X) = ⟨j, b j⟩ := hv he
    have hij : i = j := congrArg Sigma.fst hq
    subst j
    exact h i he

end Mass593

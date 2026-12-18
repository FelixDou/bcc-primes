import MassData593

namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan

theorem diff_singleton_reconstruct {U V : Finset ℕ} {p : ℕ}
    (h : U \ V = {p}) : U = insert p (U ∩ V) := by
  classical
  ext q
  have he : q ∈ U \ V ↔ q = p := by rw [h]; simp
  simp only [Finset.mem_sdiff] at he
  simp only [Finset.mem_insert, Finset.mem_inter]
  tauto

theorem slice_diff_card {X : Data} (hv : Function.Injective (val (X := X)))
    (G H : Finset (Site X)) (hG : IsG (setup X) G)
    (hJ : JoinedG X G H) (i : Fin X.K) :
    (slices X G i \ slices X H i).card = 1 := by
  classical
  have hg : (slices X G i).card = X.J + 1 := (slices_card X hv G i).trans (hG i)
  have hj : (slices X G i ∩ slices X H i).card = X.J := by
    rw [← slices_inter X hv, slices_card X hv]
    exact hJ i
  have hc := Finset.card_sdiff_add_card_inter (slices X G i) (slices X H i)
  omega

theorem assemble_surjective {X : Data} (hv : Function.Injective (val (X := X))) :
    Function.Surjective (assemble hv) := by
  classical
  intro gh
  let G := gh.1.1
  let H := gh.1.2
  have hG : IsG (setup X) G := gh.2.1
  have hH : IsG (setup X) H := gh.2.2.1
  have hj : JoinedG X G H := gh.2.2.2
  have hj' : JoinedG X H G := by simpa only [JoinedG, Finset.inter_comm] using hj
  have ha : ∀ i : Fin X.K, ∃ p : ℕ, slices X H i \ slices X G i = {p} :=
    fun i => Finset.card_eq_one.mp (slice_diff_card hv H G hH hj' i)
  have hb : ∀ i : Fin X.K, ∃ p : ℕ, slices X G i \ slices X H i = {p} :=
    fun i => Finset.card_eq_one.mp (slice_diff_card hv G H hG hj i)
  choose ar har using ha
  choose br hbr using hb
  have ham : ∀ i, ar i ∈ slices X H i \ slices X G i := by
    intro i
    rw [har i]
    exact Finset.mem_singleton_self _
  have hbm : ∀ i, br i ∈ slices X G i \ slices X H i := by
    intro i
    rw [hbr i]
    exact Finset.mem_singleton_self _
  let a : Tup X := fun i => ⟨ar i, slices_sub X H i (Finset.mem_sdiff.mp (ham i)).1⟩
  let b : Tup X := fun i => ⟨br i, slices_sub X G i (Finset.mem_sdiff.mp (hbm i)).1⟩
  let S : Fin X.K → Finset ℕ := slices X (G ∩ H)
  have hab : ∀ i, (a i).1 ≠ (b i).1 := by
    intro i he
    change ar i = br i at he
    have hn := (Finset.mem_sdiff.mp (ham i)).2
    apply hn
    rw [he]
    exact (Finset.mem_sdiff.mp (hbm i)).1
  have hS : ∀ i, S i ∈ choices X a b i := by
    intro i
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro p hp
      have hmem : p ∈ slices X G i ∩ slices X H i := by
        simpa only [S, slices_inter X hv] using hp
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_erase.mpr ⟨?_, slices_sub X (G ∩ H) i hp⟩⟩
      · intro he
        change p = br i at he
        exact (Finset.mem_sdiff.mp (hbm i)).2 (he ▸ (Finset.mem_inter.mp hmem).2)
      · intro he
        change p = ar i at he
        exact (Finset.mem_sdiff.mp (ham i)).2 (he ▸ (Finset.mem_inter.mp hmem).1)
    · dsimp only [S]
      rw [slices_card X hv]
      exact hj i
  let z : Target X := ⟨⟨(a, b), hab⟩, fun i => ⟨S i, hS i⟩⟩
  have hzG : gset z = G := by
    apply slices_injective X hv
    rw [gset, slices_lift X _ (gsub z)]
    funext i
    change insert (br i) (slices X (G ∩ H) i) = slices X G i
    rw [slices_inter X hv]
    exact (diff_singleton_reconstruct (hbr i)).symm
  have hzH : hset z = H := by
    apply slices_injective X hv
    rw [hset, slices_lift X _ (hsub z)]
    funext i
    change insert (ar i) (slices X (G ∩ H) i) = slices X H i
    rw [slices_inter X hv, Finset.inter_comm]
    exact (diff_singleton_reconstruct (har i)).symm
  exact ⟨z, Subtype.ext (Prod.ext hzG hzH)⟩

noncomputable def dataEquiv {X : Data} (hv : Function.Injective (val (X := X))) :
    Target X ≃ Joined X := Equiv.ofBijective (assemble hv)
      ⟨assemble_injective hv, assemble_surjective hv⟩

end Mass593

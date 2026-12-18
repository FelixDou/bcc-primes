import MassSites593

namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators

open Classical in
def choices (X : Data) (a b : Tup X) (i : Fin X.K) : Finset (Finset ℕ) :=
  (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J

abbrev Joined (X : Data) := {gh : Finset (Site X) × Finset (Site X) //
  IsG (setup X) gh.1 ∧ IsG (setup X) gh.2 ∧ JoinedG X gh.1 gh.2}

abbrev Target (X : Data) := Σ ab : {ab : Tup X × Tup X //
  ∀ i, (ab.1 i).1 ≠ (ab.2 i).1}, (i : Fin X.K) → ↥(choices X ab.1.1 ab.1.2 i)

def ta {X : Data} (z : Target X) : Tup X := z.1.1.1
def tb {X : Data} (z : Target X) : Tup X := z.1.1.2
def ts {X : Data} (z : Target X) (i : Fin X.K) : Finset ℕ := (z.2 i).1

theorem target_ne {X : Data} (z : Target X) (i : Fin X.K) :
    (ta z i).1 ≠ (tb z i).1 := z.1.2 i

theorem target_s {X : Data} (z : Target X) (i : Fin X.K) :
    ts z i ⊆ P X i ∧ (ts z i).card = X.J ∧
      (ta z i).1 ∉ ts z i ∧ (tb z i).1 ∉ ts z i := by
  classical
  have h := Finset.mem_powersetCard.mp (z.2 i).2
  refine ⟨?_, h.2, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hp)).2).2
  · intro hp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hp)).2).1 rfl
  · intro hp
    exact (Finset.mem_erase.mp (h.1 hp)).1 rfl

theorem inter_inserts {a b : ℕ} {S : Finset ℕ}
    (hab : a ≠ b) (_ha : a ∉ S) (_hb : b ∉ S) :
    insert b S ∩ insert a S = S := by
  classical
  ext p
  simp only [Finset.mem_inter, Finset.mem_insert]
  grind

theorem diff_inserts {a b : ℕ} {S : Finset ℕ}
    (hab : a ≠ b) (ha : a ∉ S) (_hb : b ∉ S) :
    insert a S \ insert b S = {a} := by
  classical
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  grind

noncomputable def gset {X : Data} (z : Target X) : Finset (Site X) :=
  liftSets X (fun i => insert (tb z i).1 (ts z i))
noncomputable def hset {X : Data} (z : Target X) : Finset (Site X) :=
  liftSets X (fun i => insert (ta z i).1 (ts z i))

theorem gsub {X : Data} (z : Target X) (i : Fin X.K) :
    insert (tb z i).1 (ts z i) ⊆ P X i :=
  Finset.insert_subset (tb z i).2 (target_s z i).1
theorem hsub {X : Data} (z : Target X) (i : Fin X.K) :
    insert (ta z i).1 (ts z i) ⊆ P X i :=
  Finset.insert_subset (ta z i).2 (target_s z i).1

theorem common {X : Data} (z : Target X) :
    gset z ∩ hset z = liftSets X (ts z) := by
  rw [gset, hset, lift_inter]
  congr 1
  funext i
  exact inter_inserts (target_ne z i) (target_s z i).2.2.1 (target_s z i).2.2.2

theorem adiff {X : Data} (z : Target X) :
    hset z \ gset z = liftSets X (fun i => {(ta z i).1}) := by
  rw [gset, hset, lift_sdiff]
  congr 1
  funext i
  exact diff_inserts (target_ne z i) (target_s z i).2.2.1 (target_s z i).2.2.2

theorem bdiff {X : Data} (z : Target X) :
    gset z \ hset z = liftSets X (fun i => {(tb z i).1}) := by
  rw [gset, hset, lift_sdiff]
  congr 1
  funext i
  exact diff_inserts (target_ne z i).symm (target_s z i).2.2.2 (target_s z i).2.2.1

theorem g_admissible {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : IsG (setup X) (gset z) := by
  classical
  change ∀ i : Fin X.K, ((gset z).filter (fun q => q.1 = i)).card = X.J + 1
  intro i
  rw [gset, lift_card X hv _ (gsub z)]
  simp [(target_s z i).2.2.2, (target_s z i).2.1]

theorem h_admissible {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : IsG (setup X) (hset z) := by
  classical
  change ∀ i : Fin X.K, ((hset z).filter (fun q => q.1 = i)).card = X.J + 1
  intro i
  rw [hset, lift_card X hv _ (hsub z)]
  simp [(target_s z i).2.2.1, (target_s z i).2.1]

theorem joined_sets {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : JoinedG X (gset z) (hset z) := by
  classical
  intro i
  rw [common, lift_card X hv _ (fun i => (target_s z i).1)]
  exact (target_s z i).2.1

noncomputable def assemble {X : Data} (hv : Function.Injective (val (X := X)))
    (z : Target X) : Joined X :=
  ⟨(gset z, hset z), g_admissible hv z, h_admissible hv z, joined_sets hv z⟩

theorem slice_adiff {X : Data} (z : Target X) (i : Fin X.K) :
    slices X (hset z \ gset z) i = {(ta z i).1} := by
  rw [adiff, congrFun (slices_lift X _ (fun j => Finset.singleton_subset_iff.mpr (ta z j).2)) i]

theorem slice_bdiff {X : Data} (z : Target X) (i : Fin X.K) :
    slices X (gset z \ hset z) i = {(tb z i).1} := by
  rw [bdiff, congrFun (slices_lift X _ (fun j => Finset.singleton_subset_iff.mpr (tb z j).2)) i]

theorem slice_common {X : Data} (z : Target X) (i : Fin X.K) :
    slices X (gset z ∩ hset z) i = ts z i := by
  rw [common, congrFun (slices_lift X _ (fun j => (target_s z j).1)) i]

theorem assemble_injective {X : Data} (hv : Function.Injective (val (X := X))) :
    Function.Injective (assemble hv) := by
  intro z w he
  have hG : gset z = gset w := congrArg (fun u : Joined X => u.1.1) he
  have hH : hset z = hset w := congrArg (fun u : Joined X => u.1.2) he
  have ha : ta z = ta w := by
    funext i
    apply Subtype.ext
    have hx : slices X (hset z \ gset z) i = slices X (hset w \ gset w) i := by rw [hG, hH]
    simpa only [slice_adiff, Finset.singleton_inj] using hx
  have hb : tb z = tb w := by
    funext i
    apply Subtype.ext
    have hx : slices X (gset z \ hset z) i = slices X (gset w \ hset w) i := by rw [hG, hH]
    simpa only [slice_bdiff, Finset.singleton_inj] using hx
  have hs : ∀ i, ts z i = ts w i := by
    intro i
    have hx : slices X (gset z ∩ hset z) i = slices X (gset w ∩ hset w) i := by rw [hG, hH]
    simpa only [slice_common] using hx
  rcases z with ⟨ab, S⟩
  rcases w with ⟨ab', S'⟩
  have hab : ab = ab' := Subtype.ext (Prod.ext ha hb)
  subst ab'
  congr 1
  funext i
  exact Subtype.ext (hs i)

theorem product_common {X : Data} (hv : Function.Injective (val (X := X))) (z : Target X) :
    DprodG X (gset z) (hset z) = ∏ i, ∏ p ∈ ts z i, p := by
  rw [DprodG, common, prod_lift X hv _ (fun i => (target_s z i).1)]

theorem product_a {X : Data} (hv : Function.Injective (val (X := X))) (z : Target X) :
    aprodG X (gset z) (hset z) = aval (ta z) := by
  rw [aprodG, adiff, prod_lift X hv _ (fun i => Finset.singleton_subset_iff.mpr (ta z i).2)]
  simp [aval]

theorem product_b {X : Data} (hv : Function.Injective (val (X := X))) (z : Target X) :
    bprodG X (gset z) (hset z) = aval (tb z) := by
  rw [bprodG, bdiff, prod_lift X hv _ (fun i => Finset.singleton_subset_iff.mpr (tb z i).2)]
  simp [aval]

end Mass593

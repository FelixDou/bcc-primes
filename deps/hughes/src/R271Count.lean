import R271Summ
import R271Sep

/-! The fibre counts of lines 805-808 for a fixed column `t`:
* `fiber16`: rows with nonzero weighted entry and the same `G' \ G`, `G \ G'` have one value of
 `j = det(z', z)`, and `z` determines the row (DetS, n39), so there are at most 16 (T1, n4);
* `count_nonexc`: for a `T_f` tuple outside the exceptional set, at most `16 B` rows
 (one fibre per `p_* ∈ E'`, by `sep_rows`);
* `count_exc`: for any `T_f` tuple, at most `16 (J+1)^K B^K` rows (omissions, promoted sites). -/

namespace Dirty
namespace R271

open Reg Count

variable {X : Data} {k : Kern} {good : State (setup X) → Prop} {St I : Finset (Fin (setup X).K)}
  {B : ℕ}

theorem inter_eq_of_sdiff {s1 s2 t : State (setup X)} (h : grp t \ grp s1 = grp t \ grp s2) :
    grp s1 ∩ grp t = grp s2 ∩ grp t := by
  ext q
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hq1, hqt⟩
    refine ⟨?_, hqt⟩
    by_contra hq2
    have : q ∈ grp t \ grp s2 := Finset.mem_sdiff.2 ⟨hqt, hq2⟩
    rw [← h] at this
    exact (Finset.mem_sdiff.1 this).2 hq1
  · rintro ⟨hq2, hqt⟩
    refine ⟨?_, hqt⟩
    by_contra hq1
    have : q ∈ grp t \ grp s1 := Finset.mem_sdiff.2 ⟨hqt, hq1⟩
    rw [h] at this
    exact (Finset.mem_sdiff.1 this).2 hq2

/-- At most 16 rows share the data `G' \ G`, `G \ G'` (line 784 with (eq:count)). -/
theorem fiber16 (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) (t : QuadB (setup X) B)
    (S : Finset (QuadB (setup X) B)) (hS : ∀ s ∈ S, summ X k good St I s.1 t.1 ≠ 0)
    (hsame : ∀ s1 ∈ S, ∀ s2 ∈ S, grp t.1.1.1 \ grp s1.1.1.1 = grp t.1.1.1 \ grp s2.1.1.1 ∧
      grp s1.1.1.1 \ grp t.1.1.1 = grp s2.1.1.1 \ grp t.1.1.1) : S.card ≤ 16 := by
  rcases S.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
  · simp [hE]
  have hdet : ∀ s ∈ S, det (pos t.1.1.1).1 (pos s.1.1.1).1 =
      det (pos t.1.1.1).1 (pos s0.1.1.1).1 := by
    intro s hs
    obtain ⟨hA, hBd⟩ := hsame s hs s0 hs0
    have hk := (summ_facts h37 (hS s hs)).2.2.2.2.1
    have hk0 := (summ_facts h37 (hS s0 hs0)).2.2.2.2.1
    have e1 := det_eq k hk
    have e0 := det_eq k hk0
    have hD : Dprod X s.1.1.1 t.1.1.1 = Dprod X s0.1.1.1 t.1.1.1 := by
      rw [dprod_def, dprod_def, inter_eq_of_sdiff hA]
    have ha : aprod X s.1.1.1 t.1.1.1 = aprod X s0.1.1.1 t.1.1.1 := by
      rw [aprod_def, aprod_def, hA]
    have hb : bprod X s.1.1.1 t.1.1.1 = bprod X s0.1.1.1 t.1.1.1 := by
      rw [bprod_def, bprod_def, hBd]
    have e : ∀ z w : Vec, det z w = - det w z := by intro z w; simp only [det]; ring
    rw [e, e1, e (pos t.1.1.1).1, e0, hD, ha, hb]
  have hmaps : ∀ s ∈ S, (pos s.1.1.1).1 ∈
      detFiber X.Zz (pos t.1.1.1).1 (det (pos t.1.1.1).1 (pos s0.1.1.1).1) := by
    intro s hs
    exact Finset.mem_filter.2 ⟨(pos s.1.1.1).2, hdet s hs⟩
  have hinj : Set.InjOn (fun s : QuadB (setup X) B => (pos s.1.1.1).1) S := by
    intro s1 hs1 s2 hs2 h
    have hp : pos s1.1.1.1 = pos s2.1.1.1 := Subtype.ext h
    obtain ⟨hA, hBd⟩ := hsame s1 hs1 s2 hs2
    have hM1 := (summ_facts h37 (hS s1 hs1)).2.2.2.2.2
    have hM2 := (summ_facts h37 (hS s2 hs2)).2.2.2.2.2
    exact Subtype.ext (h39 (setup X) _ St I s1.1 s2.1 t.1 hM1 hM2 hp hA hBd)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
    (h4.2 X.ρ X.Zz (pos t.1.1.1).1 (pos t.1.1.1).2 _)

/-- The rows with nonzero weighted entry and a given `T_f` tuple. -/
noncomputable def rowsX (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin (setup X).K)) (B : ℕ) (t : QuadB (setup X) B)
    (x : Fin (setup X).K → ℕ) : Finset (QuadB (setup X) B) :=
  Finset.univ.filter (fun s : QuadB (setup X) B =>
    summ X k good St I s.1 t.1 ≠ 0 ∧ xT X I s.1.1.1 t.1.1.1 = x)

/-- The site `b_{i}` of a row is in `E'` when `i ∈ I` (lift conditions, line 724). -/
theorem mem_exc_of_lift {s t : Quad (setup X)} (hL : LiftCond (setup X) St I s t) {p : (setup X).S}
    (hp : p ∈ grp s.1.1 \ grp t.1.1) (hpI : (setup X).band p ∈ I) :
    p ∈ exc t ∧ t.1.2 p = some ((setup X).line (pos s.1.1) p) := by
  have hl := hL.2.1 p hp
  rw [if_pos hpI] at hl
  refine ⟨?_, hl⟩
  unfold exc
  rw [Finset.mem_filter, hl]
  exact ⟨Finset.mem_univ _, rfl⟩

/-- Non-exceptional `T_f` (lines 805-807): at most `16 B` rows. -/
theorem count_nonexc (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) (hB : BandHyp X)
    (hI : I.Nonempty) (t : QuadB (setup X) B) (E : Finset (Fin (setup X).K → ℕ))
    (hE : SepProp X I hI t.1.1.1 E) (x : Fin (setup X).K → ℕ) (hxE : x ∉ E) :
    (rowsX X k good St I B t x).card ≤ 16 * B := by
  classical
  have hcov : rowsX X k good St I B t x ⊆ (exc t.1).biUnion (fun p =>
      (rowsX X k good St I B t x).filter (fun s =>
        p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI)) := by
    intro s hs
    obtain ⟨hsum, _⟩ := (Finset.mem_filter.1 hs).2
    obtain ⟨hj, -, -, hL, -, -⟩ := summ_facts h37 hsum
    obtain ⟨bs, hbs, -, -⟩ := row_trans hj
    have hI0 : (setup X).band (bs (I.max' hI)) ∈ I := by
      rw [(hbs _).2]
      exact I.max'_mem hI
    rw [Finset.mem_biUnion]
    exact ⟨bs (I.max' hI), (mem_exc_of_lift hL (hbs _).1 hI0).1,
      Finset.mem_filter.2 ⟨hs, (hbs _).1, (hbs _).2⟩⟩
  have hfib : ∀ p ∈ exc t.1, ((rowsX X k good St I B t x).filter (fun s =>
      p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI)).card ≤ 16 := by
    intro p _
    apply fiber16 h4 h37 h39 t
    · intro s hs
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2.1
    · intro s1 hs1 s2 hs2
      obtain ⟨hr1, hp1, hband⟩ := Finset.mem_filter.1 hs1
      obtain ⟨hr2, hp2, -⟩ := Finset.mem_filter.1 hs2
      obtain ⟨hsum1, hx1⟩ := (Finset.mem_filter.1 hr1).2
      obtain ⟨hsum2, hx2⟩ := (Finset.mem_filter.1 hr2).2
      obtain ⟨hj1, -, -, hL1, hk1, -⟩ := summ_facts h37 hsum1
      obtain ⟨hj2, -, -, hL2, hk2, -⟩ := summ_facts h37 hsum2
      have hpI : (setup X).band p ∈ I := by rw [hband]; exact I.max'_mem hI
      have hl1 := (mem_exc_of_lift hL1 hp1 hpI).2
      have hl2 := (mem_exc_of_lift hL2 hp2 hpI).2
      have hline : (setup X).line (pos s1.1.1.1) p = (setup X).line (pos s2.1.1.1) p :=
        Option.some.inj (hl1.symm.trans hl2)
      exact sep_rows h4 hB I hI t.1.1.1 E hE hj1 hj2 (det_eq k hk1) (det_eq k hk2) hp1 hp2
        hband hline (hx1.trans hx2.symm) (by rw [hx1]; exact hxE)
  calc (rowsX X k good St I B t x).card
      ≤ ((exc t.1).biUnion (fun p => (rowsX X k good St I B t x).filter (fun s =>
          p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ exc t.1, ((rowsX X k good St I B t x).filter (fun s =>
          p ∈ grp s.1.1.1 \ grp t.1.1.1 ∧ (setup X).band p = I.max' hI)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ exc t.1, 16 := Finset.sum_le_sum hfib
    _ = 16 * (exc t.1).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 16 * B := Nat.mul_le_mul_left 16 t.2

/-- Any `T_f` (line 808): at most `16 (J+1)^K B^K` rows. -/
theorem count_exc (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) (hI : I.Nonempty)
    (t : QuadB (setup X) B) (x : Fin (setup X).K → ℕ) :
    (rowsX X k good St I B t x).card ≤ 16 * (((setup X).J + 1) ^ (setup X).K * B ^ (setup X).K) := by
  let FA : Fin (setup X).K → Finset (setup X).S := fun i =>
    (grp t.1.1.1).filter (fun p => (setup X).band p = i)
  let FB : Fin (setup X).K → Finset (setup X).S := fun i =>
    if i ∈ I then (exc t.1).filter (fun p => (setup X).band p = i)
    else Finset.univ.filter (fun p => (setup X).band p = i ∧ vS p = x i)
  let Aset : Finset (Finset (setup X).S) := (Fintype.piFinset FA).image (fun o => Finset.univ.image o)
  let Bset : Finset (Finset (setup X).S) := (Fintype.piFinset FB).image (fun o => Finset.univ.image o)
  have hmaps : ∀ s ∈ rowsX X k good St I B t x,
      (grp t.1.1.1 \ grp s.1.1.1, grp s.1.1.1 \ grp t.1.1.1) ∈ Aset ×ˢ Bset := by
    intro s hs
    obtain ⟨hsum, hxs⟩ := (Finset.mem_filter.1 hs).2
    obtain ⟨hj, -, -, hL, -, -⟩ := summ_facts h37 hsum
    obtain ⟨as, has, himgA, -⟩ := exists_transversal _ (card_band_ts hj)
    obtain ⟨bs, hbs, himgB, hfilB⟩ := row_trans hj
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · refine Finset.mem_image.2 ⟨as, Fintype.mem_piFinset.2 (fun i => ?_), himgA.symm⟩
      exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (has i).1).1, (has i).2⟩
    · refine Finset.mem_image.2 ⟨bs, Fintype.mem_piFinset.2 (fun i => ?_), himgB.symm⟩
      show bs i ∈ FB i
      by_cases hi : i ∈ I
      · simp only [FB, if_pos hi]
        have hI0 : (setup X).band (bs i) ∈ I := by rw [(hbs i).2]; exact hi
        exact Finset.mem_filter.2 ⟨(mem_exc_of_lift hL (hbs i).1 hI0).1, (hbs i).2⟩
      · simp only [FB, if_neg hi]
        have e := xT_eq (I := I) hfilB i
        rw [if_neg hi, hxs] at e
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hbs i).2, e.symm⟩
  have hA : Aset.card ≤ ((setup X).J + 1) ^ (setup X).K := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have : ∀ i, (FA i).card = (setup X).J + 1 := fun i => t.1.1.1.2 i
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_refl]
  have hBc : Bset.card ≤ B ^ (setup X).K := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin (setup X).K)),
        (FB i).card ≤ if i ∈ I then B else 1 := by
      intro i _
      by_cases hi : i ∈ I
      · simp only [FB, if_pos hi]
        exact (Finset.card_filter_le _ _).trans t.2
      · simp only [FB, if_neg hi]
        apply Finset.card_le_one.2
        intro a ha b hb
        obtain ⟨-, ha1, ha2⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        exact site_ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
    refine (Finset.prod_le_prod hle).trans ?_
    rw [Fintype.prod_ite_mem, Finset.prod_const]
    rcases Nat.eq_zero_or_pos B with h0 | hpos
    · rw [h0, zero_pow (Finset.card_ne_zero.2 hI)]
      exact Nat.zero_le _
    · exact Nat.pow_le_pow_right hpos (by simpa using Finset.card_le_univ I)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc ∑ τ ∈ Aset ×ˢ Bset, ((rowsX X k good St I B t x).filter
        (fun s => (grp t.1.1.1 \ grp s.1.1.1, grp s.1.1.1 \ grp t.1.1.1) = τ)).card
      ≤ ∑ _τ ∈ Aset ×ˢ Bset, 16 := by
        apply Finset.sum_le_sum
        intro τ _
        apply fiber16 h4 h37 h39 t
        · intro s hs
          exact (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2.1
        · intro s1 hs1 s2 hs2
          have e1 := (Finset.mem_filter.1 hs1).2
          have e2 := (Finset.mem_filter.1 hs2).2
          have e := e1.trans e2.symm
          exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    _ = 16 * (Aset.card * Bset.card) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, mul_comm]
    _ ≤ 16 * (((setup X).J + 1) ^ (setup X).K * B ^ (setup X).K) := by
        gcongr

end R271
end Dirty

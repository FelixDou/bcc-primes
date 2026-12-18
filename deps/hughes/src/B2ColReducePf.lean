import B2Pieces
import CompChoices274
import T2SumFPf
import T2DetSPf

/-!
# Proof of the frozen `B2Pieces.ColReduce` (Box node n44, piece (c) of B2Col n23)

Adapted from Dirty's `CompCol274.col_estimate` (the proof of `Dirty.CompF0`, there for `I = ∅`).
The imported `DirtyT2`, `T2LiftLem`, `T2SumFPf`, `T2DetSPf` and `CompChoices274` are Dirty's files,
byte-identical, passed as proof files of this check; from them this file uses `P263.summandsF_holds`
(the weighted entry of (eq:summands)), `P263.detS_holds` (line 784, "these data determine s"),
`P263.lift_of_ne` (a nonzero entry satisfies (eq:lift)) and the key enumeration of `CompChoices274`.

Fix the column `t = (z', G', E', λ')`. A row with a nonzero entry is joined to `t`; its key is the omission
tuple `a` (sites of `G' \ G`) and the arrival tuple `b` (sites of `G \ G'`). For an active row:
* its weighted entry is `‖Ψ^comp‖ (J+1)^{-K} ∏_{i∈I} V_i⁻¹ ∏_{i∉I} ν(b_i) ≤ H · w(key)`, and `b_i ∈ E'` for
 `i ∈ I` (lift condition), so the indicator of the key weight is `1`;
* the rows with one key `c` map injectively (DetS) to positions `z` counted by the hypothesis at `z_* = z'`,
 `D = Dprod` (fixed by the key, an omission product of `G'` with `d0 ≤ D < 2 d0` from `env ≠ 0`, so the
 column's Test1 gives the fixed-`D` clause), `p = b_{i*}` for some `i* ∈ I` (prime, `p ∤ D` by disjointness
 of the bands, `f ≤ p` from `e^{w_i} < p`), and `λ = [z]_p` read off `λ'_{b_{i*}}`;
* hence each key contributes at most `N0 · H · w(key)`, and `0 ≤ N0` covers the keys with no active row.
-/

set_option maxHeartbeats 1000000

namespace B2Pieces.ColReducePf

open Reg Count Dirty Dirty.CompChoices274
noncomputable section
open Classical

abbrev state {D : Setup} {B : ℕ} (q : QuadB D B) : State D := q.1.1.1

/-- Two sites with the same prime are equal: the bands are disjoint (`BandHyp`). -/
theorem site_eq {X : Data} (hB : BandHyp X) {a b : Site X} (h : val a = val b) : a = b := by
  obtain ⟨i, pa, ha⟩ := a
  obtain ⟨j, pb, hb⟩ := b
  change pa = pb at h
  subst h
  by_cases hij : i = j
  · subst hij
    rfl
  · exact absurd (hB.2 i j hij) (fun hd => Finset.disjoint_left.mp hd
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1)

theorem site_prime {X : Data} (a : Site X) : (val a).Prime := (Finset.mem_filter.mp a.2.2).2

theorem site_band {X : Data} (a : Site X) : val a ∈ X.band a.1 := (Finset.mem_filter.mp a.2.2).1

/-- A nonzero `Ψ^comp` forces `D ∣ det(z,z')` and `d0 ≤ D < 2 d0`. -/
theorem psiComp_facts {k : Kern} {z z' : Vec} {Dd a b : ℕ} (h : PsiComp k z z' Dd a b ≠ 0) :
    (Dd : ℤ) ∣ det z z' ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0 := by
  have he : env k z z' Dd a b ≠ 0 := by
    intro h0
    apply h
    simp only [PsiComp, h0, Complex.ofReal_zero, zero_mul]
  unfold env at he
  split_ifs at he with hd hc
  · exact ⟨hd, hc.1, hc.2⟩
  · simp at he
  · exact absurd rfl he

/-- Products over the sites of a transversal with band outside `I`, re-indexed by the bands. -/
theorem prod_filter_enum {D : Setup} (I : Finset (Fin D.K)) (U : Finset D.S) (h : transversal D U)
    (w : D.S → ℝ) :
    ∏ p ∈ U.filter (fun p => D.band p ∉ I), w p =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), w (enumerate D U h i).1 := by
  rw [Finset.prod_filter, Finset.prod_filter, enumeration_product D U h]
  apply Finset.prod_congr rfl
  intro i _
  simp only [(enumerate D U h i).property]

/-- `G \ image o = H ∩ G` when `image o = G \ H` (the omitted sites are `G \ H`). -/
theorem omission_prod {X : Data} (G H : Finset (Site X)) (o : Fin X.K → Site X)
    (himg : Finset.univ.image o = G \ H) :
    G \ Finset.univ.image o = H ∩ G := by
  rw [himg]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

variable (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St I : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B)

abbrev Active := {q : QuadB (setup X) B //
  MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1 ≠ 0}

theorem support (q : Active X k good St I B t) :
    Joined (setup X) (state q.1) (state t) ∧ good (state q.1) ∧ good (state t) ∧
      kComp X k (state q.1) (state t) ≠ 0 := by
  have hh : AAAof (setup X) good (kComp X k) (state q.1) (state t) ≠ 0 := by
    intro hz
    exact q.property (by simp only [MSI, hz, zero_mul])
  unfold AAAof at hh
  split_ifs at hh with hc
  · exact ⟨hc.1, hc.2.1, hc.2.2, fun hz => hh (by rw [hz, mul_zero])⟩
  · exact (hh rfl).elim

def key (q : Active X k good St I B t) :
    Omissions (setup X) (state t) × Arrivals (setup X) :=
  ⟨omission (setup X) (state q.1) (state t) (support X k good St I B t q).1,
   enumerate (setup X) (grp (state q.1) \ grp (state t))
     (joined_difference (setup X) _ _ (support X k good St I B t q).1)⟩

theorem differences (q r : Active X k good St I B t)
    (h : key X k good St I B t q = key X k good St I B t r) :
    grp (state t) \ grp (state q.1) = grp (state t) \ grp (state r.1) ∧
    grp (state q.1) \ grp (state t) = grp (state r.1) \ grp (state t) := by
  constructor
  · rw [← omission_range (setup X) (state q.1) (state t) (support X k good St I B t q).1,
      ← omission_range (setup X) (state r.1) (state t) (support X k good St I B t r).1]
    exact congrArg (fun a : Omissions (setup X) (state t) => Finset.univ.image (fun i => (a i).1))
      (congrArg Prod.fst h)
  · rw [← enumeration_range (setup X) _
        (joined_difference (setup X) _ _ (support X k good St I B t q).1),
      ← enumeration_range (setup X) _
        (joined_difference (setup X) _ _ (support X k good St I B t r).1)]
    exact congrArg (fun b : Arrivals (setup X) => Finset.univ.image (fun i => (b i).1))
      (congrArg Prod.snd h)

theorem fixed_D (q r : Active X k good St I B t)
    (h : key X k good St I B t q = key X k good St I B t r) :
    Dprod X (state q.1) (state t) = Dprod X (state r.1) (state t) := by
  have hd := (differences X k good St I B t q r h).1
  have hi : grp (state q.1) ∩ grp (state t) = grp (state r.1) ∩ grp (state t) := by
    ext p
    have hh := Finset.ext_iff.mp hd p
    simp only [Finset.mem_sdiff, Finset.mem_inter] at *
    tauto
  unfold Dprod
  rw [hi]

/-- The arriving site `b_i` of an active row lies in `G \ G'`. -/
theorem arrival_mem (q : Active X k good St I B t) (i : Fin X.K) :
    ((key X k good St I B t q).2 i).1 ∈ grp (state q.1) \ grp (state t) :=
  ((bandEquiv (setup X) _ (joined_difference (setup X) _ _ (support X k good St I B t q).1)).symm
    i).property

/-- For `i ∈ I` the arriving site `b_i` is excited in the column, with label `[z]_{b_i}` (eq:lift). -/
theorem arrival_label (q : Active X k good St I B t) (i : Fin X.K) (hi : i ∈ I) :
    t.1.1.2 ((key X k good St I B t q).2 i).1 =
      some ((setup X).line (pos (state q.1)) ((key X k good St I B t q).2 i).1) := by
  have hl := (P263.lift_of_ne q.2).2.1 _ (arrival_mem X k good St I B t q i)
  have hb : (setup X).band ((key X k good St I B t q).2 i).1 ∈ I := by
    rw [((key X k good St I B t q).2 i).2]
    exact hi
  split_ifs at hl with hb'
  · exact hl
  · exact absurd hb hb'

theorem key_exc (q : Active X k good St I B t) :
    ∀ i ∈ I, ((key X k good St I B t q).2 i).1 ∈ exc t.1 := by
  intro i hi
  simp only [exc, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [arrival_label X k good St I B t q i hi]
  rfl

/-- The rows with one key number at most `N0`. -/
theorem active_count (f T N0 : ℝ) (hB : BandHyp X) (hf : ∀ i, Real.log f ≤ X.w i)
    (hgood : ∀ s, good s → Test1 X k s) (hN0 : 0 ≤ N0)
    (hs : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ T)
    (hcount : ∀ (zs : X.Zz.Pos) (Dd p : ℕ) (lam : Option (ZMod p)),
      1 ≤ Dd → p.Prime → ¬ p ∣ Dd → f ≤ p →
      (∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ k.Y ^ (0.2 : ℝ) →
        k.Y ^ (-0.7 : ℝ) < dZ ((ℓ : ℝ) * Dd * r_z X.W zs)) →
      (((X.Zz.points.filter (fun z => (Dd : ℤ) ∣ det zs.1 z ∧
          |((det zs.1 z / Dd : ℤ) : ℝ)| ≤ T ∧ lineP p z = lam)).card : ℕ) : ℝ) ≤ N0)
    (hI : I.Nonempty)
    (c : Omissions (setup X) (state t) × Arrivals (setup X)) :
    (Fintype.card {q : Active X k good St I B t // key X k good St I B t q = c} : ℝ) ≤ N0 := by
  let F := {q : Active X k good St I B t // key X k good St I B t q = c}
  by_cases hne : Nonempty F
  · obtain ⟨r⟩ := hne
    obtain ⟨istar, hist⟩ := hI
    let ps : Site X := (c.2 istar).1
    let p : ℕ := val ps
    let d : ℕ := Dprod X (state r.1.1) (state t)
    let lam : Option (ZMod p) := lineP p (pos (state r.1.1)).1
    let S := X.Zz.points.filter (fun z => (d : ℤ) ∣ det (pos (state t)).1 z ∧
      |((det (pos (state t)).1 z / d : ℤ) : ℝ)| ≤ T ∧ lineP p z = lam)
    have hps (q : F) : ((key X k good St I B t q.1).2 istar).1 = ps := by
      rw [q.2]
    have hpsmem (q : F) : ps ∈ grp (state q.1.1) \ grp (state t) := by
      rw [← hps q]
      exact arrival_mem X k good St I B t q.1 istar
    have hline (q : F) : lineP p (pos (state q.1.1)).1 = lam := by
      have h1 := arrival_label X k good St I B t q.1 istar hist
      have h2 := arrival_label X k good St I B t r.1 istar hist
      rw [hps q] at h1
      rw [hps r] at h2
      exact Option.some.inj (h1.symm.trans h2)
    have hD (q : F) : Dprod X (state q.1.1) (state t) = d :=
      fixed_D X k good St I B t q.1 r.1 (q.2.trans r.2.symm)
    have hpsi (q : F) : PsiComp k (pos (state q.1.1)).1 (pos (state t)).1 d
        (aprod X (state q.1.1) (state t)) (bprod X (state q.1.1) (state t)) ≠ 0 := by
      have hn : PsiComp k (pos (state q.1.1)).1 (pos (state t)).1 (Dprod X (state q.1.1) (state t))
          (aprod X (state q.1.1) (state t)) (bprod X (state q.1.1) (state t)) ≠ 0 :=
        (support X k good St I B t q.1).2.2.2
      rwa [hD q] at hn
    have hm (q : F) : (pos (state q.1.1)).1 ∈ S := by
      obtain ⟨hd, -, -⟩ := psiComp_facts (hpsi q)
      have hb := hs _ _ _ _ _ (hpsi q)
      have hrev : det (pos (state t)).1 (pos (state q.1.1)).1 =
          -det (pos (state q.1.1)).1 (pos (state t)).1 := by unfold det; ring
      refine Finset.mem_filter.mpr ⟨(pos (state q.1.1)).2, ?_, ?_, hline q⟩
      · rw [hrev]
        exact dvd_neg.mpr hd
      · rw [hrev, Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg]
        exact hb
    let g : F → S := fun q => ⟨(pos (state q.1.1)).1, hm q⟩
    have hg : Function.Injective g := by
      intro q q' hqq
      have hvv : (pos (state q.1.1)).1 = (pos (state q'.1.1)).1 :=
        congrArg (fun x : S => x.1) hqq
      have hv : pos (state q.1.1) = pos (state q'.1.1) := Subtype.ext hvv
      have hd := differences X k good St I B t q.1 q'.1 (q.2.trans q'.2.symm)
      have he := P263.detS_holds (setup X) (AAAof (setup X) good (kComp X k)) St I
        q.1.1.1 q'.1.1.1 t.1 q.1.2 q'.1.2 hv hd.1 hd.2
      exact Subtype.ext (Subtype.ext (Subtype.ext he))
    have hc := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe] at hc
    have hcR : (Fintype.card F : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hc
    refine hcR.trans (hcount (pos (state t)) d p lam ?_ ?_ ?_ ?_ ?_)
    · -- `1 ≤ D`: a product of primes
      have h0 : 0 < ∏ q ∈ grp (state r.1.1) ∩ grp (state t), val q :=
        Finset.prod_pos (fun q _ => (site_prime (X := X) q).pos)
      change 1 ≤ ∏ q ∈ grp (state r.1.1) ∩ grp (state t), val q
      omega
    · exact site_prime ps
    · -- `p ∤ D`: `p = b_{i*}` is a site outside `G'`, and sites are determined by their primes
      intro hdvd
      have hdvd' : p ∣ ∏ q ∈ grp (state r.1.1) ∩ grp (state t), val q := hdvd
      obtain ⟨a, ha, hpa⟩ := ((site_prime ps).prime.dvd_finsetProd_iff _).mp hdvd'
      have hpa' : val ps = val (X := X) a :=
        (Nat.prime_dvd_prime_iff_eq (site_prime ps) (site_prime (X := X) a)).mp hpa
      have hsa : ps = a := site_eq hB hpa'
      have hat : a ∈ grp (state t) := (Finset.mem_inter.mp ha).2
      apply (Finset.mem_sdiff.mp (hpsmem r)).2
      rw [hsa]
      exact hat
    · -- `f ≤ p`: `e^{w_i} < p` and `log f ≤ w_i`
      have h1 := (hB.1 ps.1 p (site_band ps)).2
      by_cases hf0 : f ≤ 0
      · exact hf0.trans (Nat.cast_nonneg _)
      · have hf0' : 0 < f := not_le.mp hf0
        have h2 : f ≤ Real.exp (X.w ps.1) := by
          calc f = Real.exp (Real.log f) := (Real.exp_log hf0').symm
            _ ≤ Real.exp (X.w ps.1) := Real.exp_le_exp.mpr (hf ps.1)
        linarith
    · -- the fixed-`D` clause: Test1 of the column at the omission product `D`
      have ht1 : Test1 X k (state t) := hgood (state t) (support X k good St I B t r.1).2.2.1
      obtain ⟨-, hd0, hd1⟩ := psiComp_facts (hpsi r)
      have hom : IsOmission X (grp (state t)) d := by
        have hc1 : (key X k good St I B t r.1).1 = c.1 := congrArg Prod.fst r.2
        have himg : Finset.univ.image (fun i => ((c.1 i).1 : Site X)) =
            grp (state t) \ grp (state r.1.1) := by
          rw [← hc1]
          exact omission_range (setup X) (state r.1.1) (state t) (support X k good St I B t r.1).1
        refine ⟨fun i => (c.1 i).1, fun i => (c.1 i).2, ?_⟩
        rw [omission_prod (grp (state t)) (grp (state r.1.1)) (fun i => (c.1 i).1) himg]
        rfl
      exact ht1 d hom hd0 hd1
  · have : IsEmpty F := not_nonempty_iff.mp hne
    change (Fintype.card F : ℝ) ≤ _
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero]
    exact hN0

/-- The key weight of `WeightBound` at the column, with `E = exc t`. -/
def wt (c : Omissions (setup X) (state t) × Arrivals (setup X)) : ℝ :=
  if ∀ i ∈ I, (c.2 i).1 ∈ exc t.1 then
    (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
  else 0

/-- The weighted entry `|M(s,t)| g(s)/g(t)` of the comparison matrix. -/
def term (q : QuadB (setup X) B) : ℝ :=
  ‖MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1‖ *
    (gw (setup X) q.1 / gw (setup X) t.1)

theorem wt_nonneg (c : Omissions (setup X) (state t) × Arrivals (setup X)) : 0 ≤ wt X I B t c := by
  unfold wt
  split_ifs
  · apply mul_nonneg (mul_nonneg (by positivity) _)
    · exact Finset.prod_nonneg (fun i _ => nu_ge_zero X _)
    · exact Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (V_positive_or_zero X i))
  · exact le_refl 0

/-- An active weighted entry is at most `H` times the weight of its key. -/
theorem term_le (H : ℝ) (hn : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ H)
    (q : Active X k good St I B t) :
    term X k good St I B t q.1 ≤ H * wt X I B t (key X k good St I B t q) := by
  have hsupp := support X k good St I B t q
  have hcond : Joined (setup X) q.1.1.1.1 t.1.1.1 ∧ good q.1.1.1.1 ∧ good t.1.1.1 ∧
      LiftCond (setup X) St I q.1.1 t.1 :=
    ⟨hsupp.1, hsupp.2.1, hsupp.2.2.1, P263.lift_of_ne q.2⟩
  have he := P263.summandsF_holds (setup X) good (kComp X k) (V_positive_or_zero X) St I
    q.1.1 t.1
  rw [ite_eq_left hcond] at he
  have hP := prod_filter_enum I (grp (state q.1) \ grp (state t))
    (joined_difference (setup X) _ _ hsupp.1) (nu (setup X))
  have h1 : term X k good St I B t q.1 =
      ‖kComp X k (state q.1) (state t)‖ * (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
          nu (setup X) ((key X k good St I B t q).2 i).1 := by
    unfold term
    rw [he, hP]
    rfl
  have hw : wt X I B t (key X k good St I B t q) =
      (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) ((key X k good St I B t q).2 i).1 :=
    ite_eq_left (key_exc X k good St I B t q)
  have hk : ‖kComp X k (state q.1) (state t)‖ ≤ H := hn _ _ _ _ _
  have hN : (0 : ℝ) ≤ (((X.J : ℝ) + 1) ^ X.K)⁻¹ := by positivity
  have hP1 : 0 ≤ ∏ i ∈ I, (Vb X i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (V_positive_or_zero X i))
  have hP2 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => i ∉ I),
      nu (setup X) ((key X k good St I B t q).2 i).1 :=
    Finset.prod_nonneg (fun i _ => nu_ge_zero X _)
  rw [h1, hw, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk hN) hP1) hP2

/-- Only the active rows contribute to the column sum. -/
theorem restrict :
    (∑ q : QuadB (setup X) B, term X k good St I B t q) =
      ∑ q : Active X k good St I B t, term X k good St I B t q.1 := by
  let fs := Finset.univ.filter (fun q : QuadB (setup X) B =>
    MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1 ≠ 0)
  have hsub : (∑ q ∈ fs, term X k good St I B t q) =
      ∑ q : Active X k good St I B t, term X k good St I B t q.1 :=
    Finset.sum_subtype fs (by intro q; simp [fs]) (term X k good St I B t)
  rw [← hsub]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q _ hq
  have hz : MSI (setup X) (AAAof (setup X) good (kComp X k)) St I q.1 t.1 = 0 :=
    by simpa [fs] using hq
  simp [term, hz]

/-- Summing over keys: each key carries at most `N0` active rows. -/
theorem fiber_sum (H N0 : ℝ) (hH : 0 ≤ H)
    (hn : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ H)
    (hcard : ∀ c : Omissions (setup X) (state t) × Arrivals (setup X),
      (Fintype.card {q : Active X k good St I B t // key X k good St I B t q = c} : ℝ) ≤ N0) :
    ∑ q : Active X k good St I B t, term X k good St I B t q.1 ≤
      H * N0 * ∑ c : Omissions (setup X) (state t) × Arrivals (setup X), wt X I B t c := by
  calc
    ∑ q : Active X k good St I B t, term X k good St I B t q.1
        ≤ ∑ q : Active X k good St I B t, H * wt X I B t (key X k good St I B t q) :=
      Finset.sum_le_sum (fun q _ => term_le X k good St I B t H hn q)
    _ = ∑ c : Omissions (setup X) (state t) × Arrivals (setup X),
          (Fintype.card {q : Active X k good St I B t // key X k good St I B t q = c} : ℝ) *
            (H * wt X I B t c) := by
      rw [← Fintype.sum_fiberwise (key X k good St I B t)]
      apply Finset.sum_congr rfl
      intro c _
      calc
        (∑ q : {q : Active X k good St I B t // key X k good St I B t q = c},
            H * wt X I B t (key X k good St I B t q.1))
          = ∑ _q : {q : Active X k good St I B t // key X k good St I B t q = c},
              H * wt X I B t c :=
            Finset.sum_congr rfl (fun q _ => congrArg (fun x => H * wt X I B t x) q.property)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ c : Omissions (setup X) (state t) × Arrivals (setup X), N0 * (H * wt X I B t c) := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_right (hcard c) (mul_nonneg hH (wt_nonneg X I B t c))
    _ = H * N0 * ∑ c : Omissions (setup X) (state t) × Arrivals (setup X), wt X I B t c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring

/-- The sum over keys written with the key type of the frozen statement. Its `Fintype` instance is left
arbitrary (the frozen statement's instance decides `band p = i` classically), and all instances agree. -/
theorem sum_conv
    (inst : Fintype (((i : Fin X.K) → {p : (setup X).S // p ∈ grp t.1.1.1 ∧ (setup X).band p = i}) ×
      ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i}))) :
    (∑ c : Omissions (setup X) (state t) × Arrivals (setup X), wt X I B t c) =
      @Finset.sum (((i : Fin X.K) → {p : (setup X).S // p ∈ grp t.1.1.1 ∧ (setup X).band p = i}) ×
          ((i : Fin X.K) → {p : (setup X).S // (setup X).band p = i})) ℝ _ (@Finset.univ _ inst)
        (fun c => if ∀ i ∈ I, (c.2 i).1 ∈ exc t.1 then
            (((X.J : ℝ) + 1) ^ X.K)⁻¹ * (∏ i ∈ I, (Vb X i)⁻¹) *
              ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), nu (setup X) (c.2 i).1
          else 0) := by
  obtain rfl : inst = (inferInstance : Fintype (Omissions (setup X) (state t) × Arrivals (setup X))) :=
    Subsingleton.elim _ _
  rfl

end

/-- `B2Pieces.ColReduce` (n44). -/
theorem colReduce : B2Pieces.ColReduce := by
  intro X k good f H T N0 hB hf hgood hN0 hn hs hcount B St I hI t
  have hH : 0 ≤ H := (norm_nonneg _).trans (hn e1 e1 1 1 1)
  have hac := active_count X k good St I B t f T N0 hB hf hgood hN0 hs hcount hI
  have hfs := fiber_sum X k good St I B t H N0 hH hn hac
  rw [show colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St I B) t =
      ∑ q : Active X k good St I B t, term X k good St I B t q.1 from restrict X k good St I B t]
  refine hfs.trans (le_of_eq ?_)
  refine congrArg (fun x => H * N0 * x) ?_
  exact sum_conv X I B t _

end B2Pieces.ColReducePf

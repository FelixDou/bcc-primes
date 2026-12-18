import RootModelPath479
import RootVMeas479
import RootModelIntegral479

/-! Reviewer's independent Lean check of the written argument in n125:
`ModelPath → VMeas → ModelIntegral`. Auxiliary definitions only; the frozen files are imported. -/

namespace RV498

open Reg Count Dirty Engine EngineRoot Matrix RootDecomp479 MeasureTheory

/-- The real site density `∏_{q ∈ S(p)} (q+1)^{-1}`. -/
noncomputable def dd (X : Data) (R : ℕ) (p : PathV X R) : ℝ :=
  ∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹

/-- The real coefficient `a_p = C^2 Re w(p) d_p`. -/
noncomputable def aa (X : Data) (k : Kern) (R : ℕ) (p : PathV X R) : ℝ :=
  C (setup X) ^ 2 * ((pathW X k R p).re * dd X R p)

open Classical in
/-- The finite indicator sum `F = ∑_{p coherent} a_p 1_{V(p)}`. -/
noncomputable def FF (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (q : ℝ × ℝ × ℝ) : ℝ :=
  ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R), (Vset X k ν A B R p).indicator (fun _ => aa X k R p) q

lemma prod_cast (X : Data) (R : ℕ) (p : PathV X R) :
    (∏ q ∈ sitesOf X R p, (((val q : ℕ) : ℂ) + 1)⁻¹) = ((dd X R p : ℝ) : ℂ) := by
  unfold dd
  push_cast
  rfl

/-- Every closed path has an admissible initial list. -/
lemma init_isG (X : Data) (ν : ℤ) (T : ℝ) (R : ℕ) (p : PathV X R) (hp : p ∈ closedPaths X ν T R) :
    IsG (setup X) (p 0).2 := by
  classical
  unfold closedPaths at hp
  have h1 := (Finset.mem_filter.1 hp).1
  have h2 := Fintype.mem_piFinset.1 h1 0
  unfold nodeSet at h2
  exact (Finset.mem_filter.1 (Finset.mem_product.1 h2).2).2

open Classical in
/-- Step 4-5 of n125 for one list `G`: the real part of n59's right side. -/
lemma re_listG (hMP : ModelPath) (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s t0 r : ℝ) (Z : PositionSet ((ν : ℝ) * r)) (W : CompanionChoice Z)
    (hZ : Z.points = Zset ν A B T s t0 r) (G : Finset (Site X)) :
    (momentG (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
        (AAAof (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
          (Good ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)
          (kPsi ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)) R G).re =
      ∑ p ∈ closedPaths X ν T R,
        if (p 0).2 = G then
          (if Coherent X R p then (if Vcond X k ν A B R p (s, t0, r) then aa X k R p else 0) else 0)
        else 0 := by
  rw [hMP X k ν A B T s t0 r Z W R G hR hZ]
  rw [Complex.re_ofReal_mul, Complex.re_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [prod_cast X R p]
  by_cases hg : (p 0).2 = G <;> by_cases hc : Coherent X R p <;>
    by_cases hv : Vcond X k ν A B R p (s, t0, r) <;> simp [hg, hc, hv, aa, Complex.mul_re]

/-- Finite reindexing (step 6 of n125): each path lies in exactly one fibre of its initial list. -/
lemma fiber_sum {α β : Type*} [DecidableEq β] (L : Finset β) (P0 : Finset α) (g : α → β) (v : α → ℝ)
    (hg : ∀ p ∈ P0, g p ∈ L) :
    ∑ G ∈ L, ∑ p ∈ P0, (if g p = G then v p else 0) = ∑ p ∈ P0, v p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.sum_ite_eq]; exact if_pos (hg p hp)

/-- Steps 4-7 of n125: on `rootBox`, `sumG` of any root data equals the indicator sum. -/
lemma pointwise (hMP : ModelPath) (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s t0 r : ℝ) (Z : PositionSet ((ν : ℝ) * r)) (W : CompanionChoice Z)
    (hZ : Z.points = Zset ν A B T s t0 r) (hq : (s, t0, r) ∈ rootBox) :
    sumG ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k R = FF X k ν A B T R (s, t0, r) := by
  classical
  unfold sumG FF
  refine (Finset.sum_congr rfl (fun G _ => re_listG hMP X k ν A B T R hR s t0 r Z W hZ G)).trans ?_
  refine (fiber_sum _ (closedPaths X ν T R) (fun p : PathV X R => (p 0).2) _ ?_).trans ?_
  · intro p hp
    have h := init_isG X ν T R p hp
    exact (Finset.mem_filter
      (s := (Finset.univ : Finset (Finset (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩).S)))
      (p := IsG (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩))
      (a := ((p 0).2 : Finset (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩).S))).2
      ⟨Finset.mem_univ _, h⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases hc : Coherent X R p
  · by_cases hv : Vcond X k ν A B R p (s, t0, r)
    · have hV : (s, t0, r) ∈ Vset X k ν A B R p := ⟨hq, hv⟩
      simp [hc, hv, hV]
    · have hV : (s, t0, r) ∉ Vset X k ν A B R p := fun h => hv h.2
      simp [hc, hv, hV]
  · simp [hc]

lemma rootBox_meas : MeasurableSet rootBox := by
  unfold rootBox
  exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)

lemma rootBox_vol : volume rootBox = 15 := by
  unfold rootBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  norm_num [Real.volume_Icc, Real.volume_Ico]

open Classical in
theorem main (hMP : ModelPath) (hVM : VMeas) : ModelIntegral := by
  intro X k ν A B T R Xf hR hroot
  have hpt : ∀ q ∈ rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R = FF X k ν A B T R q := by
    rintro ⟨s, t0, r⟩ hq
    have hq' := hq
    simp only [rootBox, Set.mem_prod, Set.mem_Icc, Set.mem_Ico] at hq'
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := hq'
    obtain ⟨Z, W, hZ, hXf⟩ := hroot s t0 r h1 h2 h3 h4 h5 h6
    simp only
    rw [hXf]
    exact pointwise hMP X k ν A B T R hR s t0 r Z W hZ hq
  have hfin : volume rootBox ≠ ⊤ := by rw [rootBox_vol]; exact ENNReal.ofNat_ne_top
  have : IsFiniteMeasure (volume.restrict rootBox) := isFiniteMeasure_restrict.2 hfin
  have hVm : ∀ p, MeasurableSet (Vset X k ν A B R p) := fun p => hVM X k ν A B R p
  have hint : ∀ p ∈ (closedPaths X ν T R).filter (Coherent X R),
      Integrable (fun q => (Vset X k ν A B R p).indicator (fun _ => aa X k R p) q)
        (volume.restrict rootBox) :=
    fun p _ => (integrable_const (aa X k R p)).indicator (hVm p)
  have hFint : Integrable (FF X k ν A B T R) (volume.restrict rootBox) := by
    unfold FF
    exact integrable_finsetSum _ hint
  have hae : (fun q : ℝ × ℝ × ℝ => sumG (Xf q.1 q.2.1 q.2.2) k R)
      =ᵐ[volume.restrict rootBox] FF X k ν A B T R := by
    filter_upwards [ae_restrict_mem rootBox_meas] with q hq using hpt q hq
  refine ⟨hFint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  unfold FF
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_indicator (hVm p), setIntegral_const]
  have hsub : Vset X k ν A B R p ⊆ rootBox := fun q hq => hq.1
  rw [Measure.real, Measure.restrict_apply (hVm p), Set.inter_eq_left.2 hsub]
  unfold aa dd
  rw [smul_eq_mul]
  ring

end RV498

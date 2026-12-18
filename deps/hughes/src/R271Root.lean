import R271Count
import RawMass
import DirtyT3

/-! Root: `Dirty.RawF1` (n20, frozen in DirtyT3.lean e5141c93) from
`Count.T1` (n4), `Dirty.SummandsF` (n37) and `Dirty.DetS` (n39). Lines 800-808:
`colW t = ∑_s |M(s,t)| g(s)/g(t) ≤ C ∑_{x ∈ T_f tuples} m(x) #rows(x)`, with
`C = ηm² ψm (J+1)^{-K} ∏_{i∈I} V_i⁻¹`, `#rows(x) ≤ 16 B` off the exceptional set (mass `≤ 1`) and
`#rows(x) ≤ 16 (J+1)^K B^K` on it (mass `≤ e^{-w_{i*}/4} ≤ f^{-1/4}`). -/

namespace Dirty
namespace R271

open Reg Count

/-- RawF1 over `setup X` (indices `Fin (setup X).K`). -/
theorem main (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS)
    (X : Data) (k : Kern) (f v0 ηm ψm : ℝ) (good : State (setup X) → Prop)
    (hB : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ (setup X).V i) (hf : 1 ≤ f)
    (hw : ∀ i : Fin (setup X).K, Real.log f ≤ X.w i)
    (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hgood : ∀ s, good s → Test2 X s)
    (St I : Finset (Fin (setup X).K)) (hI : I.Nonempty) (B : ℕ) (t : QuadB (setup X) B) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good (kRaw X k)) St I B) t ≤
      16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ (setup X).K *
        ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
          (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
  rw [colW_eq]
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hψm : 0 ≤ ψm := (abs_nonneg _).trans (hψ 0)
  have hVpos : ∀ i, 0 < (setup X).V i := fun i => hv0.trans_le (hV i)
  have hJpos : (0 : ℝ) < (((setup X).J : ℝ) + 1) ^ (setup X).K := by positivity
  have hfpos : 0 ≤ f ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hcI : 0 ≤ ∏ i ∈ I, ((setup X).V i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.2 (hVpos i).le)
  have hcIle : ∏ i ∈ I, ((setup X).V i)⁻¹ ≤ (max 1 v0⁻¹) ^ (setup X).K :=
    RawProto.vprod_le X v0 hv0 hV I
  have hQ : 0 ≤ (B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
      (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ)) := by positivity
  have hRHS : 0 ≤ 16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ (setup X).K *
      ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
        (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
    have : 0 ≤ (max 1 v0⁻¹) ^ (setup X).K := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    positivity
  by_cases hgt : good t.1.1.1
  swap
  · have h0 : ∀ s : QuadB (setup X) B, summ X k good St I s.1 t.1 = 0 := by
      intro s
      by_contra h
      exact hgt (summ_facts h37 h).2.2.1
    rw [Finset.sum_eq_zero (fun s _ => h0 s)]
    exact hRHS
  obtain ⟨E, hEsub, hEw, hE⟩ := sepS t.1.1.1 (hgood _ hgt) I hI
  -- the constant `C = ηm² ψm (J+1)^{-K} ∏_{i∈I} V_i⁻¹`
  have hC : 0 ≤ ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
      ∏ i ∈ I, ((setup X).V i)⁻¹ := by positivity
  have hwS : ∀ x, 0 ≤ wS X I x := by
    intro x
    unfold wS
    exact Finset.prod_nonneg (fun i _ => inv_nonneg.2 (mul_nonneg (hVpos i).le (by positivity)))
  -- termwise bound (eq:summands)
  have hterm : ∀ s : QuadB (setup X) B, summ X k good St I s.1 t.1 ≤
      if summ X k good St I s.1 t.1 ≠ 0 then
        ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ * (∏ i ∈ I, ((setup X).V i)⁻¹) *
          wS X I (xT X I s.1.1.1 t.1.1.1) else 0 := by
    intro s
    split_ifs with h
    · obtain ⟨bs, hbs, himg, hfil⟩ := row_trans (summ_facts h37 h).1
      have hle := summ_le (good := good) (St := St) (I := I) h37 ηm ψm hη hψ s.1 t.1
      rw [weight_eq (fun i => (hbs i).2) himg hfil] at hle
      exact hle
    · rw [ne_eq, not_not] at h
      rw [h]
  -- every supported row has its `T_f` tuple in `TfTuples`
  have hmaps : ∀ s ∈ Finset.univ.filter (fun s : QuadB (setup X) B =>
      summ X k good St I s.1 t.1 ≠ 0), xT X I s.1.1.1 t.1.1.1 ∈ TfS X I := by
    intro s hs
    obtain ⟨bs, hbs, -, hfil⟩ := row_trans (summ_facts h37 (Finset.mem_filter.1 hs).2).1
    exact xT_mem (fun i => (hbs i).2) hfil
  -- the masses (lines 807-808)
  have htot : ∑ x ∈ TfS X I, wS X I x ≤ 1 := RawProto.tot_mass X hVpos I
  have hexc : ∑ x ∈ E, wS X I x ≤ f ^ (-(1 / 4 : ℝ)) :=
    ((RawProto.exc_mass X hVpos I E hEsub).trans hEw).trans
      (RawProto.exp_le_rpow f (X.w (I.max' hI)) hf (hw _))
  have hsub : ∑ x ∈ TfS X I \ E, wS X I x ≤ ∑ x ∈ TfS X I, wS X I x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hwS x)
  -- the counts (lines 805-808)
  have hcnt1 : ∀ x ∈ TfS X I \ E, ((rowsX X k good St I B t x).card : ℝ) ≤ 16 * (B : ℝ) := by
    intro x hx
    have := count_nonexc (k := k) (good := good) (St := St) h4 h37 h39 hB hI t E hE x
      (Finset.mem_sdiff.1 hx).2
    exact_mod_cast this
  have hcnt2 : ∀ x ∈ E, ((rowsX X k good St I B t x).card : ℝ) ≤
      16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K) := by
    intro x _
    have := count_exc (k := k) (good := good) (St := St) h4 h37 h39 hI t x
    exact_mod_cast this
  calc ∑ s : QuadB (setup X) B, summ X k good St I s.1 t.1
      ≤ ∑ s : QuadB (setup X) B, (if summ X k good St I s.1 t.1 ≠ 0 then
          ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I (xT X I s.1.1.1 t.1.1.1) else 0) :=
        Finset.sum_le_sum (fun s _ => hterm s)
    _ = ∑ s ∈ Finset.univ.filter (fun s : QuadB (setup X) B => summ X k good St I s.1 t.1 ≠ 0),
          ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I (xT X I s.1.1.1 t.1.1.1) :=
        (Finset.sum_filter _ _).symm
    _ = ∑ x ∈ TfS X I, ∑ s ∈ (Finset.univ.filter (fun s : QuadB (setup X) B =>
            summ X k good St I s.1 t.1 ≠ 0)).filter (fun s => xT X I s.1.1.1 t.1.1.1 = x),
          ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I (xT X I s.1.1.1 t.1.1.1) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ x ∈ TfS X I, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * ((rowsX X k good St I B t x).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.filter_filter]
        rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.1 hs).2.2])]
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
    _ = ∑ x ∈ TfS X I \ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * ((rowsX X k good St I B t x).card : ℝ) +
        ∑ x ∈ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * ((rowsX X k good St I B t x).card : ℝ) :=
        (Finset.sum_sdiff hEsub).symm
    _ ≤ ∑ x ∈ TfS X I \ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) * (16 * (B : ℝ)) +
        ∑ x ∈ E, (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * wS X I x) *
          (16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K)) := by
        apply add_le_add
        · exact Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hcnt1 x hx) (mul_nonneg hC (hwS x)))
        · exact Finset.sum_le_sum (fun x hx =>
            mul_le_mul_of_nonneg_left (hcnt2 x hx) (mul_nonneg hC (hwS x)))
    _ = (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * (16 * (B : ℝ))) * ∑ x ∈ TfS X I \ E, wS X I x +
        (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) *
          (16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K))) *
          ∑ x ∈ E, wS X I x := by
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun x _ => by ring)
        · exact Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) * (16 * (B : ℝ))) * 1 +
        (ηm ^ 2 * ψm * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ *
            (∏ i ∈ I, ((setup X).V i)⁻¹) *
          (16 * ((((setup X).J : ℝ) + 1) ^ (setup X).K * (B : ℝ) ^ (setup X).K))) *
          f ^ (-(1 / 4 : ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hsub.trans htot) (by positivity)
        · exact mul_le_mul_of_nonneg_left hexc (by positivity)
    _ = 16 * ηm ^ 2 * ψm * (∏ i ∈ I, ((setup X).V i)⁻¹) *
          ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
            (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
        field_simp
    _ ≤ 16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ (setup X).K *
          ((B : ℝ) * ((((setup X).J : ℝ) + 1) ^ (setup X).K)⁻¹ +
            (B : ℝ) ^ (setup X).K * f ^ (-(1 / 4 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ hQ
        exact mul_le_mul_of_nonneg_left hcIle (by positivity)

/-- `Dirty.RawF1` (n20) from `Count.T1` (n4), `Dirty.SummandsF` (n37), `Dirty.DetS` (n39). -/
theorem rawF1 (h4 : Count.T1) (h37 : SummandsF) (h39 : DetS) : RawF1 := by
  intro X k f v0 ηm ψm good hB hv0 hV hf hw hη hψ hgood St I hI B t
  exact main h4 h37 h39 X k f v0 ηm ψm good hB hv0 hV hf hw hη hψ hgood St I hI B t

end R271
end Dirty

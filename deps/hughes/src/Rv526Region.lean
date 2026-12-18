import RootEdgeBadBoundary487
import RootEdgeRegionGrid487
import Rv526Lines

/-! Reviewer check: RegionCount (n113) from BadBoundary (n110),
RegionGrid (n112) and ClassEstimate (n66), following steps R1-R9 of the report. -/

namespace Rv526
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory

open Classical in
/-- The filtered lattice points whose root coordinate lies in `U`, with the key's lines. -/
noncomputable def Ept (X : Data) (ν : ℤ) (A B : ℝ) (p : Key X) (U : Set (ℝ × ℝ × ℝ)) :
    Finset Vec :=
  (boxPts A B).filter (fun Q =>
    ((Q.1 : ℝ) / A, (Q.2 : ℝ) / B, (cOf Q : ℝ) / Q.1) ∈ U ∧ linesAt X ν p Q)

open Classical in
theorem count_eq (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (p : Key X) :
    count X k ν A B p = (Ept X ν A B p (region X k ν A B p)).card := by
  unfold count Ept
  apply congrArg Finset.card
  ext Q
  simp only [Finset.mem_filter]

open Classical in
theorem Ept_mono (X : Data) (ν : ℤ) (A B : ℝ) (p : Key X) {U U' : Set (ℝ × ℝ × ℝ)}
    (h : U ⊆ U') : Ept X ν A B p U ⊆ Ept X ν A B p U' := by
  intro Q hQ
  simp only [Ept, Finset.mem_filter] at hQ ⊢
  exact ⟨hQ.1, h hQ.2.1, hQ.2.2⟩

open Classical in
theorem Ept_cell (X : Data) (hB : BandHyp X) (ν : ℤ) (T A B : ℝ) (p : Key X)
    (hp : p ∈ keys X ν T) (Qc : Cell) :
    (Ept X ν A B p Qc.set).card =
      lineCount A B ν (primes X p) (lamOf X p) Qc.I1 Qc.I2 Qc.I3 := by
  unfold lineCount Ept
  apply congrArg Finset.card
  ext Q
  simp only [Finset.mem_filter, Cell.set, Set.mem_prod]
  rw [linesAt_iff X hB ν T p hp Q]
  simp only [and_assoc]

open Classical in
theorem Ept_union (X : Data) (ν : ℤ) (A B : ℝ) (p : Key X) (J : Finset Cell)
    (hd : ∀ Q ∈ J, ∀ Q' ∈ J, Q ≠ Q' → Disjoint Q.set Q'.set) :
    ((Ept X ν A B p (cellUnion J)).card : ℝ) =
      ∑ Qc ∈ J, ((Ept X ν A B p Qc.set).card : ℝ) := by
  have h1 : Ept X ν A B p (cellUnion J) = J.biUnion (fun Qc => Ept X ν A B p Qc.set) := by
    ext Q
    simp only [Ept, Finset.mem_filter, Finset.mem_biUnion, cellUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hQ, ⟨Qc, hQc, hm⟩, hl⟩
      exact ⟨Qc, hQc, hQ, hm, hl⟩
    · rintro ⟨Qc, hQc, hQ, hm, hl⟩
      exact ⟨hQ, ⟨Qc, hQc, hm⟩, hl⟩
  rw [h1, Finset.card_biUnion]
  · push_cast
    rfl
  · intro Qc hQc Qc' hQc' hne
    show Disjoint (Ept X ν A B p Qc.set) (Ept X ν A B p Qc'.set)
    rw [Finset.disjoint_left]
    intro Q hQ hQ'
    simp only [Ept, Finset.mem_filter] at hQ hQ'
    exact Set.disjoint_left.1
      (hd Qc (Finset.mem_coe.1 hQc) Qc' (Finset.mem_coe.1 hQc') hne) hQ.2.1 hQ'.2.1

theorem interval_vol {a b : ℝ} {I : Set ℝ} (h1 : Set.Ioo a b ⊆ I) (h2 : I ⊆ Set.Icc a b) :
    volume I = ENNReal.ofReal (b - a) := by
  apply le_antisymm
  · calc volume I ≤ volume (Set.Icc a b) := measure_mono h2
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
  · calc ENNReal.ofReal (b - a) = volume (Set.Ioo a b) := Real.volume_Ioo.symm
      _ ≤ volume I := measure_mono h1

theorem cell_vol (Q : Cell) (hQ : Q.valid) :
    volume Q.set ≠ ⊤ ∧ (volume Q.set).toReal = Q.vol := by
  obtain ⟨_, h12, _, _, h22, _, _, h32, _, s1, s1', s2, s2', s3, s3', _, _, _, _⟩ := hQ
  have v1 := interval_vol s1 s1'
  have v2 := interval_vol s2 s2'
  have v3 := interval_vol s3 s3'
  have hset : volume Q.set = ENNReal.ofReal (Q.b1 - Q.a1) *
      (ENNReal.ofReal (Q.b2 - Q.a2) * ENNReal.ofReal (Q.b3 - Q.a3)) := by
    rw [Cell.set, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, v1, v2, v3]
  rw [hset]
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 h12),
    ENNReal.toReal_ofReal (sub_nonneg.2 h22), ENNReal.toReal_ofReal (sub_nonneg.2 h32)]
  unfold Cell.vol
  ring

open Classical in
theorem union_vol (J : Finset Cell) (hv : ∀ Q ∈ J, Q.valid)
    (hd : ∀ Q ∈ J, ∀ Q' ∈ J, Q ≠ Q' → Disjoint Q.set Q'.set) :
    volume (cellUnion J) ≠ ⊤ ∧ (volume (cellUnion J)).toReal = ∑ Q ∈ J, Q.vol := by
  have hU : cellUnion J = ⋃ Q ∈ J, Q.set := by
    ext q
    simp [cellUnion]
  have hsum : volume (cellUnion J) = ∑ Q ∈ J, volume Q.set := by
    rw [hU]
    apply measure_biUnion_finset
    · intro Q hQ Q' hQ' hne
      exact hd Q hQ Q' hQ' hne
    · intro Q hQ
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m1, m2, m3⟩ := hv Q hQ
      exact m1.prod (m2.prod m3)
  rw [hsum]
  refine ⟨ENNReal.sum_ne_top.2 (fun Q hQ => (cell_vol Q (hv Q hQ)).1), ?_⟩
  rw [ENNReal.toReal_sum (fun Q hQ => (cell_vol Q (hv Q hQ)).1)]
  exact Finset.sum_congr rfl (fun Q hQ => (cell_vol Q (hv Q hQ)).2)

open Classical in
theorem regionCount_of (hBB : BadBoundary) (hRG : RegionGrid) (hCE : ClassEstimate) :
    RegionCount := by
  -- R1: the constant, chosen before all data.
  obtain ⟨Cc, hCc0, hCE⟩ := hCE
  refine ⟨max 1 Cc, le_max_left _ _, ?_⟩
  intro X k ν c L A B T p hν hA2 hB2 hT1 hL hexpA hexpB hνT hB hcw hP hY hp
  have hp' := hp
  simp only [keys, Finset.mem_filter, Finset.mem_product] at hp'
  have hG : IsG (setup X) p.2.1 := by
    have h := hp'.1.2.1
    unfold lists at h
    exact (Finset.mem_filter.1 h).2
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hAB : 0 ≤ A * B := mul_nonneg hA0.le hB0.le
  -- R2: primes of the key are primes not dividing ν.
  have hprimes : ∀ n ∈ primes X p, n.Prime ∧ ¬ (n : ℤ) ∣ ν := by
    intro n hn
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hn
    have hq := q.2.2
    exact ⟨(Finset.mem_filter.1 hq).2, (hP q.1 q.2.1 hq).2⟩
  -- R7: the mesh and the grid.
  set δ : ℝ := Real.exp (-L / 3600) with hδdef
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ4 : δ ≤ 1 / 4 := by
    have h4 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
    rw [hδdef, ← h4]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨cuts, hcuts, hBC⟩ := hBB X k ν c p.2.1 hν hY hG hcw (fun i q hq => (hP i q hq).1)
  obtain ⟨cells, inside, outside, hcard, hIO, hOD, hvalid, hdisj, hin, hout, hgap0⟩ :=
    hRG X k ν A B T δ p cuts hν hA2 hB2 hT1 hδ0 hδ4 hνT hp hBC
  have hgap : (∑ Q ∈ outside, Q.vol) - (∑ Q ∈ inside, Q.vol) ≤ δ * boundary X k ν c T := by
    refine le_trans hgap0 (mul_le_mul_of_nonneg_left ?_ hδ0.le)
    unfold boundary
    linarith
  -- R4/R5: volumes and counts of the cell unions.
  have hdI : ∀ Q ∈ inside, ∀ Q' ∈ inside, Q ≠ Q' → Disjoint Q.set Q'.set :=
    fun Q hQ Q' hQ' => hdisj Q (hOD (hIO hQ)) Q' (hOD (hIO hQ'))
  have hdO : ∀ Q ∈ outside, ∀ Q' ∈ outside, Q ≠ Q' → Disjoint Q.set Q'.set :=
    fun Q hQ Q' hQ' => hdisj Q (hOD hQ) Q' (hOD hQ')
  obtain ⟨hIfin, hIvol⟩ := union_vol inside (fun Q hQ => hvalid Q (hOD (hIO hQ))) hdI
  obtain ⟨hOfin, hOvol⟩ := union_vol outside (fun Q hQ => hvalid Q (hOD hQ)) hdO
  -- R3/R6: the per-cell estimate.
  set κ : ℝ := A * B / (Real.pi ^ 2 / 6) * density X p with hκdef
  obtain ⟨hκ0, hκ1⟩ := kappa_bounds X hB p A B hA0.le hB0.le
  have hm0 : 0 < min A B := lt_min hA0 hB0
  have hrp0 : 0 ≤ (min A B) ^ (-(1 / 100 : ℝ)) := Real.rpow_nonneg hm0.le _
  have hS0 : (0 : ℝ) ≤ (modulus X p : ℝ) ^ 4 := by positivity
  set ε : ℝ := Cc * A * B * (modulus X p : ℝ) ^ 4 * (min A B) ^ (-(1 / 100 : ℝ)) with hεdef
  have hε0 : 0 ≤ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCc0 hA0.le) hB0.le) hS0) hrp0
  have hcell : ∀ Qc ∈ cells,
      |((Ept X ν A B p Qc.set).card : ℝ) - κ * Qc.vol| ≤ ε := by
    intro Qc hQc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, s1, s1', s2, s2', s3, s3', s3'', _, _, _⟩ :=
      hvalid Qc hQc
    have h := hCE A B ν (primes X p) (lamOf X p) Qc.a1 Qc.b1 Qc.a2 Qc.b2 Qc.a3 Qc.b3
      Qc.I1 Qc.I2 Qc.I3 hA2 hB2 hprimes h1 h2 h3 h4 h5 h6 h7 h8 h9 s1 s1' s2 s2' s3 s3' s3''
    rw [← Ept_cell X hB ν T A B p hp Qc, mainterm_eq X hB p] at h
    exact h
  have hsumJ : ∀ J ⊆ cells,
      |(∑ Qc ∈ J, ((Ept X ν A B p Qc.set).card : ℝ)) - κ * ∑ Qc ∈ J, Qc.vol| ≤
        (cells.card : ℝ) * ε := by
    intro J hJ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ Qc ∈ J, (((Ept X ν A B p Qc.set).card : ℝ) - κ * Qc.vol)|
        ≤ ∑ Qc ∈ J, |((Ept X ν A B p Qc.set).card : ℝ) - κ * Qc.vol| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ Qc ∈ J, ε := Finset.sum_le_sum (fun Qc hQc => hcell Qc (hJ hQc))
      _ = (J.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cells.card : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hJ) hε0
  -- R8: the exponents.
  have hδ3 : δ ^ (-(3 : ℤ)) = Real.exp (L / 1200) := by
    rw [hδdef, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast,
      ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hm : (min A B) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-L / 600) := by
    have hlog : L / 6 ≤ Real.log (min A B) := by
      have h := Real.log_le_log (Real.exp_pos _) (le_min hexpA hexpB)
      rwa [Real.log_exp] at h
    rw [Real.rpow_def_of_pos hm0]
    exact Real.exp_le_exp.2 (by linarith)
  have hCcle : Cc ≤ max 1 Cc := le_max_right _ _
  have hEb : (cells.card : ℝ) * ε ≤
      A * B * (64 * max 1 Cc * (modulus X p : ℝ) ^ 4 * Real.exp (-L / 1200)) := by
    have hAB4 : 0 ≤ A * B * (modulus X p : ℝ) ^ 4 := mul_nonneg hAB hS0
    have hexp : Real.exp (L / 1200) * Real.exp (-L / 600) = Real.exp (-L / 1200) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (cells.card : ℝ) * ε ≤ 64 * δ ^ (-(3 : ℤ)) * ε := mul_le_mul_of_nonneg_right hcard hε0
      _ = 64 * Real.exp (L / 1200) *
            (Cc * (A * B * (modulus X p : ℝ) ^ 4) * (min A B) ^ (-(1 / 100 : ℝ))) := by
          rw [hδ3, hεdef]; ring
      _ ≤ 64 * Real.exp (L / 1200) *
            (max 1 Cc * (A * B * (modulus X p : ℝ) ^ 4) * Real.exp (-L / 600)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hCcle hAB4) hm hrp0
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hAB4)
      _ = A * B * (64 * max 1 Cc * (modulus X p : ℝ) ^ 4 *
            (Real.exp (L / 1200) * Real.exp (-L / 600))) := by ring
      _ = A * B * (64 * max 1 Cc * (modulus X p : ℝ) ^ 4 * Real.exp (-L / 1200)) := by
          rw [hexp]
  -- R9: the sandwich.
  have hNI : ((Ept X ν A B p (cellUnion inside)).card : ℝ) ≤ (count X k ν A B p : ℝ) := by
    rw [count_eq]
    exact_mod_cast Finset.card_le_card (Ept_mono X ν A B p hin)
  have hNO : (count X k ν A B p : ℝ) ≤ ((Ept X ν A B p (cellUnion outside)).card : ℝ) := by
    rw [count_eq]
    exact_mod_cast Finset.card_le_card (Ept_mono X ν A B p hout)
  have hvI : (∑ Q ∈ inside, Q.vol) ≤ (volume (region X k ν A B p)).toReal := by
    rw [← hIvol]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hOfin (measure_mono hout))
      (measure_mono hin)
  have hvO : (volume (region X k ν A B p)).toReal ≤ ∑ Q ∈ outside, Q.vol := by
    rw [← hOvol]
    exact ENNReal.toReal_mono hOfin (measure_mono hout)
  have hI := hsumJ inside (fun Q hQ => hOD (hIO hQ))
  have hO := hsumJ outside hOD
  rw [← Ept_union X ν A B p inside hdI] at hI
  rw [← Ept_union X ν A B p outside hdO] at hO
  rw [abs_le] at hI hO
  set vR : ℝ := (volume (region X k ν A B p)).toReal with hvRdef
  set vI : ℝ := ∑ Q ∈ inside, Q.vol with hvIdef
  set vO : ℝ := ∑ Q ∈ outside, Q.vol with hvOdef
  have k1 : κ * (vO - vR) ≤ κ * (vO - vI) := mul_le_mul_of_nonneg_left (by linarith) hκ0
  have k2 : κ * (vR - vI) ≤ κ * (vO - vI) := mul_le_mul_of_nonneg_left (by linarith) hκ0
  have k3 : κ * (vO - vI) ≤ A * B * (vO - vI) := mul_le_mul_of_nonneg_right hκ1 (by linarith)
  have k4 : A * B * (vO - vI) ≤ A * B * (δ * boundary X k ν c T) :=
    mul_le_mul_of_nonneg_left hgap hAB
  rw [abs_le]
  constructor
  · linarith [hI.1, hI.2, hO.1, hO.2, hEb, k1, k2, k3, k4, hNI, hNO]
  · linarith [hI.1, hI.2, hO.1, hO.2, hEb, k1, k2, k3, k4, hNI, hNO]

end Rv526

import RootEdgeStartFacts487
import RootEdgeScaleFacts487

/-! unit: proof of the frozen n115 `RootEdge487.StartFacts` from the frozen n114
`RootEdge487.ScaleFacts` (passed to the gate with `--uses n114`).
Witness: `max s_F (exp Λ)`, where `s_F` is the n114 threshold and
`Λ = max (max (3600 log 4) (6 log (2v))) (max v (36 CT^2))`. -/

namespace StartFactsProof529
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

/-- A member of a band (under `BHyp`) is a prime in `(exp w_i, exp (c w_i)]`. -/
lemma band_facts {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ} {X : Data} {hX : X.K = K0}
    {k : Kern} (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (i : Fin X.K) {p : ℕ}
    (hp : p ∈ X.band i) :
    p.Prime ∧ Real.exp (X.w i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
  rw [hb.1 i] at hp
  obtain ⟨hr, hpr, hlt⟩ := Finset.mem_filter.mp hp
  have hn : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact ⟨hpr, hlt, le_trans (by exact_mod_cast hn) (Nat.floor_le (Real.exp_pos _).le)⟩

/-- Spaced nonnegative starts: `c w_i ≤ w_j` whenever `i < j`. -/
lemma spaced_mono {K : ℕ} {c : ℝ} (hc : 2 ≤ c) (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) :
    ∀ (d : ℕ) (i j : Fin K), (i : ℕ) + 1 + d = (j : ℕ) → c * w i ≤ w j := by
  intro d
  induction d with
  | zero =>
    intro i j hij
    have h1 := hs i j (by simpa using hij)
    have h2 : c * w i ≤ 8 * c * w i := by nlinarith [hw i]
    linarith
  | succ d ih =>
    intro i j hij
    have hjK := j.2
    have hj : (j : ℕ) - 1 < K := by omega
    have h1 := ih i ⟨(j : ℕ) - 1, hj⟩ (by show (i : ℕ) + 1 + d = (j : ℕ) - 1; omega)
    have h2 := hs ⟨(j : ℕ) - 1, hj⟩ j (by show (j : ℕ) - 1 + 1 = (j : ℕ); omega)
    have h3 : w ⟨(j : ℕ) - 1, hj⟩ ≤ 8 * c * w ⟨(j : ℕ) - 1, hj⟩ := by
      nlinarith [hw ⟨(j : ℕ) - 1, hj⟩]
    linarith

/-- `BandHyp` from `BHyp` with nonnegative starts. -/
lemma bandHyp_of {K0 : ℕ} {hK0 : 1 ≤ K0} {c κ Cflat cY L : ℝ} {X : Data} {hX : X.K = K0}
    {k : Kern} (hb : BHyp K0 hK0 c κ Cflat cY L X hX k) (hc : 2 ≤ c)
    (hw : ∀ i, 0 ≤ X.w i) : BandHyp X := by
  have mono := spaced_mono hc X.w hw hb.2.1
  refine ⟨fun i p hp => ⟨(band_facts hb i hp).1, (band_facts hb i hp).2.1⟩, ?_⟩
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  obtain ⟨_, hlo_i, hhi_i⟩ := band_facts hb i hpi
  obtain ⟨_, hlo_j, hhi_j⟩ := band_facts hb j hpj
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℕ) < (j : ℕ) := h
    have hm := Real.exp_le_exp.mpr (mono ((j : ℕ) - (i : ℕ) - 1) i j (by omega))
    linarith
  · have h' : (j : ℕ) < (i : ℕ) := h
    have hm := Real.exp_le_exp.mpr (mono ((i : ℕ) - (j : ℕ) - 1) j i (by omega))
    linarith

lemma det_swap (z w : Vec) : det w z = -det z w := by
  unfold det; ring

/-- A nonzero one-edge envelope forces `|det z z'| ≤ 2 d0 (max T0 0) Y`. -/
lemma env_det_bound {k : Kern} {T0 : ℝ} {ψ : ℝ → ℝ} (hψ : ∀ t, T0 < |t| → ψ t = 0)
    (hk : k.ψ1 = ψ) (hY : 0 < k.Y) {z z' : Vec} {D a b : ℕ} (h : env k z z' D a b ≠ 0) :
    |((det z z' : ℤ) : ℝ)| ≤ 2 * k.d0 * (max T0 0 * k.Y) := by
  unfold env at h
  by_cases hdvd : (D : ℤ) ∣ det z z'
  · rw [if_pos hdvd] at h
    by_cases hwin : k.d0 ≤ (D : ℝ) ∧ (D : ℝ) < 2 * k.d0
    · rw [if_pos hwin] at h
      have hψne : k.ψ1 (((det z z' / D : ℤ) : ℝ) / k.Y) ≠ 0 := by
        intro h0; apply h; rw [h0]; simp
      rw [hk] at hψne
      have hq : |(((det z z' / D : ℤ) : ℝ) / k.Y)| ≤ T0 := by
        by_contra hcon; push_neg at hcon; exact hψne (hψ _ hcon)
      have hdet : det z z' = (D : ℤ) * (det z z' / D) := (Int.mul_ediv_cancel' hdvd).symm
      have hq' : |((det z z' / D : ℤ) : ℝ)| ≤ max T0 0 * k.Y := by
        rw [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hq
        exact le_trans hq (mul_le_mul_of_nonneg_right (le_max_left _ _) hY.le)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have hd0 : 0 ≤ 2 * k.d0 := by linarith [hwin.2]
      rw [hdet]
      push_cast
      rw [abs_mul, Nat.abs_cast]
      calc (D : ℝ) * |((det z z' / D : ℤ) : ℝ)|
          ≤ (2 * k.d0) * |((det z z' / D : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right hwin.2.le (abs_nonneg _)
        _ ≤ 2 * k.d0 * (max T0 0 * k.Y) := mul_le_mul_of_nonneg_left hq' hd0
    · rw [if_neg hwin] at h; simp at h
  · rw [if_neg hdvd] at h; exact absurd rfl h

/-- First-coordinate window at the real root forces `τ ∈ [1/16, 16]`. -/
lemma tau_bounds {A s τ : ℝ} (hA : 0 < A) (hs1 : 1 ≤ s) (hs16 : s ≤ 16)
    (h1 : A ≤ A * s * τ) (h2 : A * s * τ ≤ 16 * A) : 1 / 16 ≤ τ ∧ τ ≤ 16 := by
  have e1 : 1 ≤ s * τ := by
    by_contra hcon; push_neg at hcon; nlinarith
  have e2 : s * τ ≤ 16 := by
    by_contra hcon; push_neg at hcon; nlinarith
  have hτ : 0 < τ := by
    by_contra hcon; push_neg at hcon; nlinarith
  constructor <;> nlinarith

/-- Line 960 at `R = 1` with the frozen size `(32 + 16384 |ν| max T0 0) d0 Y`. -/
lemma path_bound {ν : ℤ} {k : Kern} {A B T0 : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ t, T0 < |t| → ψ t = 0) (hk : k.ψ1 = ψ) (hY : 1 ≤ k.Y) (hd : 1 / 2 < k.d0)
    (hA : 0 < A) (hν : 1 ≤ |(ν : ℝ)|) :
    PathBoundAt ν k A B ((32 + 16384 * |(ν : ℝ)| * max T0 0) * k.d0 * k.Y) 1 := by
  intro s t0 r n z Dd a b hs1 hs16 hr0 hr1 hn1 hn2 hz0 hfirst hedge
  have hYp : 0 < k.Y := by linarith
  have hU : 0 ≤ max T0 0 := le_max_right _ _
  have hE0 : 0 ≤ 2 * k.d0 * (max T0 0 * k.Y) := by
    have : 0 ≤ k.d0 := by linarith
    positivity
  have htau : ∀ j ≤ n, 1 / 16 ≤ tau ((ν : ℝ) * r) (z j) ∧ tau ((ν : ℝ) * r) (z j) ≤ 16 := by
    intro j hj
    obtain ⟨h1, h2⟩ := hfirst j hj
    simp only [gEr] at h1 h2
    exact tau_bounds hA hs1 hs16 h1 h2
  have hdetb : ∀ j < n, |((det (z j) (z (j + 1)) : ℤ) : ℝ)| ≤ 2 * k.d0 * (max T0 0 * k.Y) := by
    intro j hj
    rcases hedge j hj with h | h
    · exact env_det_bound hψ hk hYp h
    · have h' := env_det_bound hψ hk hYp h
      rwa [det_swap, Int.cast_neg, abs_neg] at h'
  -- the second coordinates
  have hsec : ∀ j ≤ n, |((z j).2 : ℝ)| ≤ 272 * (2 * k.d0 * (max T0 0 * k.Y)) := by
    intro j hj
    have hj2 : j ≤ 2 := by omega
    interval_cases j
    · rw [hz0]; simp [e1]; positivity
    · have h := hdetb 0 (by omega)
      rw [hz0] at h
      simp only [det, e1, zero_add] at h
      push_cast at h
      simp only [one_mul, zero_mul, sub_zero] at h
      linarith
    · have h0 := hdetb 0 (by omega)
      have h1 := hdetb 1 (by omega)
      rw [hz0] at h0
      simp only [det, e1, zero_add] at h0
      push_cast at h0
      simp only [one_mul, zero_mul, sub_zero] at h0
      obtain ⟨ht1lo, ht1hi⟩ := htau 1 (by omega)
      obtain ⟨ht2lo, ht2hi⟩ := htau 2 (by omega)
      have hid : ((det (z 1) (z 2) : ℤ) : ℝ) =
          tau ((ν : ℝ) * r) (z 1) * ((z 2).2 : ℝ) - ((z 1).2 : ℝ) * tau ((ν : ℝ) * r) (z 2) := by
        simp only [det, tau]; push_cast; ring
      simp only [Nat.reduceAdd] at h1
      rw [hid] at h1
      set E := 2 * k.d0 * (max T0 0 * k.Y)
      set t1 := tau ((ν : ℝ) * r) (z 1)
      set t2 := tau ((ν : ℝ) * r) (z 2)
      have hprod : |((z 1).2 : ℝ) * t2| ≤ 16 * E := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t2)]
        nlinarith [abs_nonneg ((z 1).2 : ℝ)]
      have hmain : |t1 * ((z 2).2 : ℝ)| ≤ 17 * E := by
        have habs := abs_add_le (t1 * ((z 2).2 : ℝ) - ((z 1).2 : ℝ) * t2) (((z 1).2 : ℝ) * t2)
        simp only [sub_add_cancel] at habs
        linarith
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t1)] at hmain
      nlinarith [abs_nonneg ((z 2).2 : ℝ)]
  intro j hj
  have hs2 := hsec j hj
  obtain ⟨htlo, hthi⟩ := htau j hj
  have hfirst_eq : ((z j).1 : ℝ) = tau ((ν : ℝ) * r) (z j) + (ν : ℝ) * r * ((z j).2 : ℝ) := by
    simp only [tau]; ring
  have hνr : |(ν : ℝ) * r| ≤ |(ν : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_right (abs_nonneg _) hr1.le
  have hprod2 : |(ν : ℝ) * r * ((z j).2 : ℝ)| ≤
      |(ν : ℝ)| * (272 * (2 * k.d0 * (max T0 0 * k.Y))) := by
    rw [abs_mul]
    exact mul_le_mul hνr hs2 (abs_nonneg _) (abs_nonneg _)
  have h1 : |((z j).1 : ℝ)| ≤ 16 + |(ν : ℝ)| * (272 * (2 * k.d0 * (max T0 0 * k.Y))) := by
    rw [hfirst_eq]
    have := abs_add_le (tau ((ν : ℝ) * r) (z j)) ((ν : ℝ) * r * ((z j).2 : ℝ))
    rw [abs_of_pos (by linarith : (0 : ℝ) < tau ((ν : ℝ) * r) (z j))] at this
    linarith
  have hdY : 1 / 2 ≤ k.d0 * k.Y := by nlinarith
  have hP : 0 ≤ |(ν : ℝ)| * k.d0 * max T0 0 * k.Y := by
    have : 0 ≤ k.d0 := by linarith
    positivity
  have hQ : 0 ≤ k.d0 * max T0 0 * k.Y := by
    have : 0 ≤ k.d0 := by linarith
    positivity
  constructor
  · nlinarith
  · nlinarith

/-- The frozen n115 statement, from the frozen n114 statement. -/
theorem startFacts (h114 : RootEdge487.ScaleFacts) : RootEdge487.StartFacts := by
  intro F hF
  obtain ⟨s0, hs0, hS⟩ := h114 F hF
  obtain ⟨hν, hc, hκ, hθ, hθκ, _hA0, hCflat, _hcY, hcθ, _hψm, hψ⟩ := hF
  refine ⟨max s0 (Real.exp (max (max (3600 * Real.log 4) (6 * Real.log (2 * v F)))
    (max (v F) (36 * CT F ^ 2)))), le_trans hs0 (le_max_left _ _), ?_⟩
  intro x hx X hX k A B hAt hact
  obtain ⟨hL1, -, -, -, -, hactS⟩ := hS x (le_trans (le_max_left _ _) hx) X hX k A B hAt
  obtain ⟨hd, -, hsize1, hlogsize⟩ := hactS hact
  set L := Real.log x with hLdef
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_right _ _) hx)
  have hLΛ : max (max (3600 * Real.log 4) (6 * Real.log (2 * v F)))
      (max (v F) (36 * CT F ^ 2)) ≤ L :=
    (Real.le_log_iff_exp_le hxpos).mpr (le_trans (le_max_right _ _) hx)
  have h3600 : 3600 * Real.log 4 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLΛ
  have h2v : 6 * Real.log (2 * v F) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLΛ
  have hvL : v F ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLΛ
  have hCT36 : 36 * CT F ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLΛ
  have hLp : 0 < L := by linarith
  -- fixed-data signs
  have hv1 : 1 ≤ v F := by
    unfold v
    have h := Int.one_le_abs hν
    have h' : ((1 : ℤ) : ℝ) ≤ ((|F.ν| : ℤ) : ℝ) := Int.cast_le.mpr h
    simpa [Int.cast_abs] using h'
  have hU : 0 ≤ U F := le_max_right _ _
  have hcp32 : 32 ≤ cp F := by
    have hm : 0 ≤ 16384 * v F * U F := by have := hv1; positivity
    unfold cp; linarith
  have hCT : 0 ≤ CT F := by
    unfold CT alpha
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ cp F)
    linarith
  have hCflat1 : 1 ≤ F.Cflat := by
    have : 0 ≤ 30 * F.κ * (F.K0 : ℝ) := by positivity
    linarith
  -- the At pieces
  have hb := hAt.1.1
  have hk : k.ψ1 = F.ψ := hAt.1.2.2.2.2.2.2
  have hY : 1 ≤ k.Y := hb.2.2.2.2.1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hstart : ∀ i, Real.log L ≤ X.w i := fun i =>
    le_trans (le_mul_of_one_le_left hlogL hCflat1) (hb.2.2.1 i)
  have hw : ∀ i, 0 ≤ X.w i := fun i => le_trans hlogL (hstart i)
  -- x^(1/6) = exp (L/6) ≥ 2
  have hx6 : x ^ (1 / 6 : ℝ) = Real.exp (L * (1 / 6)) := Real.rpow_def_of_pos hxpos _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hx62 : 2 ≤ x ^ (1 / 6 : ℝ) := by
    rw [hx6]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (L * (1 / 6)) := Real.exp_le_exp.mpr (by nlinarith)
  have hA2 : 2 ≤ A := le_trans hx62 hAt.2.1
  have hB2 : 2 ≤ B := le_trans hx62 hAt.2.2
  -- the product bound v * size ≤ A B / 2
  have hprod : v F * size F k ≤ A * B / 2 := by
    have hu0 : 0 ≤ u F := by unfold u; linarith
    have hu : u F ≤ 1 / 2 := by unfold u; linarith
    have hLu : L ^ u F ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hu
    have hM0 : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLp.le _
    have hMM : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
      rw [← Real.rpow_add hLp]; norm_num
    have h6 : 6 * CT F ≤ L ^ (1 / 2 : ℝ) := by
      by_contra hcon; push_neg at hcon
      have : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) < (6 * CT F) * (6 * CT F) :=
        mul_self_lt_mul_self hM0 hcon
      nlinarith
    have hCTL : CT F * L ^ u F ≤ L / 6 := by
      calc CT F * L ^ u F ≤ CT F * L ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hLu hCT
        _ ≤ L / 6 := by nlinarith
    have hsizep : 0 < size F k := by linarith
    have h2vp : 0 < 2 * v F := by linarith
    have hlog : Real.log (2 * v F * size F k) ≤ L * (1 / 6) + L * (1 / 6) := by
      rw [Real.log_mul h2vp.ne' hsizep.ne']
      linarith
    have hle : 2 * v F * size F k ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) := by
      rw [hx6, ← Real.exp_add]
      exact (Real.log_le_iff_le_exp (by positivity)).mp hlog
    have hAB : x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) ≤ A * B :=
      mul_le_mul hAt.2.1 hAt.2.2 (by linarith) (by linarith)
    linarith
  refine ⟨h3600, hA2, hB2, hsize1, hprod, bandHyp_of hb hc hw,
    fun i => mul_nonneg (by linarith) (hw i), ?_, ?_⟩
  · intro i p hp
    have hpb : p ∈ X.band i := (Finset.mem_filter.mp hp).1
    obtain ⟨_, hlo, hhi⟩ := band_facts hb i hpb
    refine ⟨hhi, ?_⟩
    intro hdiv
    -- p > exp (w i) ≥ L ≥ v = |ν| ≥ p
    have hexpL : L ≤ Real.exp (X.w i) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hLp).symm
        _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (hstart i)
    have hνpos : 0 < |F.ν| := abs_pos.mpr hν
    have hle : (p : ℤ) ≤ |F.ν| := Int.le_of_dvd hνpos ((dvd_abs _ _).mpr hdiv)
    have hle' : (p : ℝ) ≤ v F := by
      unfold v
      have : (((p : ℤ)) : ℝ) ≤ ((|F.ν| : ℤ) : ℝ) := Int.cast_le.mpr hle
      simpa [Int.cast_abs] using this
    linarith
  · have hpb := path_bound (ν := F.ν) (A := A) (B := B) hψ hk hY hd (by linarith) hv1
    simpa [size, cp, v, U] using hpb

end StartFactsProof529

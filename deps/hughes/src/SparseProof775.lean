import SparseTools775

namespace SparseWork775
open ArcsMV ArcsAL ArcsALPlan MeasureTheory Set Filter

set_option maxHeartbeats 800000

theorem sparsePart : ArcsALPlan.SparsePart := by
  classical
  intro hS2 hMP cz Cz x1 hcz hZ As A Bq Bt C κ ϑ cX
    hAs hA hBq hBt hC hκ hκ1 hϑ hϑ1 hcX Cflat hflat1 hflat2
  obtain ⟨KM, xM, hKM, hxM, hMP⟩ := hMP Bq A κ hBq hA hκ hκ1
  obtain ⟨KS, xS, hS⟩ := hS2 cz Cz x1 hcz hZ As Bt ϑ C Cflat cX
    hAs hBt hϑ hϑ1 hC hcX hflat1 hflat2
  obtain ⟨xr, hxr⟩ := Filter.eventually_atTop.mp (eventually_sizes Bt cX hcX)
  refine ⟨4 * KM^2 * max KS 0, max (max 1 xM) (max xS xr), by positivity,
    (le_max_left 1 xM).trans (le_max_left _ _), ?_⟩
  intro x hx M N P u q s0 χm χk Pset w α β hq hqb hs0 hs0p hMlow hNlow hMNX
    hPlo hPhi hPset hw hAdm hβsup hβnorm
  have hxm : xM ≤ x := (le_max_right 1 xM).trans ((le_max_left _ _).trans hx)
  have hxs : xS ≤ x := (le_max_left xS xr).trans ((le_max_right _ _).trans hx)
  have hxxr : xr ≤ x := (le_max_right xS xr).trans ((le_max_right _ _).trans hx)
  obtain ⟨hx1, hL1, hcLog, hcPow⟩ := hxr x hxxr
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hM : 0 < M := (Real.rpow_pos_of_pos hxpos _).trans_le hMlow
  have hN : 0 < N := (Real.rpow_pos_of_pos hxpos _).trans_le hNlow
  have hMx : M ≤ 2*x := by
    have hcN : cX ≤ 2*N := by linarith
    have hh := mul_le_mul_of_nonneg_right hcN hxpos.le
    nlinarith
  let R : ℝ := M*N*Real.log x^Bt
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg hM.le hN.le) (Real.rpow_nonneg hLpos.le _)
  have hR2 : R ≤ x^(2 : ℝ) := by
    calc
      R ≤ (cX*x)*Real.log x^Bt := mul_le_mul_of_nonneg_right hMNX (Real.rpow_nonneg hLpos.le _)
      _ = x * (cX*Real.log x^Bt) := by ring
      _ ≤ x*x := mul_le_mul_of_nonneg_left hcLog hxpos.le
      _ = x^(2 : ℝ) := by norm_num [pow_two]
  have hs : (0 : ℝ) < s0 := by exact_mod_cast (show 0 < s0 by omega)
  let b : ℝ := KM * Real.log x^(1-A) / (s0 : ℝ)
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hKM (Real.rpow_nonneg hLpos.le _)) hs.le
  have hMal : ∀ t ∈ Icc (-R) R, ‖Mal M q s0 χm α t‖ ≤ b := by
    intro t ht
    exact hMP x hxm M t q s0 χm α hM hMx hq hqb hs0 hs0p hAdm
      ((abs_le.mpr ht).trans hR2)
  have hP : 0 < P := by
    have hp := Real.rpow_pos_of_pos hLpos Cflat
    linarith
  have hPs : ∀ t : ℝ, ‖Ps P Pset w (t+u)‖ ≤ 2 := fun t =>
    ps_le_two P hP Pset w hPset hw (t+u)
  let g : ℝ → ℝ := fun t => ‖Nbe N q χk β t‖^2
  have hg0 : ∀ t, 0 ≤ g t := fun t => sq_nonneg _
  have hg : Continuous g := (nbe_continuous N q χk β).norm.pow 2
  obtain ⟨τ, hτ⟩ := cell_maxima g hg
  let S : Finset ℤ := (Finset.Icc ⌊-R⌋ ⌊R⌋).filter (fun n =>
    ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ)+1 ∧ |t| ≤ R ∧
      Real.log x^(-As) < ‖Ps P Pset w (t+u)‖)
  have hS_witness : ∀ n ∈ S, ∃ t : ℝ, (n : ℝ) ≤ t ∧ t < (n : ℝ)+1 ∧
      |t| ≤ M*N*Real.log x^Bt ∧ Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ := by
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have hβsup' : ∀ k : ℕ, β (k : ℤ)*χk k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2*N := by
    intro k hk
    have hbne : β (k : ℤ) ≠ 0 := by intro hz; simp [hz] at hk
    simpa using hβsup (k : ℤ) hbne
  have hβnorm' : ∀ k : ℕ, ‖β (k : ℤ)*χk k‖ ≤ Real.log x^C := by
    intro k
    calc
      ‖β (k : ℤ)*χk k‖ = ‖β (k : ℤ)‖*‖χk k‖ := norm_mul _ _
      _ ≤ ‖β (k : ℤ)‖*1 := mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χk _) (norm_nonneg _)
      _ ≤ Real.log x^C := by simpa using hβnorm (k : ℤ)
  have hSum : (∑ n ∈ S, g (τ n)) ≤ max KS 0 * Real.log x^(2*C+1) := by
    have hh := hS x hxs (M*N) P u N Pset w (fun k : ℕ => β (k : ℤ)*χk k) S τ
      (mul_pos hM hN) hMNX hPlo hPhi hPset hw hNlow hβsup' hβnorm' hS_witness
      (fun n hn => ⟨(hτ n).1, (hτ n).2.1⟩)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left KS 0) (Real.rpow_nonneg hLpos.le _))
  let F : ℝ → ℝ := fun t => if Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ then
    ‖Ps P Pset w (t+u)‖^2 * ‖Mal M q s0 χm α t‖^2 * g t else 0
  have hF : ∀ t, 0 ≤ F t := by intro t; dsimp [F]; split_ifs <;> positivity
  have hcell : (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, 4*b^2*g (τ n) := by
    apply cell_integral_bound R S F (fun n => 4*b^2*g (τ n)) hR hF
      (fun n hn => by positivity)
    intro t ht hFt
    have hgood : Real.log x^(-As) < ‖Ps P Pset w (t+u)‖ := by
      by_contra hh
      simp [F, hh] at hFt
    have hfloor : ⌊t⌋ ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Int.floor_mono ht.1, Int.floor_mono ht.2⟩, ?_⟩
      exact ⟨t, Int.floor_le t, Int.lt_floor_add_one t, abs_le.mpr ht, hgood⟩
    have htcell : t ∈ Icc ((⌊t⌋ : ℤ) : ℝ) (((⌊t⌋ : ℤ) : ℝ)+1) :=
      ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩
    refine ⟨⌊t⌋, hfloor, htcell, ?_⟩
    have hsqPs : ‖Ps P Pset w (t+u)‖^2 ≤ 4 := by nlinarith [hPs t, norm_nonneg (Ps P Pset w (t+u))]
    have hsqMal : ‖Mal M q s0 χm α t‖^2 ≤ b^2 := by
      nlinarith [hMal t ht, norm_nonneg (Mal M q s0 χm α t)]
    have hmaxg : g t ≤ g (τ ⌊t⌋) := (hτ ⌊t⌋).2.2 t htcell
    dsimp [F]
    rw [ite_eq_left hgood]
    calc
      ‖Ps P Pset w (t+u)‖^2 * ‖Mal M q s0 χm α t‖^2 * g t
          ≤ 4 * b^2 * g t := by gcongr
      _ ≤ 4 * b^2 * g (τ ⌊t⌋) := mul_le_mul_of_nonneg_left hmaxg (by positivity)
  calc
    (∫ t in (-R)..R, F t) ≤ ∑ n ∈ S, 4*b^2*g (τ n) := hcell
    _ = (4*b^2) * ∑ n ∈ S, g (τ n) := by rw [Finset.mul_sum]
    _ ≤ (4*b^2) * (max KS 0 * Real.log x^(2*C+1)) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = (4*KM^2*max KS 0) * Real.log x^(3-2*A+2*C) / (s0 : ℝ)^2 := by
      have hpowers : (Real.log x^(1-A))^2 * Real.log x^(2*C+1) = Real.log x^(3-2*A+2*C) := by
        rw [← Real.rpow_mul_natCast hLpos.le, ← Real.rpow_add hLpos]
        congr 1
        norm_num
        ring
      calc
        (4*b^2) * (max KS 0 * Real.log x^(2*C+1)) =
            (4*KM^2*max KS 0) * ((Real.log x^(1-A))^2 * Real.log x^(2*C+1)) / (s0 : ℝ)^2 := by
          dsimp [b]
          ring
        _ = _ := by rw [hpowers]

end SparseWork775

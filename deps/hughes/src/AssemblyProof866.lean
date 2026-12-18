import AssemblyHelpers866

namespace EngineAsm.AssemblyProof866
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open EngineAsm.Plan
open Classical

/-- Local proof of the exact frozen Assembly, the paper 829-835,881-883. -/
theorem assembly : Assembly := by
  intro hPart hAdm hFit hSplit hCS hQ
  intro c κ θ C D cX hc hκ hθ hgap hC hD hcX
  let F : ℝ := 2 * D + 2
  let E0 : ℝ := F + 2 * C + 1
  let A0 : ℝ := E0 + 2
  let K0 : ℕ := max 1 ⌈(2 * E0 + 2) / κ⌉₊
  obtain ⟨hK0, hE, hA, hEA, hκK, hcut⟩ := hQ c κ θ C D cX hc hκ hθ hgap hC hD hcX
  obtain ⟨η0, ψ, ηm, ψm, T0, hcutoff⟩ := hPart
  obtain ⟨v0, v1, hv0, hv1, Cflat0, hC0, hClarge, hafter⟩ :=
    hcut η0 ψ ηm ψm T0 hcutoff
  refine ⟨K0, hK0, Cflat0, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨Qch, Qx0, hQch, hQx0, hbound⟩ := hafter Cflat hCf ν hν
  let B := Real.sqrt (5 * Qch * (v1 ^ 2) ^ K0)
  let Ch := (2 * (K0 : ℝ) + 2) * B * cX
  obtain ⟨xlarge, hlarge⟩ : ∃ t : ℝ, ∀ x : ℝ, t ≤ x →
      0 < x ∧ 2 ≤ Real.log x ∧ |(ν : ℝ)| + 1 ≤ x ^ (1 / 6 : ℝ) := by
    exact AssemblyHelpers866.large_threshold ν
  refine ⟨Ch, max Qx0 xlarge, ?_⟩
  intro x hx X hX M N γ ξ α β hb hs hlo hhi hM hN hMN hγ hξ hα hβ hβnorm
  have hxQ : Qx0 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨hxp, hL, hr⟩ := hlarge x ((le_max_right _ _).trans hx)
  let L := Real.log x
  let X' : Data := { X with J := ⌊L ^ κ⌋₊ }
  have hbands : Bands c Cflat θ x X := ⟨hb, hs, hlo, hhi⟩
  have hηbd : ∀ t : ℝ, |η0 t| ≤ ηm := fun t => hcutoff.2.2.2.2.2.2.1 t |>.2
  have hηsupp : ∀ t : ℝ, t < 1 ∨ 4 < t → η0 t = 0 := hcutoff.2.2.2.2.2.1
  let n : ℕ := ⌈(K0 : ℝ) * L ^ θ / Real.log 2⌉₊ + 1
  let scales : Finset ℕ := (Finset.range n).filter
    (fun j => ∃ a : Tup X, η0 ((aval a : ℝ) / (2 : ℝ) ^ j) ≠ 0)
  obtain ⟨hav, hscales, hcard, hroot⟩ := hFit K0 hK0 c κ θ A0 Cflat ηm x η0 ψ X hX
    hc hκ hθ (hC0.trans hCf) hL hηbd hηsupp hbands
  let T : ℕ → ℂ := fun j =>
    ∑ a : Tup X, sig ξ (aval a) * (η0 ((aval a : ℝ) / (2 : ℝ) ^ j) : ℂ) *
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
          γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0
  have hdecomp : EngSum X ν M N γ ξ α β = ∑ j ∈ scales, T j :=
    hSplit X ν M N γ ξ α β η0 n hav (hcutoff.2.2.2.2.2.2.2.1 n)
  obtain ⟨hMp, hNp, habslt⟩ := AssemblyHelpers866.mn_large |(ν : ℝ)| M N
    (abs_nonneg _) (hr.trans hM) (hr.trans hN)
  have habs : |(ν : ℝ)| ≤ M * N := habslt.le
  have hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋,
      ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν := by
    intro m _ kk _ hm hk
    exact AssemblyHelpers866.support_pos ν m kk M N hMp hNp habs
      ((hAdm x κ M α hα).1 m hm).1 (hβ kk hk).1
  have hT : ∀ j ∈ scales, ‖T j‖ ≤ B * M * N * L ^ (-F / 2) := by
    intro j hj
    let k : Kern := ⟨(2 : ℝ) ^ j, 1, η0, ψ, cmpM1 L A0 ((2 : ℝ) ^ j)⟩
    obtain ⟨hV, hQest⟩ := hbound x hxQ X' hX k M N ξ α β (hroot j hj)
      rfl rfl hM hN hMN hξ hα hβ hβnorm
    have hVnz : ∀ i : Fin X'.K, Vb X' i ≠ 0 := by
      intro i
      exact ne_of_gt (hv0.trans_le (hV i).1)
    have hsq := (hCS X' k ν M N γ ξ α β hMp hNp (by dsimp [k]; positivity)
      habs hVnz hηsupp hγ hpos).2.2.2.2.2.2
    change ‖T j‖ ^ 2 ≤ _ at hsq
    have hVP : (∏ i : Fin X'.K, Vb X' i ^ 2) ≤ (v1 ^ 2) ^ K0 := by
      calc
        _ ≤ ∏ _i : Fin X'.K, v1 ^ 2 := by
          apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
          intro i _
          exact (sq_le_sq₀ (hv0.trans_le (hV i).1).le hv1.le).2 (hV i).2
        _ = _ := by simp [X', hX]
    exact AssemblyHelpers866.block_norm (T j) M N k.Y (∏ i : Fin X'.K, Vb X' i ^ 2)
      Qch ‖QXi X' k ν M N ξ α β‖ L F v1 K0 hMp hNp (by dsimp [k]; positivity)
      (by positivity) hQch (by dsimp [L]; linarith) hVP hsq hQest
  rw [hdecomp]
  exact AssemblyHelpers866.sum_bound_two scales T B M N L θ D F cX x K0
    (Real.sqrt_nonneg _) hcX.le hxp.le (by dsimp [L]; linarith) hθ.le (by linarith)
    rfl hcard hMN hT
end EngineAsm.AssemblyProof866

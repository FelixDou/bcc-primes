import ArcsFoldPlan
-- unit: ArcIntAsm795.lean (sha256 e4b4fc5a0e66a639...) ported to the ArcsFold names of the re-cut (ArcsFoldDefs/Targets/Plan); fresh namespace ArcIntFold811 (was ArcInt795); proofs unchanged apart from names.

/-!
unit. `ArcsFold.ArcsMJ.ArcIntAssembly := BlSup → ArcIntTail → ArcIntMain → ArcInt` (the paper line 1066).
The full double integral is the sum of the tail part and the central-rectangle part (exact complements),
each integrable on `ℝ × ℝ`, so the iterated integral splits by `integral_prod` and `integral_add`.
j = ⌊2(A + 2Bd + 2C + 4)⌋₊ + 5 is chosen before Cflat0 = max(Cflat0_tail, Cflat0_main).
-/

namespace ArcIntFold811

open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV ArcsFold.ArcsMJ Complex MeasureTheory

/-- Iterated integral of an integrable function on `ℝ × ℝ` equals the integral on the product. -/
theorem iter_eq_prod (f : ℝ → ℝ → ℂ) (hf : Integrable (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ s : ℝ, ∫ t : ℝ, f s t) = ∫ p : ℝ × ℝ, f p.1 p.2 :=
  (integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hf).symm

/-- The choice of `j`. -/
theorem exists_j (A Bd C : ℝ) : ∃ j : ℕ, 4 < (j : ℝ) ∧ A + 2 * Bd + 2 * C + 4 < (j : ℝ) / 2 := by
  refine ⟨⌊2 * (A + 2 * Bd + 2 * C + 4)⌋₊ + 5, ?_, ?_⟩
  · push_cast
    have := Nat.cast_nonneg (α := ℝ) ⌊2 * (A + 2 * Bd + 2 * C + 4)⌋₊
    linarith
  · push_cast
    have h := Nat.lt_floor_add_one (2 * (A + 2 * Bd + 2 * C + 4))
    linarith

theorem arcIntAssembly : ArcsFold.ArcsMJ.ArcIntAssembly := by
  intro hBlSup hTail hMain hMv hL2B
  intro K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1 hθ0 hθ1 hBq hBd hC hA hcY hcX hv0
  obtain ⟨j, hj4, hjA⟩ := exists_j A Bd C
  obtain ⟨Cf1, hT⟩ := hTail hBlSup hMv K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1
    hθ0 hθ1 hBq hBd hC hA hcY hcX hv0 j hj4 hjA
  obtain ⟨Cf2, hM⟩ := hMain hL2B K0 hK0 c κ θ Bq Bd C A cY cX v0 η0 hη0 hsupp hc hκ0 hκ1
    hθ0 hθ1 hBq hBd hC hA hcY hcX hv0 j
  refine ⟨j, max Cf1 Cf2, ?_⟩
  intro Cflat hCflat
  obtain ⟨K1, x1, h1⟩ := hT Cflat (le_of_max_le_left hCflat)
  obtain ⟨K2, x2, h2⟩ := hM Cflat (le_of_max_le_right hCflat)
  refine ⟨K1 + K2, max x1 x2, ?_⟩
  intro x hx X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2 α1 β1 α2 β2 F
    hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2 hβ1 hβ1' hβ2 hβ2'
    hF hFb
  have t1 := h1 x (le_of_max_le_left hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2
    α1 β1 α2 β2 F hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2
    hβ1 hβ1' hβ2 hβ2' hF hFb
  have t2 := h2 x (le_of_max_le_right hx) X hX k M N μ1 μ2 CF q s1 s2 χm1 χk1 χm2 χk2 ρ1 ρ2
    α1 β1 α2 β2 F hB hw hv hq1 hq2 hs1 hs1' hs2 hs2' hMx hNx hMN hμ1 hμ2 hρ1 hρ2 hα1 hα2
    hβ1 hβ1' hβ2 hβ2' hF hFb
  dsimp only at t1 t2
  obtain ⟨hInt, hIntT, hBT⟩ := t1
  obtain ⟨hIntM, hBM⟩ := t2
  set H : ℝ → ℝ → ℂ := fun s t => F (t / (M * N)) s *
    Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
    Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
    ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I)) with hHdef
  set R : ℝ := Real.log x ^ (Bd + 1) with hRdef
  set G1 : ℝ → ℝ → ℂ := fun s t => if R < |s| ∨ M * N * R < |t| then H s t else 0 with hG1
  set G2 : ℝ → ℝ → ℂ := fun s t => if |s| ≤ R ∧ |t| ≤ M * N * R then H s t else 0 with hG2
  have hsplit : ∀ s t : ℝ, H s t = G1 s t + G2 s t := by
    intro s t
    simp only [hG1, hG2]
    by_cases h : R < |s| ∨ M * N * R < |t|
    · have h' : ¬ (|s| ≤ R ∧ |t| ≤ M * N * R) := by
        rintro ⟨ha, hb⟩
        rcases h with h | h <;> linarith
      rw [if_pos h, if_neg h']
      ring
    · have h' : |s| ≤ R ∧ |t| ≤ M * N * R := by
        push_neg at h
        exact h
      rw [if_neg h, if_pos h']
      ring
  have hG1i : Integrable (fun p : ℝ × ℝ => G1 p.1 p.2) := hIntT
  have hG2i : Integrable (fun p : ℝ × ℝ => G2 p.1 p.2) := hIntM
  have key : (∫ s : ℝ, ∫ t : ℝ, H s t) =
      (∫ s : ℝ, ∫ t : ℝ, G1 s t) + ∫ s : ℝ, ∫ t : ℝ, G2 s t := by
    rw [iter_eq_prod H hInt, iter_eq_prod G1 hG1i, iter_eq_prod G2 hG2i,
      ← integral_add hG1i hG2i]
    congr 1
    funext p
    exact hsplit p.1 p.2
  show ‖∫ s : ℝ, ∫ t : ℝ, H s t‖ ≤ (K1 + K2) * CF * Real.log x ^ (-A) /
      Real.sqrt ((s1 : ℝ) * (s2 : ℝ))
  rw [key]
  calc ‖(∫ s : ℝ, ∫ t : ℝ, G1 s t) + ∫ s : ℝ, ∫ t : ℝ, G2 s t‖
      ≤ ‖∫ s : ℝ, ∫ t : ℝ, G1 s t‖ + ‖∫ s : ℝ, ∫ t : ℝ, G2 s t‖ := norm_add_le _ _
    _ ≤ K1 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) +
        K2 * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := add_le_add hBT hBM
    _ = (K1 + K2) * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ)) := by ring

end ArcIntFold811

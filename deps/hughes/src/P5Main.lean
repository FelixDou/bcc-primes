import CleanPieces
import P5Bound
import P5Entry

/-!
# P5, the block reduction: proof of `Clean.BlockRed` (node n28)

`T^enl = T_{-1} + T_0 + T_1`, `T_δ` the entries with `jcl t = jcl s + δ` (`jcl_close`). Each `T_δ` is
block diagonal for the classes `f s = (jcl s, lcl s)`, `g t = (jcl t - δ, lcl t)` (`block_bound`); a class
with a good row state `s_*` lies in the strip of `z_*` (`strip`), so `Box.B1` (second conjunct, `Ct T0`)
gives `B, A, A', ε`, and the block is the compression `σ u(s) u(t) E_0(ι s, ι t)` (`entry_eq`,
`compress_bound`), with `σ (η_m²/Y) M ≤ η_m² v_0^{-K} M`.
-/

namespace P5

open Reg Count Matrix

/-- The part of `T^enl` with `jcl t = jcl s + δ`. -/
noncomputable def Tdel (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (δ : ℤ) : Matrix (Clean.Above (Dirty.setup X) H) (Clean.Above (Dirty.setup X) H) ℂ :=
  fun s t => if jcl X k T0 H t = jcl X k T0 H s + δ then Clean.Tenl X k H s t else 0

theorem boxR_mem (A A' : ℝ) (v : Vec) (h1 : |(v.1 : ℝ)| ≤ A) (h2 : |(v.2 : ℝ)| ≤ A') :
    v ∈ Clean.boxR A A' := by
  unfold Clean.boxR
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : -v.1 ≤ ⌊A⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · exact Int.le_floor.2 (by linarith)
  · have : -v.2 ≤ ⌊A'⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · exact Int.le_floor.2 (by linarith)

theorem class_bound (hB1 : Box.B1) (X : Dirty.Data) (k : Dirty.Kern) (v0 ηm T0 M : ℝ)
    (H : Finset (Dirty.setup X).S) [Fintype (Clean.Above (Dirty.setup X) H)]
    [DecidableEq (ℤ × ((q : (Dirty.setup X).S) → Option (ZMod q.2.1)))]
    (hBand : Dirty.BandHyp X) (hv0 : 0 < v0) (hVb : ∀ i, v0 ≤ Dirty.Vb X i)
    (hη : ∀ x, |k.η x| ≤ ηm) (hηs : ∀ x, (x < 1 ∨ 4 < x) → k.η x = 0)
    (hY : 1 ≤ k.Y) (hM : 0 ≤ M)
    (hShared : Clean.IsShared (Dirty.setup X) H)
    (hE0 : ∀ (A A' : ℝ) (ε : ℤ) (W : Finset ℤ), 1 ≤ A → 1 ≤ A' →
      A * A' ≤ Clean.Cb T0 * k.Y → A ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) →
      A' ≤ Clean.Cb T0 * k.Y ^ (0.8 : ℝ) → (ε = 1 ∨ ε = -1) → IsBound (Clean.E0 k A A' ε W) M)
    (hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0)
    (δ : ℤ) (hδ : -1 ≤ δ ∧ δ ≤ 1)
    (c : ℤ × ((q : (Dirty.setup X).S) → Option (ZMod q.2.1)))
    (x : Clean.Above (Dirty.setup X) H → ℂ)
    (hx : ∀ t, (jcl X k T0 H t - δ, lcl X H t) ≠ c → x t = 0) :
    ∑ s ∈ Finset.univ.filter (fun s => (jcl X k T0 H s, lcl X H s) = c),
      ‖(Tdel X k T0 H δ *ᵥ x) s‖ ^ 2 ≤ (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 * normSq x := by
  classical
  have hYpos : 0 < k.Y := by linarith
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hd0 : 0 < k.d0 := by linarith [hD.1, hD.2]
  have hDpos : (0 : ℝ) < (Clean.prodS X H : ℝ) := by exact_mod_cast prodS_pos X H
  by_cases hex : ∃ s0 : Clean.Above (Dirty.setup X) H,
      (jcl X k T0 H s0, lcl X H s0) = c ∧ Dirty.Good X k s0.1
  swap
  · have hz : ∀ s ∈ Finset.univ.filter (fun s => (jcl X k T0 H s, lcl X H s) = c),
        ‖(Tdel X k T0 H δ *ᵥ x) s‖ ^ 2 = 0 := by
      intro s hs
      have hfs := (Finset.mem_filter.1 hs).2
      have h0 : (Tdel X k T0 H δ *ᵥ x) s = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero (fun t _ => ?_)
        have : Tdel X k T0 H δ s t = 0 := by
          unfold Tdel
          split_ifs
          · by_contra hne
            exact hex ⟨s, hfs, (tenl_ne_zero X k H s t hne).1⟩
          · rfl
        rw [this, zero_mul]
      rw [h0, norm_zero]
      ring
    rw [Finset.sum_eq_zero hz]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg x)
  obtain ⟨s0, hs0c, hs0g⟩ := hex
  obtain ⟨-, hBox⟩ := hB1.2 X k s0.1 (Clean.Ct T0) (Clean.prodS X H) hY (Ct_nonneg T0)
    (prodS_pos X H) hs0g.1 (omission X H hShared s0.1 s0.2) hD.1 hD.2
  obtain ⟨B, A, A', ε, hε, -, hA1, hA'1, hAA', hA8, hA'8, hcover, hdet⟩ := hBox
  let W : Finset ℤ := Finset.univ.image
    (fun s : Clean.Above (Dirty.setup X) H => ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ))
  have hE : IsBound (Clean.E0 k A A' ε W) M := hE0 A A' ε W hA1 hA'1 hAA' hA8 hA'8 hε
  have hbW : ∀ s : Clean.Above (Dirty.setup X) H,
      ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ) ∈ W :=
    fun s => Finset.mem_image_of_mem _ (Finset.mem_univ s)
  have hjs0 : jcl X k T0 H s0 = c.1 := congrArg Prod.fst hs0c
  have hls0 : lcl X H s0 = c.2 := congrArg Prod.snd hs0c
  have hstripR : ∀ s : Clean.Above (Dirty.setup X) H, (jcl X k T0 H s, lcl X H s) = c →
      Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos s.1).1 := by
    intro s hs
    have hj : jcl X k T0 H s = c.1 := congrArg Prod.fst hs
    have hl : lcl X H s = c.2 := congrArg Prod.snd hs
    exact strip X k T0 H hBand hY hD s0 s (hls0.trans hl.symm) (by omega) (by omega)
  have hstripC : ∀ t : Clean.Above (Dirty.setup X) H, (jcl X k T0 H t - δ, lcl X H t) = c →
      Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos t.1).1 := by
    intro t ht
    have hj : jcl X k T0 H t - δ = c.1 := congrArg Prod.fst ht
    have hl : lcl X H t = c.2 := congrArg Prod.snd ht
    exact strip X k T0 H hBand hY hD s0 t (hls0.trans hl.symm) (by omega) (by omega)
  have hcov : ∀ s : Clean.Above (Dirty.setup X) H,
      Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos s.1).1 →
      ∃ κ : Vec, (pos s.1).1 = Box.act B κ ∧ |(κ.1 : ℝ)| ≤ A ∧ |(κ.2 : ℝ)| ≤ A' :=
    fun s h => hcover _ h
  choose κ hκ using hcov
  let R := {s : Clean.Above (Dirty.setup X) H // (jcl X k T0 H s, lcl X H s) = c}
  let C := {t : Clean.Above (Dirty.setup X) H // (jcl X k T0 H t - δ, lcl X H t) = c}
  let φr : R → Clean.boxR A A' × W := fun r =>
    (⟨κ r.1 (hstripR r.1 r.2), boxR_mem A A' _ (hκ _ _).2.1 (hκ _ _).2.2⟩, ⟨_, hbW r.1⟩)
  let φc : C → Clean.boxR A A' × W := fun r =>
    (⟨κ r.1 (hstripC r.1 r.2), boxR_mem A A' _ (hκ _ _).2.1 (hκ _ _).2.2⟩, ⟨_, hbW r.1⟩)
  have hφr : Function.Injective φr := by
    intro r1 r2 h
    have h1 : κ r1.1 (hstripR r1.1 r1.2) = κ r2.1 (hstripR r2.1 r2.2) :=
      congrArg (fun p => p.1.1) h
    have h2 : ((Clean.prodS X (grp r1.1.1 \ H) : ℕ) : ℤ) =
        ((Clean.prodS X (grp r2.1.1 \ H) : ℕ) : ℤ) := congrArg (fun p => p.2.1) h
    apply Subtype.ext
    apply above_ext X hBand H
    · apply Subtype.ext
      rw [(hκ r1.1 (hstripR r1.1 r1.2)).1, (hκ r2.1 (hstripR r2.1 r2.2)).1, h1]
    · exact_mod_cast h2
  have hφc : Function.Injective φc := by
    intro r1 r2 h
    have h1 : κ r1.1 (hstripC r1.1 r1.2) = κ r2.1 (hstripC r2.1 r2.2) :=
      congrArg (fun p => p.1.1) h
    have h2 : ((Clean.prodS X (grp r1.1.1 \ H) : ℕ) : ℤ) =
        ((Clean.prodS X (grp r2.1.1 \ H) : ℕ) : ℤ) := congrArg (fun p => p.2.1) h
    apply Subtype.ext
    apply above_ext X hBand H
    · apply Subtype.ext
      rw [(hκ r1.1 (hstripC r1.1 r1.2)).1, (hκ r2.1 (hstripC r2.1 r2.2)).1, h1]
    · exact_mod_cast h2
  have hent : ∀ (r : R) (t : C), Tdel X k T0 H δ r.1 t.1 =
      ((k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y : ℝ) : ℂ) *
        uvec X k H r.1 * uvec X k H t.1 * Clean.E0 k A A' ε W (φr r) (φc t) := by
    intro r t
    have hj : jcl X k T0 H t.1 = jcl X k T0 H r.1 + δ := by
      have e1 : jcl X k T0 H r.1 = c.1 := congrArg Prod.fst r.2
      have e2 : jcl X k T0 H t.1 - δ = c.1 := congrArg Prod.fst t.2
      omega
    unfold Tdel
    rw [if_pos hj]
    exact entry_eq X k H hD hYpos.ne' B ε hdet r.1 t.1 _ _ (hκ _ _).1 (hκ _ _).1 A A' W _ _
      rfl rfl rfl rfl
  have hrow : ∀ r : R, (Tdel X k T0 H δ *ᵥ x) r.1 = ∑ t : C, Tdel X k T0 H δ r.1 t.1 * x t.1 := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_of_ne (p := fun t => (jcl X k T0 H t - δ, lcl X H t) = c)
      (fun t _ hne => by
        by_contra hc
        exact hne (by rw [hx t hc, mul_zero]))]
    exact Finset.sum_subtype _ (fun t => by simp) _
  have hCx : ∑ t : C, ‖x t.1‖ ^ 2 ≤ normSq x := by
    rw [← Finset.sum_subtype (Finset.univ.filter
      (fun t => (jcl X k T0 H t - δ, lcl X H t) = c)) (fun t => by simp) (fun t => ‖x t‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg _)
  have hV0 : 0 ≤ ∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.2 (hv0.le.trans (hVb i)))
  have hV1 : ∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ ≤ (v0⁻¹) ^ X.K := by
    calc ∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ ≤ ∏ _i : Fin X.K, v0⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ => inv_nonneg.2 (hv0.le.trans (hVb i)))
            (fun i _ => inv_anti₀ hv0 (hVb i))
      _ = (v0⁻¹) ^ X.K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : k.d0 / (Clean.prodS X H : ℝ) ≤ 1 := (div_le_one hDpos).2 hD.1
  have h2 : 0 ≤ k.d0 / (Clean.prodS X H : ℝ) := div_nonneg hd0.le hDpos.le
  have hsa0 : 0 ≤ k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
      (ηm ^ 2 / k.Y) * M :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2 hV0) hYpos.le)
      (div_nonneg (sq_nonneg _) hYpos.le)) hM
  have hsa : k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
      (ηm ^ 2 / k.Y) * M ≤ ηm ^ 2 * (v0⁻¹) ^ X.K * M := by
    have e : k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
        (ηm ^ 2 / k.Y) * M =
        k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * (ηm ^ 2 * M) := by
      field_simp
    rw [e]
    have h3 : 0 ≤ ηm ^ 2 * M := mul_nonneg (sq_nonneg _) hM
    calc k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * (ηm ^ 2 * M)
        ≤ 1 * (v0⁻¹) ^ X.K * (ηm ^ 2 * M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 hV1 hV0 zero_le_one) h3
      _ = ηm ^ 2 * (v0⁻¹) ^ X.K * M := by ring
  calc ∑ s ∈ Finset.univ.filter (fun s => (jcl X k T0 H s, lcl X H s) = c),
        ‖(Tdel X k T0 H δ *ᵥ x) s‖ ^ 2
      = ∑ r : R, ‖(Tdel X k T0 H δ *ᵥ x) r.1‖ ^ 2 :=
        Finset.sum_subtype _ (fun s => by simp) _
    _ = ∑ r : R, ‖∑ t : C,
          ((k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y : ℝ) : ℂ) *
            uvec X k H r.1 * uvec X k H t.1 * Clean.E0 k A A' ε W (φr r) (φc t) * x t.1‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hrow r]
        congr 2
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [hent r t]
    _ ≤ (k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y) ^ 2 *
          (ηm ^ 2 / k.Y) ^ 2 * M ^ 2 * ∑ t : C, ‖x t.1‖ ^ 2 :=
        compress_bound _ M hE φr hφr φc hφc (fun r => uvec X k H r.1) (fun t => uvec X k H t.1)
          (ηm ^ 2 / k.Y) _ (div_nonneg (sq_nonneg _) hYpos.le)
          (fun r => uvec_bound X k H ηm hη hηs hY r.1)
          (fun t => uvec_bound X k H ηm hη hηs hY t.1) (fun t => x t.1)
    _ ≤ (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 * normSq x := by
        refine mul_le_mul ?_ hCx (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
        have hp := pow_le_pow_left₀ hsa0 hsa 2
        calc (k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y) ^ 2 *
              (ηm ^ 2 / k.Y) ^ 2 * M ^ 2
            = (k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y *
              (ηm ^ 2 / k.Y) * M) ^ 2 := by ring
          _ ≤ (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 := hp

/-- **P5, `Clean.BlockRed`.** -/
theorem blockRed : Clean.BlockRed := by
  intro hB1 X k v0 ηm T0 M H hBand hv0 hVb hη hηs hψ hY hM hShared hE0
  classical
  have hηm : 0 ≤ ηm := (abs_nonneg _).trans (hη 0)
  have hβ0 : 0 ≤ ηm ^ 2 * (v0⁻¹) ^ X.K * M := by positivity
  have hgoal : 3 * ηm ^ 2 * (v0⁻¹) ^ X.K * M = 3 * (ηm ^ 2 * (v0⁻¹) ^ X.K * M) := by ring
  rw [hgoal]
  by_cases hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0
  swap
  · have h0 : Clean.Tenl X k H = 0 := by
      ext s t
      by_contra hne
      exact hD (tenl_ne_zero X k H s t hne).2.1
    rw [h0]
    refine ⟨by positivity, fun x => ?_⟩
    have e : normSq ((0 : Matrix (Clean.Above (Dirty.setup X) H)
        (Clean.Above (Dirty.setup X) H) ℂ) *ᵥ x) = 0 := by
      simp [normSq]
    rw [e]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg x)
  have hsplit : Clean.Tenl X k H = Tdel X k T0 H (-1) + Tdel X k T0 H 0 + Tdel X k T0 H 1 := by
    ext s t
    simp only [Matrix.add_apply, Tdel]
    by_cases hne : Clean.Tenl X k H s t = 0
    · simp [hne]
    · have hc := jcl_close X k T0 H hψ hY s t hne
      by_cases e1 : jcl X k T0 H t = jcl X k T0 H s + -1
      · have e2 : ¬ jcl X k T0 H t = jcl X k T0 H s + 0 := by omega
        have e3 : ¬ jcl X k T0 H t = jcl X k T0 H s + 1 := by omega
        rw [if_pos e1, if_neg e2, if_neg e3]
        ring
      · by_cases e2 : jcl X k T0 H t = jcl X k T0 H s + 0
        · have e3 : ¬ jcl X k T0 H t = jcl X k T0 H s + 1 := by omega
          rw [if_neg e1, if_pos e2, if_neg e3]
          ring
        · have e3 : jcl X k T0 H t = jcl X k T0 H s + 1 := by omega
          rw [if_neg e1, if_neg e2, if_pos e3]
          ring
  rw [hsplit]
  have hδb : ∀ δ : ℤ, -1 ≤ δ ∧ δ ≤ 1 → ∀ x, normSq (Tdel X k T0 H δ *ᵥ x) ≤
      (ηm ^ 2 * (v0⁻¹) ^ X.K * M) ^ 2 * normSq x := by
    intro δ hδ
    apply block_bound (Tdel X k T0 H δ) (fun s => (jcl X k T0 H s, lcl X H s))
      (fun t => (jcl X k T0 H t - δ, lcl X H t)) _ (sq_nonneg _)
    · intro s t hst
      unfold Tdel at hst
      split_ifs at hst with hj
      · have hl := lcl_eq_of_dvd X H s t (tenl_ne_zero X k H s t hst).2.2.1
        simp only [Prod.mk.injEq]
        exact ⟨by omega, hl⟩
      · exact absurd rfl hst
    · intro c x hx
      exact class_bound hB1 X k v0 ηm T0 M H hBand hv0 hVb hη hηs hY hM hShared hE0 hD δ hδ c x hx
  exact isBound_add3 _ _ _ _ hβ0 (hδb (-1) (by norm_num)) (hδb 0 (by norm_num))
    (hδb 1 (by norm_num))

end P5

import APReduction839

namespace ArcPointGate839.Root
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory ArcPointGate839.Reduction

/-- The complete quantitative ArcPoint assembly conditional on the named finite reconstruction.
Reconstruction is a visible hypothesis, discharged in APReconstruct839. -/
theorem arcPoint_from_reconstruction (hr : Reconstruction) (hp : ArcParam)
    (hsplit : S0Split) (had : AdmConj) (has : AdmSupport) (hks : KernelSum)
    (hf : ArcIntFit) (hi : ArcIntBody) : ArcPointBody := by
  classical
  intro K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη hηs hψ hψc
    hc hκ hθ hκθ hA0 hC hE hcY hcθ hcX hv0
  obtain ⟨j, Cflat0, hflat, hAC⟩ := ArcPointGate839.Analytic.analytic_inputs hi hf had
    K0 hK0 c κ θ A0 C E cY cθ ηm cX v0 η0 ψ hη hηs hψ hψc hc hκ hθ hκθ hA0 hC hE hcY hcX hv0
  refine ⟨Cflat0, hflat, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨K, CF, xI, hK, hCF, hxI, hA⟩ := hAC Cflat hCf ν hν
  obtain ⟨xS, hxS, hS⟩ := ArcPointGate839.Threshold.thresholds A0 κ (by linarith) ν
  refine ⟨K * CF, max xI xS, mul_pos hK hCF, hxI.trans (le_max_left _ _), ?_⟩
  intro x hx X hX k M N ξ α β hRoot hηeq hV hM hN hMN hξ hα hβs hβB
  have hxi : xI ≤ x := (le_max_left _ _).trans hx
  have hxs : xS ≤ x := (le_max_right _ _).trans hx
  have hL : 2 ≤ Real.log x := (hS x hxs).1
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le (hxS.trans hxs)
  have hMp : 0 < M := (Real.rpow_pos_of_pos hxpos (1/6 : ℝ)).trans_le hM
  have hNp : 0 < N := (Real.rpow_pos_of_pos hxpos (1/6 : ℝ)).trans_le hN
  have hY : 0 < k.Y := lt_of_lt_of_le zero_lt_one hRoot.1.2.2.2.2.1
  have hψeq : k.ψ1 = ψ := hRoot.2.2.2.2.2.2
  change ∀ θ0 ∈ ArcsFold.Engine.M1nu (Real.log x) A0 k.Y ν,
    ‖G X k.Y M N k.η k.ψ1 ν ξ α β θ0‖ ≤
      (K * CF) * (k.Y ^ 2 * M * N) * Real.log x ^ (-(E + 3 * A0))
  rw [hηeq, hψeq]
  intro θ0 hθ0
  obtain ⟨kk, h, n, q, h', lam, hkk, hkkbd, hgcd, hdelta, hqeq, hq, hqbd,
    hθeq, hlam, hlam2, hμ, hphase⟩ := hp (Real.log x) A0 k.Y ν
      (by linarith) (by linarith) hY hν θ0 hθ0
  have hscale := ArcPointGate839.Threshold.arc_scales (Real.log x) A0 Cflat ν q lam
    hL (hS x hxs).2.1 (hflat.trans hCf) hqbd hlam2 hμ
  have hβ : ∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N :=
    fun n hn => ⟨(hβs n hn).1, (hβs n hn).2.1⟩
  have htuple : ∀ a : Tup X, Nat.Coprime (aval a) q := by
    intro a
    apply ArcPointGate839.Units.tuple_coprime X q hq
    intro i p hp
    exact_mod_cast ArcPointGate839.Threshold.band_prime_above_q K0 hK0 c κ Cflat cY
      (Real.log x) X hX k hRoot.1 (by linarith) q hscale.2.2.2.2 i p hp
  have hβunit : ∀ n : ℤ, β n ≠ 0 → 0 ≤ n ∧ Nat.Coprime n.toNat q := by
    intro n hn
    have hn0 : 0 ≤ n := by
      have hreal : (0 : ℝ) ≤ n := (hNp.trans (hβ n hn).1).le
      exact_mod_cast hreal
    refine ⟨hn0, ArcPointGate839.Units.sifted_coprime q hq _
      (hscale.1.trans (hS x hxs).2.2) n hn0 ?_⟩
    exact (hβs n hn).2.2
  obtain ⟨S, coeff, hcard, hcoeff, hG⟩ := hr X k.Y M N η0 ψ ν lam θ0 q h' ξ α β
    hY hMp hNp hν hq hθeq htuple hβunit
  obtain ⟨F, hFc, hFd, hFi, hFinv, hIb⟩ := hA x hxi X hX k M N lam q ξ α β hRoot hV
    hM hN hMN hq hqbd hlam2 hμ hξ hα hβ hβB
  let D := ArcPointGate839.Split.parts q ⌊2 * M⌋₊
  let Z : ℕ → ℕ → (Fin 6 → DirichletCharacter ℂ q) → ℂ :=
    fun d d' χ => ∫ s : ℝ, ∫ t : ℝ, H X k.Y M N η0 ν lam q d d' χ ξ α β F s t
  have hvpos : ∀ i : Fin X.K, 0 < Vb X i := fun i => hv0.trans_le (hV i)
  have hsq : ∀ a : Tup X, Squarefree (aval a) := fun a =>
    ArcPointGate839.Units.tuple_squarefree K0 hK0 c κ Cflat cY (Real.log x) X hX k
      hRoot.1 hc (by linarith [hflat, hCf]) (by linarith) a
  have hpart (d : ℕ) (hd : d ∈ D) : 1 ≤ d ∧ ∀ p ∈ d.primeFactors, p ∣ q :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩
  have hker (d : ℕ) (hd : d ∈ D) (d' : ℕ) (hd' : d' ∈ D)
      (χ : Fin 6 → DirichletCharacter ℂ q) :
      sixTerm X k.Y M N η0 ψ ν lam q d d' χ ξ α β =
        ((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((k.Y*M*N : ℝ) : ℂ)^2 *
          ((M*N : ℝ) : ℂ)⁻¹ * Z d d' χ :=
    (sixTerm_kernel hks X k.Y M N η0 ψ ν lam q d d' χ ξ α β F hY hMp hNp hν hq
      (hpart d hd).1 (hpart d hd).2 (hpart d' hd').1 (hpart d' hd').2
      hvpos hsq hηs (has x κ M α hα).1 hβ hFi hFinv).2.2.2
  have hsum : (∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d',
      coeff d d' χ * sixTerm X k.Y M N η0 ψ ν lam q d d' χ ξ α β) =
      (((∏ i : Fin X.K, Vb X i : ℝ) : ℂ)^2 * ((k.Y*M*N : ℝ) : ℂ)^2 *
        ((M*N : ℝ) : ℂ)⁻¹) * ∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d', coeff d d' χ * Z d d' χ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d' hd'
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [hker d hd d' hd' χ]
    ring
  have hg : G X k.Y M N η0 ψ ν ξ α β θ0 = ((k.Y^2*M*N : ℝ) : ℂ) *
      ∑ d ∈ D, ∑ d' ∈ D, ∑ χ ∈ S d d', coeff d d' χ * Z d d' χ := by
    rw [hG, hsum, ← mul_assoc,
      ArcPointGate839.Normalize.prefactor_cancel (fun i : Fin X.K => Vb X i) k.Y M N hvpos hMp.ne' hNp.ne']
  apply ArcPointGate839.Normalize.assembled_bound q D D S coeff Z (Real.log x) A0 E k.Y M N K CF
    (G X k.Y M N η0 ψ ν ξ α β θ0) (by linarith) hMp.le hNp.le hK.le hCF.le hscale.1
    (ArcPointGate839.Sum.finite_mass hsplit q ⌊2*M⌋₊ hq) (ArcPointGate839.Sum.finite_mass hsplit q ⌊2*M⌋₊ hq)
    (fun d _ d' _ => hcard d d') (fun d _ d' _ χ hχ => hcoeff d d' χ hχ) ?_ hg
  intro d hd d' hd' χ _
  exact hIb d d' (χ 0) (χ 1) (χ 2) (χ 3) (χ 4) (χ 5)
    (hpart d hd).1 (hpart d hd).2 (hpart d' hd').1 (hpart d' hd').2

end ArcPointGate839.Root

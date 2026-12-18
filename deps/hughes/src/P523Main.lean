import RootParam479
import P523Lem

/-!
unit: proof of the frozen `RootDecomp479.Param` (node n76), assembled from the lemmas of
`P523Lem` and the envelopes `P516.mass_le`, `P516.slab_le` (checkpoint n151).

Constants (all fixed before `L`): `lam = log(1/v0+1)`, `μ = log(4 Cpos+1)`, `h = log(2ηm²ψm+1)`,
`cT = μ+1+K0+cθ`, `c2 = 2cT+2K0(K0+1)`, `cM = 2K0(lam+1)+5c2+4(K0 lam+h)`, `cN = 1+cθ+6K0`,
`Bst = 30(K0+1)(256|ν|+1)+4`, `cB = log Bst+1+2cN`, `E = 40K0+2cT+cB`,
`Cs = 4C0+48064|ν|+34603008|ν|²+15`, `Ctot = cM+Cs+E`, `ε = (1-2θ-3κ)/2`, `D = Ctot(1+1/ε)`,
`L0 = max 1 ((36000 D)^(1/ε))`.
With `a = L^κ`, `b = L^θ`, `r = L^(θ+2κ)`, `ℓ = log L`, `g = a b (1+ℓ)`, `Q = r a b (1+ℓ)`:
`massExpl ≤ exp (cM Q)`, `slabErr ≤ exp (-L/3600) exp ((Cs+E) Q)`, `Ctot Q ≤ L/36000`,
so the product is at most `exp (-L/3600 + L/36000) = exp (-L/4000)`.
-/

namespace P523

open RootDecomp479 P516

theorem param : RootDecomp479.Param := by
  intro ν K0 κ θ cθ ηm ψm Cpos C0 v0 hK0 hκ hθ hp hcθ hηm hψm hCpos hC0 hv0
  have hK1 : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have hK : (0 : ℝ) ≤ (K0 : ℝ) := by linarith
  have hn0 : 0 ≤ |(ν : ℝ)| := abs_nonneg _
  have hvi : 0 ≤ v0⁻¹ := inv_nonneg.mpr hv0.le
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = (1 - (2 * θ + 3 * κ)) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨lam, hlamdef⟩ : ∃ x : ℝ, x = Real.log (v0⁻¹ + 1) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlamdef]; exact Real.log_nonneg (by linarith)
  have hlam : v0⁻¹ ≤ Real.exp lam := by rw [hlamdef]; exact le_exp_log_add_one hvi
  obtain ⟨μ, hμdef⟩ : ∃ x : ℝ, x = Real.log (4 * Cpos + 1) := ⟨_, rfl⟩
  have hq0 : 0 ≤ 2 * ηm ^ 2 * ψm := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hψm
  obtain ⟨h, hhdef⟩ : ∃ x : ℝ, x = Real.log (2 * ηm ^ 2 * ψm + 1) := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hhdef]; exact Real.log_nonneg (by linarith)
  have hh : 2 * ηm ^ 2 * ψm ≤ Real.exp h := by rw [hhdef]; exact le_exp_log_add_one hq0
  have hμ0 : 0 ≤ μ := by rw [hμdef]; exact Real.log_nonneg (by linarith)
  obtain ⟨cT, hcTdef⟩ : ∃ x : ℝ, x = μ + 1 + (K0 : ℝ) + cθ := ⟨_, rfl⟩
  have hcT0 : 0 ≤ cT := by rw [hcTdef]; linarith
  obtain ⟨c2, hc2def⟩ : ∃ x : ℝ, x = 2 * cT + 2 * (K0 : ℝ) * ((K0 : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨cM, hcMdef⟩ : ∃ x : ℝ,
      x = 2 * (K0 : ℝ) * (lam + 1) + 5 * c2 + 4 * ((K0 : ℝ) * lam + h) := ⟨_, rfl⟩
  have hc20 : 0 ≤ c2 := by
    rw [hc2def]
    have := mul_nonneg hK (by linarith : (0 : ℝ) ≤ (K0 : ℝ) + 1)
    linarith
  have hcM0 : 0 ≤ cM := by
    rw [hcMdef]
    have h1 := mul_nonneg hK hlam0
    have h2 := mul_nonneg hK (by linarith : (0 : ℝ) ≤ lam + 1)
    linarith
  obtain ⟨cN, hcNdef⟩ : ∃ x : ℝ, x = 1 + cθ + 6 * (K0 : ℝ) := ⟨_, rfl⟩
  have hcN0 : 0 ≤ cN := by rw [hcNdef]; linarith
  obtain ⟨Bst, hBstdef⟩ : ∃ x : ℝ,
      x = 30 * ((K0 : ℝ) + 1) * (256 * |(ν : ℝ)| + 1) + 4 := ⟨_, rfl⟩
  have hBst1 : 1 ≤ Bst := by
    rw [hBstdef]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (K0 : ℝ) + 1)
      (by linarith : (0 : ℝ) ≤ 256 * |(ν : ℝ)| + 1)
    linarith
  obtain ⟨cB, hcBdef⟩ : ∃ x : ℝ, x = Real.log Bst + 1 + 2 * cN := ⟨_, rfl⟩
  have hcB0 : 0 ≤ cB := by rw [hcBdef]; linarith [Real.log_nonneg hBst1]
  obtain ⟨E, hEdef⟩ : ∃ x : ℝ, x = 40 * (K0 : ℝ) + 2 * cT + cB := ⟨_, rfl⟩
  obtain ⟨Cs, hCsdef⟩ : ∃ x : ℝ,
      x = 4 * C0 + 48064 * |(ν : ℝ)| + 34603008 * |(ν : ℝ)| ^ 2 + 15 := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; linarith [sq_nonneg |(ν : ℝ)|]
  have hE0 : 0 ≤ E := by rw [hEdef]; linarith
  obtain ⟨Ctot, hCtotdef⟩ : ∃ x : ℝ, x = cM + Cs + E := ⟨_, rfl⟩
  have hCtot0 : 0 ≤ Ctot := by rw [hCtotdef]; linarith
  obtain ⟨D, hDdef⟩ : ∃ x : ℝ, x = Ctot * (1 + 1 / ε) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hDdef]; exact mul_nonneg hCtot0 (by have := one_div_pos.mpr hε; linarith)
  refine ⟨max 1 ((36000 * D) ^ (1 / ε)), ?_⟩
  intro L hL J R Y d0 A B hJ hR1 hR hY1 hY hd0l hd0 hA hB
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLD : (36000 * D) ^ (1 / ε) ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  obtain ⟨ha1, hb1, hr1, hΛ_eq, ha_le, hr_le⟩ := powfacts hL1 hκ hθ hp
  have hlogε : Real.log L ≤ L ^ ε / ε := Real.log_le_rpow_div hL0 hε
  have hLexp : L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
  have hℓ0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  set a : ℝ := L ^ κ with hadef
  set b : ℝ := L ^ θ with hbdef
  set r : ℝ := L ^ (θ + 2 * κ) with hrdef
  set ℓ : ℝ := Real.log L with hℓdef
  clear_value a b r ℓ
  obtain ⟨hg1, hgQ, hℓg, habg, hQ1, haQ, hrQ, hrabQ⟩ := qfacts ha1 hb1 hr1 hℓ0
  set g : ℝ := a * b * (1 + ℓ) with hgdef
  set Q : ℝ := r * (a * b) * (1 + ℓ) with hQdef
  clear_value g Q
  have hrg : r * g = Q := by rw [hgdef, hQdef]; ring
  have hQΛ : Q = L ^ (2 * θ + 3 * κ) * (1 + ℓ) := by rw [hQdef, hΛ_eq]
  -- the later variables
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hJ1 : (J : ℝ) + 1 ≤ 2 * a := by linarith only [hJ, ha1]
  have hRr : (R : ℝ) ≤ 2 * r := by linarith only [hR, hr1]
  have h2R1 : 2 * (R : ℝ) + 1 ≤ 5 * r := by linarith only [hR, hr1]
  have hRQ : 2 * (R : ℝ) ≤ 4 * Q := by linarith only [hR, hr1, hrQ]
  have hYpos : 0 < Y := by linarith only [hY1]
  have hd0pos : 0 < d0 := by linarith only [hd0l]
  have hd0a : d0 ≤ Real.exp ((K0 : ℝ) * a * b) := d0_bound K0 J (by linarith only [hb1]) hJ hd0
  have hrL : r ≤ Real.exp ℓ := hr_le.trans_eq hLexp
  -- T = Cpos R d0 Y
  have hT0 : 0 ≤ Cpos * R * d0 * Y :=
    mul_nonneg (mul_nonneg (mul_nonneg hCpos hR0) hd0pos.le) hYpos.le
  have hT2 : 2 * (Cpos * R * d0 * Y) + 1 ≤ Real.exp (cT * g) :=
    T_bound hCpos hRr hd0pos hYpos hK hcθ.le ha1 hb1 hr1 hd0a hY hrL habg hg1 hℓg hμdef hcTdef
  -- massExpl
  have he1 : (J : ℝ) + 1 ≤ Real.exp (1 + ℓ) := e1_bound hJ ha_le hL1 hLexp
  have hkp : (K0 : ℝ) * Real.exp b ≤ Real.exp (((K0 : ℝ) + 1) * b) := kp_bound hK hb1
  have hmass := mass_le K0 J R v0 (Real.exp b) (Cpos * R * d0 * Y) ηm ψm lam h (1 + ℓ) (cT * g)
    (((K0 : ℝ) + 1) * b) hv0 hηm hψm hT0 (Real.exp_pos _).le hlam hh he1 hT2 hkp
  have hmexp := mass_exp hK hJ0 hR0 hlam0 hh0 hℓ0 hcT0 (by linarith only [hg1])
    (by linarith only [hb1]) hJ1 h2R1 hRQ haQ habg hrg hc2def hcMdef
  have hmassQ : massExpl K0 J R v0 (Real.exp b) (Cpos * R * d0 * Y) ηm ψm ≤ Real.exp (cM * Q) :=
    hmass.trans (Real.exp_le_exp.mpr hmexp)
  -- slab parameters
  obtain ⟨hM1, hM2, hMpos, hMz⟩ := M_facts L hL0
  obtain ⟨hAB, hABz⟩ := AB_facts hL0 hA hB
  have hz1 := z_le_one L hL0
  have hS4 := S4_bound K0 J R (by linarith only [hb1]) hJ1 h2R1 hrabQ
  have hs1 := first_bound _ hC0 hL0 hA hB hM2 (by positivity) hS4
  -- the number of boundary slabs
  have hN1 : (1 : ℝ) ≤ ((⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0) : ℕ) : ℝ) := N_one _ hY1
  have hN := N_bound K0 J hY1 hY hcθ.le ha1 hb1 hJ hcNdef
  have hNB0 := nb_bound ν K0 R (⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0)) hN1 h2R1 hr1
  have hNB1 := nb_exp hBst1 (by linarith only [hr1]) hr_le hLexp hN1 hN hcN0 hQ1
    (hℓg.trans hgQ) (habg.trans hgQ) hcBdef
  have hNB : ((nbBound ν K0 R (⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0)) : ℕ) : ℝ) ≤
      Real.exp (cB * Q) := by
    refine hNB0.trans ?_
    rw [← hBstdef]
    exact hNB1
  -- slabErr
  have hTb : Cpos * R * d0 * Y ≤ Real.exp (cT * Q) := by
    have h1 : Cpos * R * d0 * Y ≤ Real.exp (cT * g) := by linarith only [hT2, hT0]
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgQ hcT0))
  have hslab := slab_le C0 A B (Real.exp b ^ ((2 * R + 1) * K0 * (J + 1))) (Cpos * R * d0 * Y)
    ⌈Real.exp (L / 3600)⌉₊ (nbBound ν K0 R (⌈Y⌉₊ * ⌈Real.exp b⌉₊ ^ (K0 * J + 2 * K0))) ν
    (Real.exp (-(L / 3600))) (4 * C0 * Real.exp (-(L / 3600) + 40 * (K0 : ℝ) * Q))
    (Real.exp (cT * Q)) (Real.exp (cB * Q))
    hT0 hTb hAB hMpos hMz hABz hz1 hs1 hNB
  have hfin := slab_final (L := L) hC0 hn0 hK hQ1 hcT0 hcB0 rfl hEdef hCsdef
  have hslabQ := hslab.trans hfin
  -- the product
  have hmass0 := mass_nonneg K0 J R (T := Cpos * R * d0 * Y) (ηm := ηm) hv0 (Real.exp_pos b).le hψm
  have hprod := (mul_le_mul_of_nonneg_left hslabQ hmass0).trans
    (mul_le_mul_of_nonneg_right hmassQ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hthr : Ctot * Q ≤ L / 36000 := threshold hL1 hε hεdef hlogε hQΛ hCtot0 hDdef hD0 hLD
  refine hprod.trans ?_
  calc Real.exp (cM * Q) * (Real.exp (-(L / 3600)) * Real.exp ((Cs + E) * Q))
      = Real.exp (-(L / 3600) + Ctot * Q) := by
        rw [hCtotdef, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-(L / 4000)) := Real.exp_le_exp.mpr (by linarith only [hthr, hL0])

end P523

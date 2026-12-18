import PairTargets
import PairI
import PairH
import PairLoc
import PairPar
import PairRH
import PairComposeTools546

/-!
# Composition proof (the paper lines 1011-1024): P from N, I, H, Loc, Par, RH.
Composition assumes exactly the six frozen plan statements; no leaf proofs are copied.
Hol enters through Loc (`pg lean nLoc --uses nH --uses nHol`).
-/

namespace PairCompose546

open EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

theorem compose (hN : EnginePair.N) (hI : EnginePairPlan.I) (hH : EnginePairPlan.H) (hLoc : EnginePairPlan.Loc) (hPar : EnginePairPlan.Par) (hRH : EnginePairPlan.RH) :
    EnginePair.P := by
  classical
  intro hInp
  obtain ⟨hEH, hZ, hEW, hMAR⟩ := hInp
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hs hcs hψm hT0 hν hc hκ hθ hθκ hE0 hA0 hKE
    hCf hcY hcθ
  obtain ⟨Cpos0, hM⟩ := hMAR ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hs hcs hψm hT0 hν hc hκ hθ
    hθκ hE0 hA0 hKE hCf hcY hcθ
  obtain ⟨x1, hx1⟩ := hM (max Cpos0 2) (le_max_left _ _)
  obtain ⟨Cn, hCn⟩ := hN
  -- the band width of I (a) and the constant of MomentAR
  set W : ℕ := ⌈2 * max T0 0 * |(ν : ℝ)| + 1⌉₊ with hW
  set c0 : ℝ := (MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1 with hc0
  refine ⟨Real.sqrt (2 * (W : ℝ) + 1) * max Cn 1 * c0 * Real.exp 1,
    max x1 (Real.exp (parL0 K0 κ θ cθ)), ?_⟩
  intro x hx X hX k A B S f hRoot hJ hAx hBx hAu hf
  have hexple : Real.exp (parL0 K0 κ θ cθ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hexple
  set L := Real.log x with hL
  have hLge : parL0 K0 κ θ cθ ≤ L := (Real.le_log_iff_exp_le hxpos).2 hexple
  have hL2 : 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLge
  have hLpos : 0 < L := by linarith
  have hxone : 1 ≤ x := by
    calc
      1 ≤ Real.exp L := Real.one_le_exp hLpos.le
      _ = x := Real.exp_log hxpos
  have hAone : 1 ≤ A := (Real.one_le_rpow hxone (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans hAx
  have hBone : 1 ≤ B := (Real.one_le_rpow hxone (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans hBx
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hY : 1 ≤ k.Y := hRoot.1.2.2.2.2.1
  have hYpos : 0 < k.Y := by linarith
  have hc01 : 1 ≤ c0 := by
    have : 0 ≤ (MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) := by positivity
    dsimp only [c0]
    linarith
  have hcn1 : 1 ≤ max Cn 1 := le_max_right _ _
  have hCp : 0 ≤ Real.sqrt (2 * (W : ℝ) + 1) * max Cn 1 * c0 * Real.exp 1 := by positivity
  set R : ℕ := ⌈L ^ (θ + 2 * κ)⌉₊ with hRdef
  have hRreal : 1 ≤ (R : ℝ) := by
    exact (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ L) (by linarith : 0 ≤ θ + 2 * κ)).trans (Nat.le_ceil _)
  have hR1 : 1 ≤ R := by exact_mod_cast hRreal
  have htpos : 0 < 1 / (2 * (R : ℝ)) := by positivity
  have hpowbase : 0 ≤ Real.logb 2 (16 * A) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg (by norm_num))
  -- I (a), (b): AAnu is banded for the interval index, width W
  have hband : ∀ x y : AState X A B, AAnu X k L A0 ν A B x y ≠ 0 →
      |ivl k A (posA x) - ivl k A (posA y)| ≤ (W : ℤ) := by
    intro a b hab
    have hsupp : ∀ u : ℝ, T0 < |u| → k.ψ1 u = 0 := by
      rw [hRoot.2.2.2.2.2.2]
      exact hT0
    have hb := hI.1 X k L A0 ν A B T0 a b hν hApos hYpos hsupp
      (hI.2.1 X k L A0 ν A B a b hab)
    have hbW : ((|ivl k A (posA a) - ivl k A (posA b)| : ℤ) : ℝ) ≤ (W : ℝ) :=
      hb.trans (Nat.le_ceil _)
    exact_mod_cast hbW
  -- the trace term of Loc at M = AAnu is momentA, by definition
  have htr : ((C (setup X) ^ 2 : ℝ) : ℂ) *
      ∑ x, ((AAnu X k L A0 ν A B * (AAnu X k L A0 ν A B)ᴴ) ^ R) x x = momentA X k L A0 ν A B R := rfl
  by_cases hNW : NoOmissionWindow461 X k
  · -- empty window: momentA = 0 (EmptyWindow461), and Loc gives 0
    have hmom0 : momentA X k L A0 ν A B R = 0 := (hEW X k ν A B L A0 R hNW hR1).1
    have hloc := hLoc hEH X A B (AAnu X k L A0 ν A B) (fun x => ivl k A (posA x)) W R S
      (Fintype.card (AState X A B) : ℝ) f hR1 hband hf (by
        intro j
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)))
    rw [htr, hmom0] at hloc
    have hzero : ‖pairStar X (AAnu X k L A0 ν A B) f‖ ≤ 0 := by
      simpa only [norm_zero, Real.zero_rpow (ne_of_gt htpos), mul_zero, zero_mul] using hloc
    exact hzero.trans (by positivity)
  · -- an omission in the window: 1/2 < d0 and log d0 ≤ K (J+1) L^θ (RH (b)); Z gives the root data;
    -- MomentAR bounds momentA; N (with RH (a)) bounds normStar; I (c), H (b), Par bound the block size.
    have hd0 : 1 / 2 < k.d0 ∧ Real.log k.d0 ≤ (K0 : ℝ) * ((X.J : ℝ) + 1) * L ^ θ := by
      unfold NoOmissionWindow461 at hNW
      push Not at hNW
      obtain ⟨G, hG, Dd, hDd, hdlo, hdhi⟩ := hNW
      have hsize := (hRH K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k hRoot).2 G hG Dd hDd
      have hDone : (1 : ℝ) ≤ Dd := by exact_mod_cast hsize.1
      have hdgt : 1 / 2 < k.d0 := by linarith
      refine ⟨hdgt, (Real.log_le_iff_le_exp (by linarith)).2 ?_⟩
      rw [hX] at hsize
      exact hdlo.trans hsize.2
    have hfam : ∃ Xf : ℝ → ℝ → ℝ → Data, ∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r →
        r < 1 → IsRootData X ν A B (max Cpos0 2 * R * k.d0 * k.Y) s t0 r (Xf s t0 r) := by
      have hCR : 2 ≤ max Cpos0 2 * (R : ℝ) := by
        calc
          2 = 2 * (1 : ℝ) := by ring
          _ ≤ max Cpos0 2 * (R : ℝ) := mul_le_mul (le_max_right _ _) hRreal (by norm_num) (by positivity)
      have hCRd : 1 ≤ max Cpos0 2 * (R : ℝ) * k.d0 := by nlinarith [hd0.1]
      have hT : 1 ≤ max Cpos0 2 * (R : ℝ) * k.d0 * k.Y :=
        hCRd.trans (le_mul_of_one_le_right (by positivity) hY)
      have hp : ∀ s t0 r : ℝ, ∃ Xr : Data, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (max Cpos0 2 * R * k.d0 * k.Y) s t0 r Xr := by
        intro s t0 r
        by_cases hg : 1 ≤ s ∧ s ≤ 16 ∧ 1 ≤ t0 ∧ t0 ≤ 2 ∧ 0 ≤ r ∧ r < 1
        · obtain ⟨Xr, hr⟩ := (hZ.1 ν A B _ s t0 r hν hApos hBpos hT
            hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2).2.2.2 X
          exact ⟨Xr, fun _ _ _ _ _ _ => hr⟩
        · exact ⟨X, by tauto⟩
      choose Xf hXf using hp
      exact ⟨Xf, hXf⟩
    obtain ⟨Xf, hXf⟩ := hfam
    have hmom := hx1 x (le_trans (le_max_left _ _) hx) X hX k A B R Xf hRoot hJ rfl hAx hBx hXf
    have hdisj : ∀ q q' : Site X, val q = val q' → q = q' :=
      (hRH K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k hRoot).1 hc (by nlinarith) (by linarith)
    have hnorm := hCn X A B S f hAone hBone hdisj hf
    set Nb : ℝ := 31 * (512 * (k.d0 * k.Y) + 1) * Real.logb 2 (16 * A) ^ (K0 * (X.J + 1)) with hNb
    have hblk : ∀ j : ℤ, ((Finset.univ.filter (fun x : AState X A B => ivl k A (posA x) = j)).card : ℝ)
        ≤ Nb := by
      intro j
      have hs := hH.2 X A B {P | ivl k A P = j} hAone
      simp only [Set.mem_ofPred_eq] at hs
      have hp := hI.2.2 k A B j hApos (by linarith [hd0.1]) hYpos
      have hb := hs.trans (mul_le_mul_of_nonneg_right hp (pow_nonneg hpowbase (X.K * (X.J + 1))))
      simpa only [nOver, Set.mem_ofPred_eq, hX] using hb
    have hlogA : Real.log A ≤ 2 * L := by
      have hh := Real.log_le_log hApos hAu
      simpa only [Real.log_rpow hxpos, mul_comm, hL] using hh
    have hpar := hPar K0 κ θ cθ L k.d0 k.Y A X.J R hK0 hκ hθ hcθ hLge hJ rfl hd0.1 hd0.2 hY hRoot.2.2.1
      hAone hlogA
    have hloc := hLoc hEH X A B (AAnu X k L A0 ν A B) (fun x => ivl k A (posA x)) W R S Nb f hR1
      hband hf hblk
    rw [htr] at hloc
    have hn0 : 0 ≤ normStar X f := by unfold normStar; positivity
    have hdpos : 0 < k.d0 := by linarith [hd0.1]
    have hNb0 : 0 ≤ Nb := by dsimp only [Nb]; positivity
    have hn : normStar X f ≤ max Cn 1 * (A * B) * S ^ 2 := by
      calc
        _ ≤ Cn * A * B * S ^ 2 := hnorm
        _ = Cn * (A * B) * S ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Cn 1) (by positivity)) (sq_nonneg S)
    exact hloc.trans (scalar_bound (Real.sqrt (2 * (W : ℝ) + 1)) (normStar X f)
      ‖momentA X k L A0 ν A B R‖ Nb (max Cn 1) c0 (A * B) (S ^ 2) L E0 (R : ℝ)
      (Real.sqrt_nonneg _) hn0 (norm_nonneg _) hNb0 hcn1 hc01 (by positivity) (sq_nonneg S)
      hLpos.le (by linarith) hn hmom hpar.2)

end PairCompose546

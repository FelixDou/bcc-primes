import NoShiuPlan

/-!
# NSRoot1191: `NoShiuPlan.Root`, and `NoShiu.Main` from the plan statements

Adapted from Cofactor's CofRoot962.lean (80 lines): `TypeIITerm` is replaced by `NoShiuPlan.TypeIITermNS`
and the hypothesis `hShiu : Cof.ShiuTau3` is deleted; nothing else changes. Fresh namespace.

* `root : NoShiuPlan.Root` uses no other node (`pg lean ROOT --file NSRoot1191.lean --module NSRoot1191
 --decl NSRoot1191.root`, no `--uses`).
* `main_of` proves `NoShiu.Main` from exactly `CofPlan.Reduce`, `CofPlan.Split`, `CofPlan.TypeITerm`,
 `NoShiuPlan.TypeIITermNS` (in this order: `--uses` Reduce, Split, TypeITerm, TypeIITermNS).
-/

namespace NSRoot1191

open CofPlan Finset

theorem split_sum (hSplit : Split) (X : Dirty.Data) (ξ γ g0 : ℕ → ℂ)
    (fa : ℕ) (ν : ℤ) (x κ : ℝ) (hx : 1 ≤ x) :
    Sfa X ξ γ fa ν x (c1 x κ g0) =
      -Sfa X ξ γ fa ν x (c2 x κ g0) + Sfa X ξ γ fa ν x (c3 x κ g0) := by
  unfold Sfa
  calc
    _ = ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (-c2 x κ g0 n + c3 x κ g0 n) *
          TypeI.Fb X (EngineEnd.sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat) := by
      apply sum_congr rfl
      intro n hn
      rw [hSplit x κ g0 n hx (mem_Ioc.mp hn).1]
    _ = _ := by
      simp only [add_mul, neg_mul, sum_add_distrib, sum_neg_distrib]

theorem main_of (hReduce : Reduce) (hSplit : Split)
    (hTypeI : TypeITerm) (hTypeII : NoShiuPlan.TypeIITermNS) : NoShiu.Main := by
  intro hEngine hI hAp hRough hV
  intro c κ θ A fa hc hκ hθ hRange hA hfa
  obtain ⟨K0, hK0, CflatII, hII⟩ :=
    hTypeII hEngine c κ θ A fa hc hκ hθ hRange hA hfa
  obtain ⟨CflatI, hI⟩ :=
    hTypeI hI hAp hRough hV c κ θ A fa hc hκ hθ hRange hA hfa K0 hK0
  refine ⟨K0, hK0, max 1 (max CflatI CflatII), ?_⟩
  intro Cflat hCflat ν hν
  have hCflatPos : 0 < Cflat :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hCflat)
  have hCflatI : CflatI ≤ Cflat :=
    (le_max_left CflatI CflatII).trans ((le_max_right 1 _).trans hCflat)
  have hCflatII : CflatII ≤ Cflat :=
    (le_max_right CflatI CflatII).trans ((le_max_right 1 _).trans hCflat)
  obtain ⟨CR, xR, hR⟩ :=
    hReduce c κ θ A fa hc hκ hθ hRange hA hfa Cflat hCflatPos ν hν
  obtain ⟨CI, xI, hI⟩ := hI Cflat hCflatI ν hν
  obtain ⟨CII, xII, hII⟩ := hII Cflat hCflatII ν hν
  refine ⟨CR + CI + CII, max 1 (max xR (max xI xII)), ?_⟩
  intro x hx X hX ξ γ g g0 hBand hSep hLo hHi hξ hγ hMob
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans hx
  have hxR : xR ≤ x :=
    (le_max_left xR _).trans ((le_max_right 1 _).trans hx)
  have hxI : xI ≤ x :=
    (le_max_left xI xII).trans
      ((le_max_right xR _).trans ((le_max_right 1 _).trans hx))
  have hxII : xII ≤ x :=
    (le_max_right xI xII).trans
      ((le_max_right xR _).trans ((le_max_right 1 _).trans hx))
  have hBands : BandHyp c θ Cflat x X := ⟨hBand, hSep, hLo, hHi⟩
  have hError := hR x hxR X ξ γ g g0 hBands hξ hγ hMob
  have hFirst := hI x hxI X hX ξ γ g0 hBands hξ hγ hMob.2.1
  have hSecond := hII x hxII X hX ξ γ g0 hBands hξ hγ hMob.2.1
  have hDecomp := split_sum hSplit X ξ γ g0 fa ν x κ hx1
  have hSplitBound :
      ‖Sfa X ξ γ fa ν x (c1 x κ g0)‖ ≤
        ‖Sfa X ξ γ fa ν x (c2 x κ g0)‖ +
          ‖Sfa X ξ γ fa ν x (c3 x κ g0)‖ := by
    rw [hDecomp]
    simpa only [norm_neg] using
      norm_add_le (-Sfa X ξ γ fa ν x (c2 x κ g0))
        (Sfa X ξ γ fa ν x (c3 x κ g0))
  have hTriangle :=
    norm_add_le (Sfa X ξ γ fa ν x g - Sfa X ξ γ fa ν x (c1 x κ g0))
      (Sfa X ξ γ fa ν x (c1 x κ g0))
  rw [sub_add_cancel] at hTriangle
  change ‖Sfa X ξ γ fa ν x g‖ ≤ (CR + CI + CII) * x * Real.log x ^ (-A)
  have hTotal := hTriangle.trans
    (add_le_add hError (hSplitBound.trans (add_le_add hFirst hSecond)))
  simpa only [add_mul, add_assoc] using hTotal

/-- The frozen root statement, with no hypotheses. -/
theorem root : NoShiuPlan.Root := fun hR hS hI hII => main_of hR hS hI hII

/-- The target from the root node and the four pieces (for `--uses Root Reduce Split TypeITerm TypeIITermNS`). -/
theorem target_of (hRoot : NoShiuPlan.Root) (hR : CofPlan.Reduce) (hS : CofPlan.Split)
    (hI : CofPlan.TypeITerm) (hII : NoShiuPlan.TypeIITermNS) : NoShiu.Main :=
  hRoot hR hS hI hII

end NSRoot1191

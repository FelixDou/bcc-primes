import MertensV2
import MertensV1
open Filter
theorem MertensV2.root_of (hA : MertensV2.V2arith) (hV1 : MertensV1.V1) : MertensV2.V2 := by
  refine ⟨hA.1, hA.2.1, ?_⟩
  intro K hK a ha hb
  obtain ⟨v0, W0, hv0, hv⟩ := hV1.2.2 2 le_rfl
  obtain ⟨LA, hLA⟩ := hA.2.2 K hK a ha hb
  have hg : ∀ᶠ L : ℝ in atTop, ∀ i : Fin K, W0 ≤ L ^ (a i) :=
    Filter.eventually_all.mpr fun i =>
      (tendsto_rpow_atTop (lt_trans (by norm_num) (hb i).1)).eventually (eventually_ge_atTop W0)
  obtain ⟨LB, hLB⟩ := Filter.eventually_atTop.mp hg
  refine ⟨v0, max LA LB, hv0, fun L hL => ?_⟩
  obtain ⟨hI, hII, hIII⟩ := hLA L ((le_max_left LA LB).trans hL)
  exact ⟨hI, hII, hIII, fun i => hv _ (hLB L ((le_max_right LA LB).trans hL) i)⟩

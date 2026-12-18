import RootEdgeZFibres487
import RootZ

namespace RootEdgeProof509
open Count EngineRoot RootEdge487

theorem zFibres (hZ : EngineRoot.Z) : ZFibres := by
  classical
  intro ν A B T s t r hν hA hB hT hbox j
  rcases hbox with ⟨hs, ht, hr⟩
  have hz := hZ.1 ν A B T s t r hν hA hB hT hs.1 hs.2 ht.1 ht.2 hr.1 hr.2
  let c : ℝ := 1 / 16 + ((ν : ℝ) * r) * (j : ℝ)
  let m : ℤ := ⌈c⌉
  have hit : ∀ z ∈ (Zset ν A B T s t r).filter (fun z => det e1 z = j),
      z.1 ∈ Finset.Icc m (m + 15) := by
    intro z h
    rcases Finset.mem_filter.mp h with ⟨hm, hd⟩
    have hj : z.2 = j := by simpa [det, e1] using hd
    have hb := hz.2.2.1 e1 hz.1 z hm
    simp only [tau, e1, Int.cast_one, Int.cast_zero, mul_zero, sub_zero,
      div_one, hj] at hb
    apply Finset.mem_Icc.mpr
    constructor
    · change ⌈c⌉ ≤ z.1
      apply Int.ceil_le.mpr
      dsimp [c]
      linarith [hb.1]
    · have hc : c ≤ (m : ℝ) := Int.le_ceil c
      have hlt : (z.1 : ℝ) - (m : ℝ) < 16 := by
        dsimp [c] at hc
        linarith [hb.2]
      have hi : z.1 - m < 16 := by exact_mod_cast hlt
      omega
  have hinj : Set.InjOn (fun z : Vec => z.1)
      (↑((Zset ν A B T s t r).filter (fun z => det e1 z = j)) : Set Vec) := by
    intro z hz' w hw hfirst
    have hzj : z.2 = j := by
      simpa [det, e1] using (Finset.mem_filter.mp hz').2
    have hwj : w.2 = j := by
      simpa [det, e1] using (Finset.mem_filter.mp hw).2
    exact Prod.ext hfirst (hzj.trans hwj.symm)
  calc
    _ ≤ (Finset.Icc m (m + 15)).card :=
      Finset.card_le_card_of_injOn _ hit hinj
    _ = 16 := by rw [Int.card_Icc]; omega

end RootEdgeProof509

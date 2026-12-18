import RootReindex484

namespace ModelPath484
open Classical Reg Count Dirty Engine EngineRoot Matrix RootDecomp479
set_option backward.isDefEq.respectTransparency false

lemma moment_noG484 (D : Setup) (M : Matrix (State D) (State D) ℂ) (R : ℕ)
    (G : Finset D.S) (hG : ¬ IsG D G) : momentG D M R G = 0 := by
  have hz (ω : Omega D) : uomG D ω G = 0 := by
    unfold uomG
    apply Finset.sum_eq_zero
    intro s hs
    have h : ¬ (pos s = D.root ∧ grp s = G) := by
      intro h
      apply hG
      exact h.2 ▸ s.2
    rw [if_neg h]
  simp [momentG,hz]

theorem modelPath (hAlt : AltPath) : ModelPath := by
  intro X k ν A B T s t0 r Z W R G hR hZ
  let Xr := rootData484 X ν r Z W
  by_cases hG : IsG (setup X) G
  · let x := startState484 X ν r Z W G hG
    have hx : pos x = (setup Xr).root := rfl
    have he := moment_supported_paths (setup Xr) hAlt (Good Xr k) (kPsi Xr k) R hR x hx
    change momentG (setup Xr) (AAAof (setup Xr) (Good Xr k) (kPsi Xr k)) R (grp x) = _
    rw [he]
    change ((C (setup X)^2 : ℝ) : ℂ) * _ = _
    congr 1
    exact (sum_support_root484 X ν r Z W k A B T s t0 R hZ G hG).trans
      (rootSupport_sum484 X ν r k A B T s t0 R G)
  · have hG' : ¬ IsG (setup Xr) G := hG
    rw [moment_noG484 (setup Xr) _ R G hG']
    have hp : (closedPaths X ν T R).filter
        (fun p => (p 0).2 = G ∧ Coherent X R p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp,h0,hcoh⟩
      have hm := ((closed_mem X ν T R p).mp hp).1 0
      have hg := ((node_mem X ν T (p 0)).mp hm).2.2
      exact hG (h0 ▸ hg)
    rw [hp]
    simp

end ModelPath484

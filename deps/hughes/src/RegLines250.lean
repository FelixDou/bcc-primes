import RegFacts

namespace RegFacts

lemma primitive_mod_nonzero250 (q : ℕ) [Fact q.Prime] (z : Fin 2 → ℤ)
    (hz : IsCoprime (z 0) (z 1)) : (fun i => (z i : ZMod q)) ≠ 0 := by
  intro hv
  have h0 : (z 0 : ZMod q) = 0 := congrFun hv 0
  have h1 : (z 1 : ZMod q) = 0 := congrFun hv 1
  obtain ⟨a, b, hab⟩ := hz.map (Int.castRingHom (ZMod q))
  change a * (z 0 : ZMod q) + b * (z 1 : ZMod q) = 1 at hab
  simpa [h0, h1] using hab

theorem lines250 : LinesFact := by
  intro Q _ z z' hz hz' hd q hq hprime
  have hv := primitive_mod_nonzero250 q z hz
  have hv' := primitive_mod_nonzero250 q z' hz'
  refine ⟨hv, hv', ?_⟩
  have hqd : (q : ℤ) ∣ z 0 * z' 1 - z 1 * z' 0 :=
    dvd_trans (Finset.dvd_prod_of_mem (fun x : ℕ => (x : ℤ)) hq) hd
  have hdet : (z 0 : ZMod q) * (z' 1 : ZMod q) -
      (z 1 : ZMod q) * (z' 0 : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hqd
    simpa only [Int.cast_sub, Int.cast_mul] using this
  obtain ⟨a, b, hab⟩ := hz'.map (Int.castRingHom (ZMod q))
  change a * (z' 0 : ZMod q) + b * (z' 1 : ZMod q) = 1 at hab
  apply (Projectivization.mk_eq_mk_iff' (ZMod q) _ _ hv hv').mpr
  refine ⟨a * (z 0 : ZMod q) + b * (z 1 : ZMod q), ?_⟩
  ext i
  fin_cases i
  · change (a * (z 0 : ZMod q) + b * (z 1 : ZMod q)) * (z' 0 : ZMod q) = (z 0 : ZMod q)
    linear_combination (z 0 : ZMod q) * hab - b * hdet
  · change (a * (z 0 : ZMod q) + b * (z 1 : ZMod q)) * (z' 1 : ZMod q) = (z 1 : ZMod q)
    linear_combination (z 1 : ZMod q) * hab + a * hdet


end RegFacts

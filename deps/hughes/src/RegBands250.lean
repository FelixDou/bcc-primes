import RegFacts

namespace RegFacts

theorem bands250 : BandsFact := by
  intro K c w hc hw hs
  have hscale (i : Fin K) : w i ≤ c * w i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (le_of_lt (hw i))
  have hm : StrictMono w := by
    cases K with
    | zero => exact fun i => Fin.elim0 i
    | succ N =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact lt_of_le_of_lt (hscale i.castSucc) (hs i.castSucc i.succ rfl)
  have hsep (i j : Fin K) (hij : i < j) : c * w i < w j := by
    let k : Fin K := ⟨i.val + 1, by have := j.isLt; change i.val < j.val at hij; omega⟩
    have hik : i.val + 1 = k.val := rfl
    have hkj : k ≤ j := by change i.val + 1 ≤ j.val; change i.val < j.val at hij; omega
    exact lt_of_lt_of_le (hs i k hik) (hm.monotone hkj)
  intro i j hij x hx
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have he := Real.exp_lt_exp.mpr (hsep i j hlt)
    exact (not_lt_of_ge hx.1.2) (lt_trans he hx.2.1)
  · have he := Real.exp_lt_exp.mpr (hsep j i hgt)
    exact (not_lt_of_ge hx.2.2) (lt_trans he hx.1.1)


end RegFacts

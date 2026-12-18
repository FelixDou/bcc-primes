import MsPins

namespace Proof723
open Complex

 theorem khaleOne : ArcsMSPins.KhaleOne := by
  constructor
  · intro q _ χ hq σ t ht hσ
    have hs : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      have ht0 : t = 0 := by simpa using him
      subst t
      norm_num at ht
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hs)
      (by simpa using hσ)
  · intro q hq t ht
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have hlogq : 0 < Real.log q := Real.log_pos hq1
    have hlogt : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hlogt1 : 1 < Real.log |t| := by
      apply (Real.lt_log_iff_exp_lt (by linarith : 0 < |t|)).2
      linarith [Real.exp_one_lt_d9]
    have hloglogt : 0 < Real.log (Real.log |t|) := Real.log_pos hlogt1
    have hp : 0 < Real.log |t| ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hlogt _
    have hpp : 0 < Real.log (Real.log |t|) ^ (1 / 3 : ℝ) :=
      Real.rpow_pos_of_pos hloglogt _
    positivity

end Proof723

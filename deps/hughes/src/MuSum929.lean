import MuConv929
import MuMean929
import MuLimits929
open Finset Filter
namespace MuSum929
lemma muSum0 (hc : RoughPlan.MuCauchy) : RoughPlan.MuSum0 := by
  intro hp
  obtain ⟨L, hL⟩ := (MuLimits929.limits hc hp).1
  have hz := MuMean929.identify _ L 0 1 hL (by
    intro K hK
    simp only [MuMean929.mean, zero_mul, sub_zero]
    rw [MuConv929.mu_convolution K (by omega)]
    norm_num)
  rwa [hz] at hL

end MuSum929

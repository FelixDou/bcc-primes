import PathSupport483
import PathGeometry483

namespace PathProof483
open Count Dirty EngineRoot RootDecomp479

/-- Unconditional proof of the frozen PathBound, including empty-scale cases. -/
theorem pathBound : RootDecomp479.PathBound := by
  intro ν T0 Cpos k A B R hsupp hC hY hA hR
  intro s t0 r n z D a b hs hs16 hr hr1 hn hnR hz0 hbox hedge
  have hdets : ∀ j < n, (1 / 2 : ℝ) < k.d0 ∧
      |(det (z j) (z (j + 1)) : ℝ)| ≤ 2 * k.d0 * k.Y * max T0 0 := by
    intro j hj
    exact edge_det_bound k T0 (z j) (z (j + 1)) (D j) (a j) (b j)
      hsupp hY (hedge j hj)
  have hd0 : (1 / 2 : ℝ) < k.d0 := (hdets 0 (by omega)).1
  have hdpos : 0 < k.d0 := by linarith
  have hYpos : 0 < k.Y := by linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hspos : 0 < s := by linarith
  have hM : 0 ≤ max T0 0 := le_max_right _ _
  have ht : ∀ j ≤ n, 1 ≤ s * tau ((ν : ℝ) * r) (z j) ∧
      s * tau ((ν : ℝ) * r) (z j) ≤ 16 := by
    intro j hj
    exact scaled_strip ν A B s t0 r (z j) hA (hbox j hj)
  have hy : ∀ j ≤ n, |((z j).2 : ℝ)| ≤ 1024 * (R : ℝ) * k.d0 * k.Y * max T0 0 := by
    intro j hj
    have h := vertical_bound ((ν : ℝ) * r) s (2 * k.d0 * k.Y * max T0 0)
      n R z hs hs16 (by positivity) hnR hz0 ht (fun i hi => (hdets i hi).2) j hj
    convert h using 1 <;> ring
  have hbase : (1 / 2 : ℝ) ≤ (R : ℝ) * k.d0 * k.Y := by
    have h1 : k.d0 ≤ (R : ℝ) * k.d0 := by nlinarith
    have h2 : (R : ℝ) * k.d0 ≤ (R : ℝ) * k.d0 * k.Y := by
      exact le_mul_of_one_le_right (by positivity) hY
    exact hd0.le.trans (h1.trans h2)
  have hscale : 0 ≤ (R : ℝ) * k.d0 * k.Y := by positivity
  have hcut := mul_le_mul_of_nonneg_right hC hscale
  have hcut' : 32 * ((R : ℝ) * k.d0 * k.Y) +
      (|(ν : ℝ)| + 1) * (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) ≤
      Cpos * R * k.d0 * k.Y := by nlinarith [hcut]
  have hvert0 : 0 ≤ 1024 * (R : ℝ) * k.d0 * k.Y * max T0 0 := by positivity
  intro j hj
  have htpos : 0 < tau ((ν : ℝ) * r) (z j) := by
    have hp : 0 < s * tau ((ν : ℝ) * r) (z j) := lt_of_lt_of_le zero_lt_one (ht j hj).1
    exact (mul_pos_iff_of_pos_left hspos).mp hp
  have ht16 : tau ((ν : ℝ) * r) (z j) ≤ 16 := by
    nlinarith [(ht j hj).2, mul_nonneg (sub_nonneg.mpr hs) htpos.le]
  have hxid : ((z j).1 : ℝ) = tau ((ν : ℝ) * r) (z j) +
      (ν : ℝ) * r * ((z j).2 : ℝ) := by unfold tau; ring
  have hx : |((z j).1 : ℝ)| ≤ 16 + |(ν : ℝ)| *
      (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) := by
    calc
      |((z j).1 : ℝ)| = |tau ((ν : ℝ) * r) (z j) + (ν : ℝ) * r * ((z j).2 : ℝ)| := congrArg abs hxid
      _ ≤ |tau ((ν : ℝ) * r) (z j)| + |(ν : ℝ) * r * ((z j).2 : ℝ)| := abs_add_le _ _
      _ = tau ((ν : ℝ) * r) (z j) + |(ν : ℝ)| * r * |((z j).2 : ℝ)| := by
        rw [abs_of_pos htpos, abs_mul, abs_mul, abs_of_nonneg hr]
      _ ≤ 16 + |(ν : ℝ)| * |((z j).2 : ℝ)| := by
        have hnr : |(ν : ℝ)| * r ≤ |(ν : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) hr1.le
        exact add_le_add ht16 (mul_le_mul_of_nonneg_right hnr (abs_nonneg _))
      _ ≤ 16 + |(ν : ℝ)| * (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hy j hj) (abs_nonneg _))
  constructor
  · nlinarith [abs_nonneg (ν : ℝ)]
  · have hprod : 0 ≤ |(ν : ℝ)| * (1024 * (R : ℝ) * k.d0 * k.Y * max T0 0) :=
      mul_nonneg (abs_nonneg _) hvert0
    nlinarith [hy j hj]

end PathProof483

import CompChoices274
import CompCount274
import DirtyT4

set_option maxHeartbeats 1000000

namespace Dirty.CompCol274
open Reg Count CompChoices274 CompCount274
noncomputable section
open Classical

abbrev state {D : Setup} {B : ℕ} (q : QuadB D B) : State D := q.1.1.1

variable (X : Data) (k : Kern) (good : State (setup X) → Prop)
    (St : Finset (Fin X.K)) (B : ℕ) (t : QuadB (setup X) B)

abbrev Active := {q : QuadB (setup X) B //
  MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1 ≠ 0}

theorem support (q : Active X k good St B t) :
    Joined (setup X) (state q.1) (state t) ∧ kComp X k (state q.1) (state t) ≠ 0 := by
  have hh : AAAof (setup X) good (kComp X k) (state q.1) (state t) ≠ 0 := by
    intro hz
    exact q.property (by simp only [MSI, hz, zero_mul])
  unfold AAAof at hh
  split_ifs at hh with hc
  · exact ⟨hc.1, fun hz => hh (by rw [hz, mul_zero])⟩
  · exact (hh rfl).elim

def key (q : Active X k good St B t) :
    Omissions (setup X) (state t) × Arrivals (setup X) :=
  ⟨omission (setup X) (state q.1) (state t) (support X k good St B t q).1,
   enumerate (setup X) (grp (state q.1) \ grp (state t))
     (joined_difference (setup X) _ _ (support X k good St B t q).1)⟩

theorem differences (q r : Active X k good St B t)
    (h : key X k good St B t q = key X k good St B t r) :
    grp (state t) \ grp (state q.1) = grp (state t) \ grp (state r.1) ∧
    grp (state q.1) \ grp (state t) = grp (state r.1) \ grp (state t) := by
  constructor
  · rw [← omission_range (setup X) (state q.1) (state t) (support X k good St B t q).1,
      ← omission_range (setup X) (state r.1) (state t) (support X k good St B t r).1]
    exact congrArg (fun a : Omissions (setup X) (state t) => Finset.univ.image (fun i => (a i).1))
      (congrArg Prod.fst h)
  · rw [← enumeration_range (setup X) _ (joined_difference (setup X) _ _ (support X k good St B t q).1),
      ← enumeration_range (setup X) _ (joined_difference (setup X) _ _ (support X k good St B t r).1)]
    exact congrArg (fun b : Arrivals (setup X) => Finset.univ.image (fun i => (b i).1))
      (congrArg Prod.snd h)

theorem fixed_D (q r : Active X k good St B t)
    (h : key X k good St B t q = key X k good St B t r) :
    Dprod X (state q.1) (state t) = Dprod X (state r.1) (state t) := by
  have hd := (differences X k good St B t q r h).1
  have hi : grp (state q.1) ∩ grp (state t) = grp (state r.1) ∩ grp (state t) := by
    ext p
    have hh := Finset.ext_iff.mp hd p
    simp only [Finset.mem_sdiff, Finset.mem_inter] at *
    tauto
  unfold Dprod
  rw [hi]

theorem active_count (h4 : Count.T1) (hS : Dirty.DetS) (T : ℝ) (hT : 0 ≤ T)
    (hs : ∀ z z' D a b, PsiComp k z z' D a b ≠ 0 →
      |((det z z' / D : ℤ) : ℝ)| ≤ T)
    (c : Omissions (setup X) (state t) × Arrivals (setup X)) :
    (Fintype.card {q : Active X k good St B t // key X k good St B t q = c} : ℝ)
      ≤ 16 * (2 * T + 1) := by
  let F := {q : Active X k good St B t // key X k good St B t q = c}
  by_cases hne : Nonempty F
  · obtain ⟨r⟩ := hne
    let d := Dprod X (state r.1.1) (state t)
    let S := X.Zz.points.filter (fun z => (d : ℤ) ∣ det (pos (state t)).1 z ∧
      |((det (pos (state t)).1 z / d : ℤ) : ℝ)| ≤ T)
    have hm (q : F) : (pos (state q.1.1)).1 ∈ S := by
      have hn := (support X k good St B t q.1).2
      change PsiComp k (pos (state q.1.1)).1 (pos (state t)).1
        (Dprod X (state q.1.1) (state t)) (aprod X (state q.1.1) (state t))
        (bprod X (state q.1.1) (state t)) ≠ 0 at hn
      have hD := fixed_D X k good St B t q.1 r.1 (q.2.trans r.2.symm)
      rw [hD] at hn
      have hd : (d : ℤ) ∣ det (pos (state q.1.1)).1 (pos (state t)).1 := by
        by_contra hz
        exact hn (by simp [PsiComp, env, d, hz])
      have hb := hs _ _ _ _ _ hn
      have hrev : det (pos (state t)).1 (pos (state q.1.1)).1 =
          -det (pos (state q.1.1)).1 (pos (state t)).1 := by unfold det; ring
      refine Finset.mem_filter.mpr ⟨(pos (state q.1.1)).2, ?_, ?_⟩
      · rw [hrev]
        exact dvd_neg.mpr hd
      · rw [hrev, Int.neg_ediv_of_dvd hd, Int.cast_neg, abs_neg]
        exact hb
    let f : F → S := fun q => ⟨(pos (state q.1.1)).1, hm q⟩
    have hf : Function.Injective f := by
      intro q r hqr
      have hvv : (pos (state q.1.1)).1 = (pos (state r.1.1)).1 :=
        congrArg (fun x : S => x.1) hqr
      have hv : pos (state q.1.1) = pos (state r.1.1) := Subtype.ext hvv
      have hd := differences X k good St B t q.1 r.1 (q.2.trans r.2.symm)
      have he := hS (setup X) (AAAof (setup X) good (kComp X k)) St ∅
        q.1.1.1 r.1.1.1 t.1 q.1.2 r.1.2 hv hd.1 hd.2
      exact Subtype.ext (Subtype.ext (Subtype.ext he))
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hc
    have hcR : (Fintype.card F : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hc
    exact hcR.trans (window_count h4 X.ρ X.Zz (pos (state t)).1 (pos (state t)).2 d T hT)
  · haveI : IsEmpty F := not_nonempty_iff.mp hne
    change (Fintype.card F : ℝ) ≤ _
    simp only [Fintype.card_of_isEmpty, Nat.cast_zero]
    positivity

theorem col_estimate (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS)
    (H T : ℝ) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hn : ∀ z z' D a b, ‖PsiComp k z z' D a b‖ ≤ H)
    (hs : ∀ z z' D a b, PsiComp k z z' D a b ≠ 0 →
      |((det z z' / D : ℤ) : ℝ)| ≤ T) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good (kComp X k)) St ∅ B) t
      ≤ 16 * (2*T+1) * H := by
  let A := Active X k good St B t
  let C := Omissions (setup X) (state t) × Arrivals (setup X)
  let N : ℝ := (((X.J : ℝ) + 1) ^ X.K)⁻¹
  let w : C → ℝ := fun c => H * N * ∏ i, nu (setup X) (c.2 i).1
  let term : QuadB (setup X) B → ℝ := fun q =>
    ‖MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1‖ *
      (gw (setup X) q.1 / gw (setup X) t.1)
  have hw (c : C) : 0 ≤ w c := by
    apply mul_nonneg (mul_nonneg hH (by dsimp [N]; positivity))
    exact Finset.prod_nonneg (fun i _ => nu_ge_zero X (c.2 i).1)
  have ht (q : A) : term q.1 ≤ w (key X k good St B t q) := by
    have he := hF (setup X) good (kComp X k) (V_positive_or_zero X) St ∅ q.1.1 t.1
    simp at he
    dsimp [term]
    rw [he]
    split_ifs with hc
    · erw [enumeration_product (setup X) _
        (joined_difference (setup X) _ _ (support X k good St B t q).1)]
      apply mul_le_mul_of_nonneg_right
      · apply mul_le_mul_of_nonneg_right
        · exact hn _ _ _ _ _
        · positivity
      · exact Finset.prod_nonneg (fun i _ => nu_ge_zero X _)
    · exact hw _
  have hrestrict : (∑ q : QuadB (setup X) B, term q) = ∑ q : A, term q.1 := by
    let fs := Finset.univ.filter (fun q : QuadB (setup X) B =>
      MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1 ≠ 0)
    have hsub : (∑ q ∈ fs, term q) = ∑ q : A, term q.1 :=
      Finset.sum_subtype fs (by intro q; simp [fs]) term
    rw [← hsub]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hq
    have hz : MSI (setup X) (AAAof (setup X) good (kComp X k)) St ∅ q.1 t.1 = 0 :=
      by simpa [fs] using hq
    simp [term, hz]
  have hb : ∑ q : A, term q.1 ≤ 16 * (2*T+1) * ∑ c : C, w c := by
    calc
      ∑ q : A, term q.1 ≤ ∑ q : A, w (key X k good St B t q) :=
        Finset.sum_le_sum (fun q _ => ht q)
      _ = ∑ c : C, (Fintype.card {q : A // key X k good St B t q = c} : ℝ) * w c := by
        rw [← Fintype.sum_fiberwise (key X k good St B t)]
        apply Finset.sum_congr rfl
        intro c _
        calc
          (∑ q : {q : A // key X k good St B t q = c}, w (key X k good St B t q.1))
            = ∑ _q : {q : A // key X k good St B t q = c}, w c :=
              Finset.sum_congr rfl (fun q _ => congrArg w q.property)
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ c : C, (16*(2*T+1)) * w c := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (active_count X k good St B t h4 hS T hT hs c) (hw c)
      _ = 16*(2*T+1) * ∑ c : C, w c := (Finset.mul_sum _ _ _).symm
  have hm : ∑ c : C, w c ≤ H := by
    have hcount : (Fintype.card (Omissions (setup X) (state t)) : ℝ) * N = 1 := by
      rw [omission_card]
      dsimp [N]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    have he : (∑ c : C, w c) =
        (Fintype.card (Omissions (setup X) (state t)) : ℝ) * N * H *
          (∑ b : Arrivals (setup X), ∏ i, nu (setup X) (b i).1) := by
      dsimp [C, w]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [he, hcount, one_mul]
    exact (mul_le_mul_of_nonneg_left (arrival_mass X) hH).trans_eq (mul_one H)
  change (∑ q : QuadB (setup X) B, term q) ≤ _
  rw [hrestrict]
  exact hb.trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem compF0 (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS) : Dirty.CompF0 := by
  intro X k L A0 Cc Ct good hY hCt hn hs St B t
  have hY0 : 0 < k.Y := lt_of_lt_of_le zero_lt_one hY
  have hH : 0 ≤ Cc * L ^ (3*A0) / k.Y :=
    (norm_nonneg (PsiComp k e1 e1 1 1 1)).trans (hn e1 e1 1 1 1)
  have hh := col_estimate X k good St B t h4 hF hS
    (Cc * L ^ (3*A0) / k.Y) (Ct*k.Y) hH (mul_nonneg hCt hY0.le) hn hs
  have hC : 0 ≤ Cc * L ^ (3*A0) := by
    have := (le_div_iff₀ hY0).mp hH
    simpa using this
  apply hh.trans
  calc
    16 * (2 * (Ct*k.Y) + 1) * (Cc * L ^ (3*A0) / k.Y)
        = 16 * (2 * Ct + 1/k.Y) * (Cc * L ^ (3*A0)) := by field_simp [ne_of_gt hY0] <;> ring
    _ ≤ 16 * (2*Ct+1) * (Cc * L ^ (3*A0)) := by
      apply mul_le_mul_of_nonneg_right _ hC
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have := (div_le_one hY0).mpr hY
      linarith
    _ = 16 * (2*Ct+1) * Cc * L ^ (3*A0) := by ring

end
end Dirty.CompCol274

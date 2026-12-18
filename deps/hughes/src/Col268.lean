import Mass268
import Count268
import Weighted268
namespace Dirty.P268
open Reg Count
noncomputable section
open Classical

theorem col_bound (h4 : Count.T1) (hF : Dirty.SummandsF) (hS : Dirty.DetS)
    (X : Data) (good : State (setup X) → Prop) (κ : State (setup X) → State (setup X) → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hκ : ∀ s t, ‖κ s t‖ ≤ H)
    (hdet : ∀ s1 s2 t : State (setup X), κ s1 t ≠ 0 → κ s2 t ≠ 0 →
      grp t \ grp s1 = grp t \ grp s2 → grp s1 \ grp t = grp s2 \ grp t →
      det (pos t).1 (pos s1).1 = det (pos t).1 (pos s2).1)
    (St : Finset (Fin (setup X).K)) (B : ℕ) (t : QuadB (setup X) B) :
    colW (setup X) (MB (setup X) (AAAof (setup X) good κ) St ∅ B) t ≤ 16 * H := by
  classical
  let D := setup X
  let Q := QuadB D B
  let A := Active D good κ St ∅ B t
  let key : A → GroupChoice D (qstate t) × BandChoice D := dataKey D good κ St ∅ B t
  let N : ℝ := (((X.J : ℝ) + 1) ^ X.K)⁻¹
  let w : BandChoice D → ℝ := fun b => ∏ i, nu D (b i).1
  let term : Q → ℝ := fun q => ‖MSI D (AAAof D good κ) St ∅ q.1 t.1‖ * (gw D q.1 / gw D t.1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hw (b : BandChoice D) : 0 ≤ w b := Finset.prod_nonneg (fun i _ => nu_nonneg X (b i).1)
  have hterm (a : A) : term a.1 ≤ H * N * w (key a).2 := by
    have hJ := (entry_support D good κ St ∅ a.1.1 t.1 a.2).1
    have he := hF D good κ (V_nonneg X) St ∅ a.1.1 t.1
    simp at he
    change ‖MSI D (AAAof D good κ) St ∅ a.1.1 t.1‖ * (gw D a.1.1 / gw D t.1) ≤ _
    rw [he]
    split_ifs with hc
    · erw [arrive_weight D (qstate a.1) (qstate t) hJ]
      change ‖κ (qstate a.1) (qstate t)‖ * N * w (key a).2 ≤ H * N * w (key a).2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hκ _ _) hN) (hw _)
    · exact mul_nonneg (mul_nonneg hH hN) (hw _)
  have hsum : (∑ q : Q, term q) = ∑ a : A, term a.1 := by
    let fs : Finset Q := Finset.univ.filter (fun q => MSI D (AAAof D good κ) St ∅ q.1 t.1 ≠ 0)
    have hs : (∑ q ∈ fs, term q) = ∑ a : A, term a.1 :=
      Finset.sum_subtype fs (by intro q; simp [fs]) term
    rw [← hs]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hn
    have hz : MSI D (AAAof D good κ) St ∅ q.1 t.1 = 0 := by simpa [fs] using hn
    simp [term, hz]
  have hcard (c : GroupChoice D (qstate t) × BandChoice D) :
      Fintype.card {a : A // key a = c} ≤ 16 :=
    fiber_card h4 hS X good κ St ∅ B t (fun s1 s2 => hdet s1 s2 (qstate t)) c
  have hweight : (∑ c : GroupChoice D (qstate t) × BandChoice D, H * N * w c.2) =
      (Fintype.card (GroupChoice D (qstate t)) : ℝ) * (H * N * ∑ b : BandChoice D, w b) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp <;> ring
  have hmass : ∑ b : BandChoice D, w b ≤ 1 := choice_mass X
  have hcancel : (Fintype.card (GroupChoice D (qstate t)) : ℝ) * N = 1 := by
    rw [group_choice_card]
    dsimp [N, D]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (by positivity : (X.J : ℝ) + 1 ≠ 0))
  change (∑ q : Q, term q) ≤ 16 * H
  rw [hsum]
  calc ∑ a : A, term a.1
      ≤ 16 * ∑ c : GroupChoice D (qstate t) × BandChoice D, H * N * w c.2 :=
        fiber_sum_le key (fun a => term a.1) (fun c => H * N * w c.2)
          (fun c => mul_nonneg (mul_nonneg hH hN) (hw _)) hterm hcard
    _ = 16 * ((Fintype.card (GroupChoice D (qstate t)) : ℝ) * N) * H * ∑ b : BandChoice D, w b := by
      rw [hweight]; ring
    _ ≤ 16 * ((Fintype.card (GroupChoice D (qstate t)) : ℝ) * N) * H * 1 := by
      apply mul_le_mul_of_nonneg_left hmass
      positivity
    _ = 16 * H := by rw [hcancel]; ring
end
end Dirty.P268

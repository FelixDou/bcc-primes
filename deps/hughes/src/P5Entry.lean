import P5State
import BoxDefs

/-!
# Classes, sparsity, strip and the entry identity for P5 (`Clean.BlockRed`, node n28)

* `Lam k T0 = (512|T_0|+1) d_0 Y`, `jcl s = ⌊φ(z)/Λ⌋`, `lcl s` = the lines `[z]_p` at the sites of `H`;
* `lcl_eq_of_dvd`, `dvd_of_lcl_eq` : `∏ H ∣ det(z,z') ↔` equal `lcl` (primitive positions, squarefree);
* `jcl_close` : a nonzero entry has `|jcl s - jcl t| ≤ 1` (strict `|φ(z)-φ(z')| < Λ`);
* `strip` : classes with equal lines and `|jcl - jcl_*| ≤ 1` lie in `InStrip z_* D Y (Ct T0)`;
* `entry_eq` : the entry identity `T^enl(s,t) = σ u(s) u(t) E_0((κ,b),(l,a))`.
-/

namespace P5

open Reg Count

noncomputable def Lam (k : Dirty.Kern) (T0 : ℝ) : ℝ := (512 * |T0| + 1) * k.d0 * k.Y

noncomputable def jcl (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (s : Clean.Above (Dirty.setup X) H) : ℤ :=
  ⌊phi X.ρ (pos s.1).1 / Lam k T0⌋

noncomputable def lcl (X : Dirty.Data) (H : Finset (Dirty.setup X).S)
    (s : Clean.Above (Dirty.setup X) H) : (q : (Dirty.setup X).S) → Option (ZMod q.2.1) :=
  fun q => if q ∈ H then Dirty.lineP q.2.1 (pos s.1).1 else none

theorem val_dvd_prodS (X : Dirty.Data) (H : Finset (Dirty.setup X).S) (q : (Dirty.setup X).S)
    (hq : q ∈ H) : ((Dirty.val (X := X) q : ℕ) : ℤ) ∣ ((Clean.prodS X H : ℕ) : ℤ) := by
  have : Dirty.val (X := X) q ∣ Clean.prodS X H := Finset.dvd_prod_of_mem _ hq
  exact_mod_cast this

theorem lcl_eq_of_dvd (X : Dirty.Data) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H)
    (h : ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1) : lcl X H s = lcl X H t := by
  funext q
  unfold lcl
  by_cases hq : q ∈ H
  · rw [if_pos hq, if_pos hq]
    exact lineP_eq_of_dvd (val_prime q) (X.Zz.primitive _ (pos s.1).2)
      (X.Zz.primitive _ (pos t.1).2) (dvd_trans (val_dvd_prodS X H q hq) h)
  · rw [if_neg hq, if_neg hq]

theorem dvd_of_lcl_eq (X : Dirty.Data) (hB : Dirty.BandHyp X) (H : Finset (Dirty.setup X).S)
    (s t : Clean.Above (Dirty.setup X) H) (h : lcl X H s = lcl X H t) :
    ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1 := by
  apply prodS_dvd X hB H
  intro q hq
  have e := congrFun h q
  unfold lcl at e
  rw [if_pos hq, if_pos hq] at e
  exact dvd_of_lineP_eq (val_prime q) e

theorem div_eq_of_dvd' (X : Dirty.Data) (H : Finset (Dirty.setup X).S) (d q : ℤ)
    (hq : d = ((Clean.prodS X H : ℕ) : ℤ) * q) : d / ((Clean.prodS X H : ℕ) : ℤ) = q := by
  rw [hq]
  exact Int.mul_ediv_cancel_left q (by exact_mod_cast (prodS_pos X H).ne')

theorem jcl_close (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (hψ : ∀ x, T0 < |x| → k.ψ1 x = 0) (hY : 1 ≤ k.Y) (s t : Clean.Above (Dirty.setup X) H)
    (h : Clean.Tenl X k H s t ≠ 0) :
    jcl X k T0 H s ≤ jcl X k T0 H t + 1 ∧ jcl X k T0 H t ≤ jcl X k T0 H s + 1 := by
  obtain ⟨_, hD, hdv, hψne⟩ := tenl_ne_zero X k H s t h
  have hYpos : 0 < k.Y := by linarith
  have hd0 : 0 < k.d0 := by linarith [hD.1, hD.2]
  have hDpos : (0 : ℝ) < (Clean.prodS X H : ℝ) := by exact_mod_cast prodS_pos X H
  obtain ⟨q, hq⟩ := hdv
  rw [div_eq_of_dvd' X H _ q hq] at hψne
  have hqb : |(q : ℝ) / k.Y| ≤ T0 := by
    by_contra hc
    exact hψne (hψ _ (lt_of_not_ge hc))
  have hT0 : 0 ≤ T0 := (abs_nonneg _).trans hqb
  have hqY : |(q : ℝ)| ≤ T0 * k.Y := by
    rw [abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos] at hqb
    exact hqb
  have hdetR : ((det (pos s.1).1 (pos t.1).1 : ℤ) : ℝ) = (Clean.prodS X H : ℝ) * q := by
    rw [hq]
    push_cast
    ring
  have hdetb : |((det (pos s.1).1 (pos t.1).1 : ℤ) : ℝ)| ≤ 2 * k.d0 * T0 * k.Y := by
    rw [hdetR, abs_mul, abs_of_pos hDpos]
    calc (Clean.prodS X H : ℝ) * |(q : ℝ)| ≤ (Clean.prodS X H : ℝ) * (T0 * k.Y) :=
          mul_le_mul_of_nonneg_left hqY hDpos.le
      _ ≤ 2 * k.d0 * (T0 * k.Y) := mul_le_mul_of_nonneg_right hD.2.le (by positivity)
      _ = 2 * k.d0 * T0 * k.Y := by ring
  have hφ := (phi_det_bounds X.Zz (pos s.1).2 (pos t.1).2).1
  have hΛ : 0 < Lam k T0 := by unfold Lam; positivity
  have hdY : 0 < k.d0 * k.Y := mul_pos hd0 hYpos
  have hlt : |phi X.ρ (pos t.1).1 - phi X.ρ (pos s.1).1| < Lam k T0 := by
    unfold Lam
    rw [abs_of_nonneg hT0]
    nlinarith
  have hlt' : |phi X.ρ (pos s.1).1 / Lam k T0 - phi X.ρ (pos t.1).1 / Lam k T0| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hΛ, div_lt_one hΛ, abs_sub_comm]
    exact hlt
  exact floor_close hlt'

theorem Ct_nonneg (T0 : ℝ) : 0 ≤ Clean.Ct T0 := by unfold Clean.Ct; positivity

theorem strip (X : Dirty.Data) (k : Dirty.Kern) (T0 : ℝ) (H : Finset (Dirty.setup X).S)
    (hB : Dirty.BandHyp X) (hY : 1 ≤ k.Y)
    (hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0)
    (s0 s : Clean.Above (Dirty.setup X) H) (hl : lcl X H s0 = lcl X H s)
    (hj1 : jcl X k T0 H s ≤ jcl X k T0 H s0 + 1) (hj2 : jcl X k T0 H s0 ≤ jcl X k T0 H s + 1) :
    Box.InStrip X (pos s0.1) (Clean.prodS X H) k.Y (Clean.Ct T0) (pos s.1).1 := by
  have hYpos : 0 < k.Y := by linarith
  have hd0 : 0 < k.d0 := by linarith [hD.1, hD.2]
  have hDpos : (0 : ℝ) < (Clean.prodS X H : ℝ) := by exact_mod_cast prodS_pos X H
  have hΛ : 0 < Lam k T0 := by unfold Lam; positivity
  have hdv := dvd_of_lcl_eq X hB H s0 s hl
  refine ⟨(pos s.1).2, hdv, ?_⟩
  have h2 : |phi X.ρ (pos s.1).1 / Lam k T0 - phi X.ρ (pos s0.1).1 / Lam k T0| < 2 :=
    close_of_floor hj1 hj2
  have h2' : |phi X.ρ (pos s.1).1 - phi X.ρ (pos s0.1).1| < 2 * Lam k T0 := by
    rw [← sub_div, abs_div, abs_of_pos hΛ, div_lt_iff₀ hΛ] at h2
    exact h2
  have hdet := (phi_det_bounds X.Zz (pos s0.1).2 (pos s.1).2).2
  obtain ⟨q, hq⟩ := hdv
  rw [div_eq_of_dvd' X H _ q hq]
  have hdetR : ((det (pos s0.1).1 (pos s.1).1 : ℤ) : ℝ) = (Clean.prodS X H : ℝ) * q := by
    rw [hq]
    push_cast
    ring
  rw [hdetR, abs_mul, abs_of_pos hDpos] at hdet
  have hCt : Clean.Ct T0 = 512 * (512 * |T0| + 1) := rfl
  have hb1 : (Clean.prodS X H : ℝ) * |(q : ℝ)| ≤ Clean.Ct T0 * k.d0 * k.Y := by
    rw [hCt]
    unfold Lam at h2'
    nlinarith
  have hb2 : Clean.Ct T0 * k.d0 * k.Y ≤ Clean.Ct T0 * (Clean.prodS X H : ℝ) * k.Y := by
    have := Ct_nonneg T0
    have : 0 ≤ Clean.Ct T0 * k.Y := mul_nonneg this hYpos.le
    nlinarith [hD.1]
  have hb3 : (Clean.prodS X H : ℝ) * |(q : ℝ)| ≤ (Clean.prodS X H : ℝ) * (Clean.Ct T0 * k.Y) := by
    nlinarith
  exact le_of_mul_le_mul_left hb3 hDpos

/-- The entry identity on positions `z = B κ_s`, `z' = B κ_t`. -/
theorem entry_eq (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S)
    (hD : k.d0 ≤ (Clean.prodS X H : ℝ) ∧ (Clean.prodS X H : ℝ) < 2 * k.d0) (hY : k.Y ≠ 0)
    (B : Box.Mat) (ε : ℤ)
    (hdet : ∀ k l : Vec, det (Box.act B k) (Box.act B l) = ε * (Clean.prodS X H : ℤ) * det k l ∧
      det (Box.act B k) (Box.act B l) / (Clean.prodS X H : ℤ) = ε * det k l)
    (s t : Clean.Above (Dirty.setup X) H) (κs κt : Vec)
    (hs : (pos s.1).1 = Box.act B κs) (ht : (pos t.1).1 = Box.act B κt)
    (A A' : ℝ) (W : Finset ℤ) (x y : Clean.boxR A A' × W)
    (hx1 : x.1.1 = κs) (hx2 : x.2.1 = ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ))
    (hy1 : y.1.1 = κt) (hy2 : y.2.1 = ((Clean.prodS X (grp t.1 \ H) : ℕ) : ℤ)) :
    Clean.Tenl X k H s t =
      ((k.d0 / (Clean.prodS X H : ℝ) * (∏ i : Fin X.K, (Dirty.Vb X i)⁻¹) * k.Y : ℝ) : ℂ) *
        uvec X k H s * uvec X k H t * Clean.E0 k A A' ε W x y := by
  have hdv : ((Clean.prodS X H : ℕ) : ℤ) ∣ det (pos s.1).1 (pos t.1).1 := by
    rw [hs, ht, (hdet κs κt).1]
    exact ⟨ε * det κs κt, by ring⟩
  have hq : det (pos s.1).1 (pos t.1).1 / ((Clean.prodS X H : ℕ) : ℤ) = ε * det κs κt := by
    rw [hs, ht]
    exact (hdet κs κt).2
  have hc : (ε * det κs κt = ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ) -
      ((Clean.prodS X (grp t.1 \ H) : ℕ) : ℤ)) ↔
      (ε * det κs κt - ((Clean.prodS X (grp s.1 \ H) : ℕ) : ℤ) +
        ((Clean.prodS X (grp t.1 \ H) : ℕ) : ℤ) = 0) := by
    constructor <;> intro h <;> linarith
  have hY' : (k.Y : ℂ) ≠ 0 := by exact_mod_cast hY
  unfold Clean.Tenl Dirty.Psi Dirty.env Clean.E0 uvec
  rw [if_pos hdv, if_pos hD, hq, hx1, hx2, hy1, hy2]
  simp only [hc]
  by_cases hgs : Dirty.Good X k s.1
  · by_cases hgt : Dirty.Good X k t.1
    · rw [if_pos (And.intro hgs hgt), if_pos hgs, if_pos hgt]
      push_cast
      field_simp
    · rw [if_neg (fun h => hgt h.2), if_neg hgt]
      ring
  · rw [if_neg (fun h => hgs h.1), if_neg hgs]
    ring

end P5

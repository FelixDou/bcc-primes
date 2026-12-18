import AuditDirty
import AuditT23

/-!
Outside audit of Dirty, part 2: the two stages composed for the paper's data.

Core proved `Reg.Root` for an abstract `Setup`: `|M_R| ≤ (∑_{St,I} c_{St,I})^{2R}` for any bounds
`c_{St,I}` of `M_{KR}^{St,I}`, given `LinesAgree`, `JoinedSupport`, `V_i ≥ 0` and `∑ ν ≤ 1`. Dirty
built the paper's instance `Dirty.setup X` and proved (eq:dirtynorm) for `(St,I) ≠ (∅,∅)`. Here the four
hypotheses of `Root` are discharged for `Dirty.setup X` and the paper's matrix
`AAAof (setup X) (Good X k) (kPsi X k)`, from the definitions alone, and `Root` is fed with (eq:dirtynorm).

What remains assumed is named: the bound for `(St,I) = (∅,∅)` (`hclean`: lem:clean, in the lifted basis
in which its proof works, lines 741-745), the comparison bounds of lem:dirty for nonempty masks
(`hcompF`, `hcompBk`, line 810), and the analytic facts already in `DirtyNorm`.
-/

open Reg Count Dirty

namespace AuditCompose

/-- A primitive vector is not `0` modulo a prime. -/
lemma prim_mod (p : ℕ) [Fact p.Prime] (z : Vec) (hz : Primitive z) :
    ¬ (((z.1 : ℤ) : ZMod p) = 0 ∧ ((z.2 : ℤ) : ZMod p) = 0) := by
  rintro ⟨h1, h2⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
  have hg : (p : ℤ) ∣ (Int.gcd z.1 z.2 : ℤ) := Int.dvd_coe_gcd h1 h2
  rw [hz] at hg
  have : (p : ℤ) ∣ 1 := by exact_mod_cast hg
  exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

/-- Line 701: `p ∣ det(z,z')` forces `[z]_p = [z']_p` for primitive `z, z'`, in the chart of `lineP`. -/
lemma lineP_eq (p : ℕ) [hp : Fact p.Prime] (z z' : Vec) (hz : Primitive z) (hz' : Primitive z')
    (hd : (p : ℤ) ∣ det z z') : lineP p z = lineP p z' := by
  have h0 : ((det z z' : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  simp only [det, Int.cast_sub, Int.cast_mul] at h0
  have nz := prim_mod p z hz
  have nz' := prim_mod p z' hz'
  unfold lineP
  set a : ZMod p := ((z.1 : ℤ) : ZMod p)
  set b : ZMod p := ((z.2 : ℤ) : ZMod p)
  set a' : ZMod p := ((z'.1 : ℤ) : ZMod p)
  set b' : ZMod p := ((z'.2 : ℤ) : ZMod p)
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => nz ⟨ha, hb⟩
    have hb' : b' = 0 := by
      rw [hb, zero_mul, sub_zero] at h0
      exact (mul_eq_zero.1 h0).resolve_left ha
    simp [hb, hb']
  · have hb' : b' ≠ 0 := by
      intro hb'
      rw [hb', mul_zero, zero_sub, neg_eq_zero] at h0
      exact nz' ⟨(mul_eq_zero.1 h0).resolve_left hb, hb'⟩
    simp only [hb, hb', if_false, Option.some.injEq]
    field_simp
    linear_combination h0

variable (X : Data) (k : Kern)

/-- The paper's matrix (eq:A) with the kernel (eq:kernel) and the goodness of line 655. -/
noncomputable abbrev AAA : Matrix (State (setup X)) (State (setup X)) ℂ :=
  AAAof (setup X) (Good X k) (kPsi X k)

lemma site_prime (q : (setup X).S) : (val (X := X) q).Prime :=
  (Finset.mem_filter.1 q.2.2).2

lemma joinedSupport : JoinedSupport (setup X) (AAA X k) := by
  intro s t h
  simp only [AAA, AAAof] at h
  split_ifs at h with hc
  · exact hc.1
  · exact absurd rfl h

lemma linesAgree : LinesAgree (setup X) (AAA X k) := by
  intro s t h p hp
  simp only [AAA, AAAof] at h
  split_ifs at h with hc
  · have hk : kPsi X k s t ≠ 0 := right_ne_zero_of_mul h
    have henv : env k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t) ≠ 0 := by
      intro he
      apply hk
      simp only [kPsi, Psi, he, Complex.ofReal_zero, zero_mul]
    have hD : ((Dprod X s t : ℕ) : ℤ) ∣ det (pos s).1 (pos t).1 := by
      by_contra hn
      exact henv (by simp only [env, hn, if_false])
    have hpD : val (X := X) p ∣ Dprod X s t := Finset.dvd_prod_of_mem _ hp
    exact @lineP_eq _ ⟨site_prime X p⟩ _ _ (X.Zz.primitive _ (pos s).2) (X.Zz.primitive _ (pos t).2)
      (dvd_trans (by exact_mod_cast hpD) hD)
  · exact absurd rfl h

lemma vNonneg : ∀ i, 0 ≤ (setup X).V i := fun i =>
  Finset.sum_nonneg (fun p _ => by positivity)

lemma n_eq (q : Site X) : (n (setup X) q : ℝ) = val (X := X) q + 1 := by
  haveI : NeZero q.2.1 := ⟨(site_prime X q).ne_zero⟩
  have : n (setup X) q = val (X := X) q + 1 := by
    refine (@Nat.card_eq_fintype_card _ ((setup X).fL q)).symm.trans ?_
    change Nat.card (Option (ZMod q.2.1)) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
    rfl
  exact_mod_cast this

lemma band_sum (i : Fin X.K) (g : ℕ → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i), g (val (X := X) q) =
      ∑ p ∈ P X i, g p := by
  refine Finset.sum_bij (fun q _ => val (X := X) q) ?_ ?_ ?_ ?_
  · rintro ⟨j, p, hp⟩ hq
    have hq' : j = i := (Finset.mem_filter.1 hq).2
    subst hq'
    exact hp
  · intro q₁ hq₁ q₂ hq₂ he
    have h1 : q₁.1 = i := (Finset.mem_filter.1 hq₁).2
    have h2 : q₂.1 = i := (Finset.mem_filter.1 hq₂).2
    obtain ⟨i₁, p₁, hp₁⟩ := q₁
    obtain ⟨i₂, p₂, hp₂⟩ := q₂
    simp only at h1 h2 he
    subst h1 h2
    simp only [val] at he
    subst he
    rfl
  · intro p hp
    exact ⟨⟨i, p, hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro q _
    rfl

lemma nuSum' (i : Fin X.K) :
    ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i), nu (setup X) q ≤ 1 := by
  have hV0 : 0 ≤ Vb X i := Finset.sum_nonneg (fun p _ => by positivity)
  have hterm : ∀ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i),
      nu (setup X) q ≤ (Vb X i)⁻¹ * (1 / (val (X := X) q : ℝ)) := by
    intro q hq
    have hb : q.1 = i := (Finset.mem_filter.1 hq).2
    have hpos : (0 : ℝ) < val (X := X) q := by exact_mod_cast (site_prime X q).pos
    unfold nu
    rw [n_eq X q]
    change (Vb X q.1 * ((val (X := X) q : ℝ) + 1))⁻¹ ≤ _
    rw [hb]
    rcases hV0.lt_or_eq with hV | hV
    · rw [mul_inv, one_div]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos (by linarith)) (inv_nonneg.2 hV.le)
    · rw [← hV]
      simp
  calc ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i), nu (setup X) q
      ≤ ∑ q ∈ Finset.univ.filter (fun q : Site X => q.1 = i),
          (Vb X i)⁻¹ * (1 / (val (X := X) q : ℝ)) := Finset.sum_le_sum hterm
    _ = (Vb X i)⁻¹ * Vb X i := by
        rw [← Finset.mul_sum, band_sum X i (fun p => 1 / (p : ℝ))]
        rfl
    _ ≤ 1 := by
        rcases hV0.lt_or_eq with hV | hV
        · rw [inv_mul_cancel₀ hV.ne']
        · rw [← hV]
          simp

lemma nuSum : ∀ i, ∑ p ∈ Finset.univ.filter (fun p => (setup X).band p = i), nu (setup X) p ≤ 1 :=
  fun i => nuSum' X i

/-- The constant of (eq:dirtynorm) at `B = KR`, as `DirtyNorm` states it. -/
noncomputable def Cdirty (f v0 ηm ψm L A0 Cc Ct Cx : ℝ) (R : ℕ) : ℝ :=
  (16 * ηm ^ 2 * ψm * (max 1 v0⁻¹) ^ X.K * Real.sqrt ((X.K : ℝ) + 1) + 16 * (2 * Ct + 1) * Cc + Cx) *
    (Real.sqrt (((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
        ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ))) +
      ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f ^ (-(1 / 2 : ℝ)) + k.Y ^ (-(0.05 : ℝ))))

lemma sum_masks {K : ℕ} (x y : ℝ) :
    (∑ St : Finset (Fin K), ∑ I : Finset (Fin K), (if St = ∅ ∧ I = ∅ then x else y)) =
      x + ((2 ^ K) ^ 2 - 1) * y := by
  have key : ∀ c : ℝ,
      (∑ St : Finset (Fin K), ∑ I : Finset (Fin K), if St = ∅ ∧ I = ∅ then c else 0) = c := by
    intro c
    rw [Fintype.sum_eq_single (∅ : Finset (Fin K))
        (fun St hS => Finset.sum_eq_zero (fun I _ => by simp [hS])),
      Fintype.sum_eq_single (∅ : Finset (Fin K)) (fun I hI => by simp [hI])]
    simp
  have h : ∀ St I : Finset (Fin K), (if St = ∅ ∧ I = ∅ then x else y) =
      y + (if St = ∅ ∧ I = ∅ then x - y else 0) := by
    intro St I
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, key, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Theorem thm:moment with explicit constants, for the paper's data, conditional on lem:clean and
on the comparison bounds of lem:dirty for nonempty masks.** -/
theorem moment_bound (f v0 ηm ψm L A0 Cc Ct Cx cClean : ℝ) (R : ℕ)
    (hBand : BandHyp X) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 1 ≤ k.Y) (hL : 0 < L) (hCt : 0 ≤ Ct) (hCx : 0 ≤ Cx)
    (hcc : ∀ (z z' : Vec) (Dd a b : ℕ), ‖PsiComp k z z' Dd a b‖ ≤ Cc * L ^ (3 * A0) / k.Y)
    (hct : ∀ (z z' : Vec) (Dd a b : ℕ), PsiComp k z z' Dd a b ≠ 0 →
      |((det z z' / Dd : ℤ) : ℝ)| ≤ Ct * k.Y)
    (hB : 1 ≤ X.K * R)
    (heps : ((X.K * R : ℕ) : ℝ) * (((X.J : ℝ) + 1) ^ X.K)⁻¹ +
      ((X.K * R : ℕ) : ℝ) ^ X.K * f ^ (-(1 / 4 : ℝ)) ≤ (X.K : ℝ) + 1)
    (hcompF : ∀ (St I : Finset (Fin X.K)), I.Nonempty → ∀ t : QuadB (setup X) (X.K * R),
      colW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) t ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hcompBk : ∀ (St I : Finset (Fin X.K)), St.Nonempty → ∀ s : QuadB (setup X) (X.K * R),
      rowW (setup X) (MB (setup X) (AAAof (setup X) (Good X k) (kComp X k)) St I (X.K * R)) s ≤
        Cx * ((X.K * R : ℕ) : ℝ) ^ X.K * L ^ (3 * A0) * (f⁻¹ + k.Y ^ (-(0.1 : ℝ))))
    (hclean : IsBound (MB (setup X) (AAA X k) ∅ ∅ (X.K * R)) cClean) :
    ‖moment (setup X) (AAA X k) R‖ ≤
      (cClean + ((2 ^ X.K) ^ 2 - 1) * Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R) ^ (2 * R) := by
  have hdirty := AuditDirty.dirtyNorm X k f v0 ηm ψm L A0 Cc Ct Cx (Good X k) hBand hv0 hV hf hw hη hψ
    (fun s hs => hs.2) hY hL hCt hCx hcc hct (X.K * R) hB heps hcompF hcompBk
  have hroot := AuditT23.root (setup X) (AAA X k) (linesAgree X k) (joinedSupport X k) (vNonneg X)
    (nuSum X) R (fun St I => if St = ∅ ∧ I = ∅ then cClean else Cdirty X k f v0 ηm ψm L A0 Cc Ct Cx R)
    (by
      intro St I
      by_cases h : St = ∅ ∧ I = ∅
      · rw [if_pos h, h.1, h.2]
        exact hclean
      · rw [if_neg h]
        exact hdirty St I h)
  rwa [sum_masks] at hroot

end AuditCompose

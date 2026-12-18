import AuditMainCompose
import NV342C
import Align324

/-!
Outside audit of Main, part 3: joint non-vacuity of `AuditMainCompose.eq_main` and
`AuditMainCompose.lww_corollary` at arbitrarily large `L`.

For every choice of the fixed data allowed by each theorem (any `K ≥ 1`, `A_0`, `C`, `ϑ`, `c_Y`, `c_ϑ`, and
any `v_0 ∈ (0, 1/2]`; for the corollary any `G`, `A_0 > G+3`, `K > 200(G+3)`), and every threshold, there is an
instance above the threshold where every hypothesis of the theorem holds at once: `K` disjoint bands of primes
above `f` (Mathlib's blocks `k ≤ p ≤ 4^(π(k-1)+1)` with `∑ 1/p ≥ 1/2`, so `V_i ≥ 1/2 ≥ v_0`), `w_i = log f`,
`J` and `R` as M2's non-vacuity (resp. the [LWW] parameters) provide, a kernel with the large `Y` that M2NonVac
(resp. M3NonVac) provides, `η = 1_{[1,4]}`, ψ₁ Clean's C^∞ bump with its Fourier representation, and
`cmp = cmpM1`. The position set `Zz` and companions `W` are Clean's NV342 ones (they do not depend on
the bands, `K` or `J`). Both instances have `J ≥ 1` (stated) and `L` above any threshold, which removes the
`J = 0`, `L = 1` part of the clean audit's limit. They keep `d_0 = 1` (so only `D = 1` occurs) and NV342's
position set; and they do not show `M_R ≠ 0`.
-/

open Reg Count Dirty

namespace AuditMainNonVac

/-- The top of Mathlib's block. -/
def top (k : ℕ) : ℕ := (4 ^ (k.primesBelow.card + 1)).succ

/-- Mathlib's block of primes `k ≤ p < top k` (`one_half_le_sum_primes_ge_one_div`). -/
def blockSet (k : ℕ) : Finset ℕ := (top k).primesBelow \ k.primesBelow

lemma mem_blockSet {k p : ℕ} (h : p ∈ blockSet k) : p.Prime ∧ k ≤ p ∧ p < top k := by
  unfold blockSet at h
  rw [Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at h
  obtain ⟨⟨hlt, hp⟩, hn⟩ := h
  refine ⟨hp, ?_, hlt⟩
  by_contra hc
  exact hn ⟨by omega, hp⟩

lemma half_le (k : ℕ) : (1 / 2 : ℝ) ≤ ∑ p ∈ blockSet k, (1 : ℝ) / p := by
  unfold blockSet top
  exact one_half_le_sum_primes_ge_one_div k

/-- Starting points of successive blocks. -/
def kseq (k0 : ℕ) : ℕ → ℕ
  | 0 => k0
  | n + 1 => top (kseq k0 n) + kseq k0 n

lemma kseq_mono (k0 : ℕ) : Monotone (kseq k0) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_left _ _

lemma lt_of_lt {k0 i j : ℕ} (hij : i < j) {p q : ℕ} (hp : p ∈ blockSet (kseq k0 i))
    (hq : q ∈ blockSet (kseq k0 j)) : p < q := by
  have h1 := (mem_blockSet hp).2.2
  have h2 := (mem_blockSet hq).2.1
  have h3 : kseq k0 (i + 1) ≤ kseq k0 j := kseq_mono k0 hij
  have h4 : kseq k0 (i + 1) = top (kseq k0 i) + kseq k0 i := rfl
  omega

/-- The paper's data with `K` disjoint prime bands above `f`, `w_i = log f`, and NV342's positions. -/
noncomputable def Xn (K J : ℕ) (f : ℝ) : Data where
  K := K
  J := J
  band := fun i => blockSet (kseq (⌊f⌋₊ + 1) i)
  w := fun _ => Real.log f
  ρ := (1 : ℝ) / 2
  Zz := NV342.Zz
  W := NV342.W

lemma bandHyp (K J : ℕ) (f : ℝ) (hf : 0 < f) : BandHyp (Xn K J f) := by
  refine ⟨?_, ?_⟩
  · intro i p hp
    obtain ⟨hpr, hk, -⟩ := mem_blockSet hp
    refine ⟨hpr, ?_⟩
    have h0 : ⌊f⌋₊ + 1 ≤ kseq (⌊f⌋₊ + 1) i := kseq_mono _ (Nat.zero_le _)
    have h1 : ((⌊f⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans h0 hk
    show Real.exp (Real.log f) < p
    rw [Real.exp_log hf]
    push_cast at h1
    linarith [Nat.lt_floor_add_one f]
  · intro i j hij
    rw [Finset.disjoint_left]
    intro p hp hq
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact lt_irrefl p (lt_of_lt h hp hq)
    · exact lt_irrefl p (lt_of_lt h hq hp)

lemma vb (K J : ℕ) (f : ℝ) (i : Fin (Xn K J f).K) : (1 / 2 : ℝ) ≤ Vb (Xn K J f) i := by
  show (1 / 2 : ℝ) ≤ ∑ p ∈ (blockSet (kseq (⌊f⌋₊ + 1) (i : ℕ))).filter Nat.Prime, (1 : ℝ) / p
  rw [Finset.filter_true_of_mem fun p hp => (mem_blockSet hp).1]
  exact half_le _

/-- A kernel with scale `Y`, `η = 1_{[1,4]}`, the C^∞ bump, and `cmp = cmpM1 L A_0 Y`. -/
noncomputable def kn (Y L A0 : ℝ) : Kern where
  Y := Y
  d0 := 1
  η := fun x => if 1 ≤ x ∧ x ≤ 4 then 1 else 0
  ψ1 := CompactWitness.psi
  cmp := cmpM1 L A0 Y

lemma eta_bound (Y L A0 : ℝ) : ∀ x, |(kn Y L A0).η x| ≤ 1 := by
  intro x
  show |(if 1 ≤ x ∧ x ≤ 4 then (1 : ℝ) else 0)| ≤ 1
  split_ifs <;> norm_num

lemma eta_supp (Y L A0 : ℝ) : ∀ x, (x < 1 ∨ 4 < x) → (kn Y L A0).η x = 0 := by
  intro x hx
  show (if 1 ≤ x ∧ x ≤ 4 then (1 : ℝ) else 0) = 0
  rw [if_neg]
  rintro ⟨h1, h4⟩
  rcases hx with h | h <;> linarith

/-- Every hypothesis of `eq_main` holds jointly above every threshold. -/
theorem eqMain_nonvac (K : ℕ) (A0 C θ cY cθ v0 : ℝ) (hK : 1 ≤ K) (hA0 : 0 < A0) (hC : 0 < C)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hcY : 0 < cY) (hcθ : 0 < cθ) (hv0' : v0 ≤ 1 / 2) :
    ∃ (ηm ψm T0 G0 G1 : ℝ), ∀ L0 : ℝ, ∃ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K ∧ 1 ≤ X.J ∧ L0 ≤ L ∧ 1 ≤ R ∧ (R : ℝ) ≤ L ^ C ∧ (R : ℝ) * (((X.J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
      L ^ (4 * C * K + 1) ≤ f ∧ 1 ≤ k.Y ∧ f ≤ cY * k.Y ∧ Real.log k.Y ≤ cθ * L ^ θ ∧
      k.cmp = cmpM1 L A0 k.Y ∧ BandHyp X ∧ (∀ i, v0 ≤ Vb X i) ∧ (∀ i, Real.log f ≤ X.w i) ∧
      (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧
      (∀ x, T0 < |x| → k.ψ1 x = 0) ∧ Clean.PsiRep k.ψ1 g G0 G1 ∧ k.ψ1 = CompactWitness.psi := by
  obtain ⟨ψm, T0, G0, G1, g, hψb, hψs, hrep, -, -, -, -⟩ := Rev324.psi_conjuncts (kn 1 0 0) rfl
  refine ⟨1, ψm, T0, G0, G1, ?_⟩
  intro L0
  obtain ⟨L, f, Y, J, R, -, hLs, hL0, hR, hRL, hq, hfL, hY, hfY, hlogY, -, -⟩ :=
    AuditMain.m2NonVac.2 K A0 C θ cY cθ 1 0 hK hA0 hC hθ0 hθ1 hcY hcθ one_pos le_rfl L0 (max L0 1)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hLs
  have hexp : (0 : ℝ) ≤ 4 * C * K + 1 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (Nat.cast_nonneg _)) zero_le_one
  have hf : 0 < f := lt_of_lt_of_le one_pos (le_trans (Real.one_le_rpow hL1 hexp) hfL)
  -- J + 1 in place of M2NonVac's J keeps `R (J+1)^{-K} ≤ 1` and gives `1 ≤ X.J`.
  have hq' : (R : ℝ) * ((((Xn K (J + 1) f).J : ℝ) + 1) ^ K)⁻¹ ≤ 1 := by
    show (R : ℝ) * ((((J + 1 : ℕ) : ℝ) + 1) ^ K)⁻¹ ≤ 1
    have h0 : (0 : ℝ) < ((J : ℝ) + 1) ^ K := by positivity
    have hJ1 : ((J : ℝ) + 1) ^ K ≤ (((J + 1 : ℕ) : ℝ) + 1) ^ K :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) K
    calc (R : ℝ) * ((((J + 1 : ℕ) : ℝ) + 1) ^ K)⁻¹ ≤ (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ h0 hJ1) (Nat.cast_nonneg _)
      _ ≤ 1 := hq
  exact ⟨Xn K (J + 1) f, kn Y L A0, L, f, g, R, rfl, Nat.le_add_left 1 J, hL0, hR, hRL, hq', hfL,
    hY, hfY, hlogY, rfl, bandHyp K (J + 1) f hf, fun i => le_trans hv0' (vb K (J + 1) f i),
    fun _ => le_rfl, eta_bound Y L A0, hψb, eta_supp Y L A0, hψs, hrep, rfl⟩

/-- Every hypothesis of `lww_corollary` holds jointly above every threshold, at the parameters of [LWW]. -/
theorem corollary_nonvac (K : ℕ) (A0 cY cθ v0 : ℝ) (hcY : 0 < cY) (hcθ : 0 < cθ)
    (hv0' : v0 ≤ 1 / 2) :
    ∃ (ηm ψm T0 G0 G1 : ℝ), ∀ Lstar : ℝ, ∃ (X : Data) (k : Kern) (L f : ℝ) (g : ℝ → ℂ) (R : ℕ),
      X.K = K ∧ 1 ≤ X.J ∧ Lstar ≤ L ∧ f = Real.exp (L ^ (1 / 10 : ℝ)) ∧ X.J = ⌊L ^ (0.01 : ℝ)⌋₊ ∧
      R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ ∧ 1 ≤ k.Y ∧ f ≤ cY * k.Y ∧ Real.log k.Y ≤ cθ * L ^ (1 / 5 : ℝ) ∧
      k.cmp = cmpM1 L A0 k.Y ∧ BandHyp X ∧ (∀ i, v0 ≤ Vb X i) ∧ (∀ i, Real.log f ≤ X.w i) ∧
      (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧ (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧
      (∀ x, T0 < |x| → k.ψ1 x = 0) ∧ Clean.PsiRep k.ψ1 g G0 G1 ∧ k.ψ1 = CompactWitness.psi := by
  obtain ⟨ψm, T0, G0, G1, g, hψb, hψs, hrep, -, -, -, -⟩ := Rev324.psi_conjuncts (kn 1 0 0) rfl
  refine ⟨1, ψm, T0, G0, G1, ?_⟩
  intro Lstar
  obtain ⟨L3, h3⟩ := AuditMain.m3.2.2.2 cY cθ hcY hcθ
  set L : ℝ := max (max Lstar L3) 1 with hLdef
  have hL3 : L3 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLs : Lstar ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL1 : 1 ≤ L := le_max_right _ _
  obtain ⟨Y, hY, hfY, hlogY⟩ := h3 L hL3
  have hJ1 : 1 ≤ ⌊L ^ (0.01 : ℝ)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1 (by norm_num))
  exact ⟨Xn K ⌊L ^ (0.01 : ℝ)⌋₊ (Real.exp (L ^ (1 / 10 : ℝ))), kn Y L A0, L,
    Real.exp (L ^ (1 / 10 : ℝ)), g, ⌈L ^ (1 / 2 : ℝ) / 2⌉₊, rfl, hJ1, hLs, rfl, rfl, rfl, hY, hfY,
    hlogY, rfl, bandHyp K _ _ (Real.exp_pos _), fun i => le_trans hv0' (vb K _ _ i), fun _ => le_rfl,
    eta_bound _ _ _, hψb, eta_supp _ _ _, hψs, hrep, rfl⟩

end AuditMainNonVac

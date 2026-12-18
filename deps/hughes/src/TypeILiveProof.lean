import TypeILive

/-!
# Proof of `TypeILive.Live` (TypeI, node n21)

Fresh namespace `TypeILiveProof`. Imports the frozen `TypeILive` by name; no definition of the frozen
files is restated.

* `LiveInst`: one-prime bands `{p_i}` at `K0` distinct primes `p_i > B = ⌈F⌉₊ + ⌈1/v1⌉₊ + |ν| + 3`
 (`Nat.nth` of the primes above `B`), `N0 = ∏ p_i`, `ξ = γ = 1` (so `Fb N = [N0 ∣ N]`),
 `q = N0 - ν ≥ 4` (coprime to `ν` and to `N0`).
 (ap) `y = q`, the term `N = N0`.
 (ls) modulus `q`, a character `χ` mod `q` with `χ(-1) ≠ 1` (so conductor `≥ 2`),
 `R = cond χ / 2`, `lo = hi = N0`.
 (tI) `R0 = 1`, `W = 1_{y = q}`, `lo = hi = N0`: `TLeft = 1`, `TMain = 1/φ(q)`, `φ(q) ≠ 1`.
* `LivePaper`: monotonicity of the `w_i`, and Bertrand's postulate for nonemptiness.
-/

namespace TypeILiveProof

open Dirty TypeI Finset Filter

/-! ### Generalities -/

/-- `τ_k(n) ≥ 1` for `k ≥ 1`, `n ≥ 1`. -/
theorem tau_ge_one (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) : 1 ≤ TypeI.tau k n := by
  unfold TypeI.tau
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [ArithmeticFunction.zeta_apply, show n ≠ 0 by omega]
    · rw [pow_succ, ArithmeticFunction.mul_apply]
      have hmem : (n, 1) ∈ n.divisorsAntidiagonal := by
        simp [Nat.mem_divisorsAntidiagonal]; omega
      calc 1 ≤ (ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) n *
              ArithmeticFunction.zeta 1 := by
            simpa [ArithmeticFunction.zeta_apply] using ih hk'
        _ ≤ _ := Finset.single_le_sum (f := fun x : ℕ × ℕ =>
              (ArithmeticFunction.zeta ^ k : ArithmeticFunction ℕ) x.1 *
                ArithmeticFunction.zeta x.2) (fun _ _ => Nat.zero_le _) hmem

/-- A character mod `m ≥ 3` with conductor `≥ 2`. -/
theorem exists_char_cond_ge_two (m : ℕ) (hm : 3 ≤ m) :
    ∃ χ : DirichletCharacter ℂ m, 2 ≤ χ.conductor := by
  have : NeZero m := ⟨by omega⟩
  have hne : (-1 : ZMod m) ≠ 1 := by
    have : Fact (2 < m) := ⟨by omega⟩
    exact ZMod.neg_one_ne_one
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hne
  refine ⟨χ, ?_⟩
  have h1 : χ ≠ 1 := by
    rintro rfl
    exact hχ (MulChar.one_apply isUnit_one.neg)
  have h2 : χ.conductor ≠ 1 := fun h => h1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have h3 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  omega

/-! ### One-prime bands -/

/-- The position set `{e1}` at `ρ = 0`. -/
def pts : Count.PositionSet 0 where
  points := {Count.e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    simp [Count.Primitive, Count.e1]
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz hz'
    norm_num [Count.tau, Count.e1]

/-- The companion `(0, 1)` of `e1`. -/
def comp : Count.CompanionChoice pts where
  w := fun _ => (0, 1)
  det_one := by
    intro z
    have hz : z.val = Count.e1 := Finset.mem_singleton.mp z.2
    rw [hz]
    decide

/-- The data with the one-prime bands `{p i}`. -/
def mkData (K : ℕ) (p : Fin K → ℕ) : Data where
  K := K
  J := 0
  band := fun i => {p i}
  w := fun _ => 0
  ρ := 0
  Zz := pts
  W := comp

theorem P_mkData (K : ℕ) (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (i : Fin (mkData K p).K) :
    P (mkData K p) i = {p i} := by
  show ({p i} : Finset ℕ).filter Nat.Prime = {p i}
  rw [Finset.filter_singleton, ite_eq_left (hp i)]

theorem mem_P_mkData (K : ℕ) (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (i : Fin (mkData K p).K)
    (x : ℕ) : x ∈ P (mkData K p) i ↔ x = p i := by
  rw [P_mkData K p hp i, Finset.mem_singleton]

theorem Vb_mkData (K : ℕ) (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (i : Fin (mkData K p).K) :
    Vb (mkData K p) i = 1 / (p i : ℝ) := by
  unfold Vb
  rw [P_mkData K p hp i, Finset.sum_singleton]

/-- `Fb` of one-prime bands: `𝔉(N) = ξ(N0) γ(N/N0)` if `N0 = ∏ p_i` divides `N`, else `0`. -/
theorem Fb_mkData (K : ℕ) (p : Fin K → ℕ) (hp : ∀ i, (p i).Prime) (ξ γ : ℕ → ℂ) (N : ℕ) :
    Fb (mkData K p) ξ γ N =
      if (∏ i, p i) ∣ N then ξ (∏ i, p i) * γ (N / ∏ i, p i) else 0 := by
  have hmem : ∀ i : Fin (mkData K p).K, p i ∈ P (mkData K p) i := fun i =>
    (mem_P_mkData K p hp i _).mpr rfl
  have hval : ∀ (a : (i : Fin (mkData K p).K) → {x : ℕ // x ∈ P (mkData K p) i})
      (i : Fin (mkData K p).K), (a i).1 = p i := fun a i =>
    (mem_P_mkData K p hp i _).mp (a i).2
  have : Subsingleton ((i : Fin (mkData K p).K) → {x : ℕ // x ∈ P (mkData K p) i}) :=
    ⟨fun a b => funext fun i => Subtype.ext ((hval a i).trans (hval b i).symm)⟩
  unfold Fb
  rw [Fintype.sum_subsingleton _ (fun i => ⟨p i, hmem i⟩)]
  rfl

/-! ### `LiveInst` -/

theorem liveInst : TypeILive.LiveInst := by
  intro K0 k θ cA v1 F ν hK0 hk hθ0 hθ1 hcA hv1 hF hν
  -- the threshold and the primes
  set a : ℕ := ν.natAbs with ha_def
  have ha : 0 < a := Int.natAbs_pos.mpr hν
  set B : ℕ := ⌈F⌉₊ + ⌈1 / v1⌉₊ + a + 3 with hB
  set S : ℕ → Prop := fun n => n.Prime ∧ B < n with hS
  have hSinf : (Set.ofPred S).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max b B + 1)
    exact ⟨r, ⟨hrp, by omega⟩, by omega⟩
  set pr : Fin K0 → ℕ := fun i => Nat.nth S i with hpr
  have hprS : ∀ i, S (pr i) := fun i => Nat.nth_mem_of_infinite hSinf i
  have hpp : ∀ i, (pr i).Prime := fun i => (hprS i).1
  have hpB : ∀ i, B < pr i := fun i => (hprS i).2
  have hpinj : Function.Injective pr := by
    intro i j h
    exact Fin.ext (Nat.nth_injective hSinf h)
  -- consequences of `p > B`
  have hpF : ∀ i, F < (pr i : ℝ) := by
    intro i
    have h1 : F ≤ (⌈F⌉₊ : ℝ) := Nat.le_ceil F
    have h2 : (⌈F⌉₊ : ℝ) < (pr i : ℝ) := by exact_mod_cast (show ⌈F⌉₊ < pr i by have := hpB i; omega)
    linarith
  have hpv : ∀ i, 1 / v1 < (pr i : ℝ) := by
    intro i
    have h1 : 1 / v1 ≤ (⌈1 / v1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / v1⌉₊ : ℝ) < (pr i : ℝ) := by
      exact_mod_cast (show ⌈1 / v1⌉₊ < pr i by have := hpB i; omega)
    linarith
  have hpa : ∀ i, a + 3 < pr i := fun i => by have := hpB i; omega
  -- `N0`
  set N0 : ℕ := ∏ i, pr i with hN0
  have hN0pos : 0 < N0 := Finset.prod_pos fun i _ => (hpp i).pos
  have hpN0 : ∀ i, pr i ≤ N0 := fun i =>
    Nat.le_of_dvd hN0pos (Finset.dvd_prod_of_mem pr (Finset.mem_univ i))
  have hN0a : a + 4 ≤ N0 := by
    have := hpa ⟨0, hK0⟩
    have := hpN0 ⟨0, hK0⟩
    omega
  have hN0cop : Nat.Coprime N0 a := by
    apply Nat.Coprime.prod_left
    intro i _
    rw [Nat.Prime.coprime_iff_not_dvd (hpp i)]
    intro hd
    have := Nat.le_of_dvd ha hd
    have := hpa i
    omega
  -- `q = N0 - ν`
  have hqpos : 0 ≤ (N0 : ℤ) - ν := by omega
  set q : ℕ := ((N0 : ℤ) - ν).toNat with hq_def
  have hq : (q : ℤ) = (N0 : ℤ) - ν := Int.toNat_of_nonneg hqpos
  have hq4 : 4 ≤ q := by omega
  have hmodq : ((N0 : ℕ) : ℤ) ≡ ν [ZMOD ((q : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by rw [hq]; ring⟩
  have hIcopZ : IsCoprime (N0 : ℤ) ν := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hN0cop
  have hqa : Nat.Coprime q a := by
    have h := hIcopZ.add_mul_left_left (-1)
    rw [show (N0 : ℤ) + ν * -1 = (q : ℤ) by rw [hq]; ring, Int.isCoprime_iff_gcd_eq_one,
      Int.gcd_eq_natAbs, Int.natAbs_natCast] at h
    exact h
  have hqN0 : Nat.Coprime q N0 := by
    have h := (hIcopZ.symm.neg_left).add_mul_left_left 1
    rw [show -ν + (N0 : ℤ) * 1 = (q : ℤ) by rw [hq]; ring, Int.isCoprime_iff_gcd_eq_one,
      Int.gcd_natCast_natCast] at h
    exact h
  -- the large-`x` conditions
  have E1 : ∀ᶠ x : ℝ in atTop, (N0 : ℝ) ≤ cA * x :=
    (tendsto_id.const_mul_atTop hcA).eventually_ge_atTop _
  have E2 : ∀ᶠ x : ℝ in atTop, (q : ℝ) ≤ x ^ (9 / 20 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have E3 : ∀ᶠ x : ℝ in atTop, (N0 : ℝ) ≤ Real.exp (Real.log x ^ θ) :=
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hθ0).comp Real.tendsto_log_atTop)).eventually_ge_atTop _
  have E4 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (E1.and (E2.and (E3.and E4)))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx0 x hx
  -- the floor `Q`
  have hqQ : q ≤ ⌊x ^ (9 / 20 : ℝ)⌋₊ := Nat.le_floor hx2
  -- `Fb` with `ξ = γ = 1`
  have hFb : ∀ N, Fb (mkData K0 pr) (fun _ => 1) (fun _ => 1) N = if N0 ∣ N then 1 else 0 := by
    intro N
    rw [Fb_mkData K0 pr hpp, ← hN0]
    simp
  have hFb0 : Fb (mkData K0 pr) (fun _ => 1) (fun _ => 1) N0 = 1 := by
    rw [hFb, ite_eq_left (dvd_refl _)]
  refine ⟨mkData K0 pr, rfl, ⟨hF.le, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- disjoint
    intro i j hij
    rw [P_mkData K0 pr hpp, P_mkData K0 pr hpp, Finset.disjoint_singleton]
    exact fun h => hij (hpinj h)
  · -- `F < p ≤ exp(L^θ)`
    intro i p hp
    rw [P_mkData K0 pr hpp, Finset.mem_singleton] at hp
    subst hp
    refine ⟨hpF i, ?_⟩
    have : (pr i : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hpN0 i
    linarith
  · -- nonempty
    intro i
    rw [P_mkData K0 pr hpp]
    exact Finset.singleton_nonempty _
  · -- `V_i ≤ v1`
    intro i
    rw [Vb_mkData K0 pr hpp]
    have hp0 : (0 : ℝ) < pr i := by exact_mod_cast (hpp i).pos
    rw [div_le_iff₀ hp0]
    have := hpv i
    rw [div_lt_iff₀ hv1] at this
    linarith
  · -- no band prime divides `ν`
    intro i p hp
    rw [P_mkData K0 pr hpp, Finset.mem_singleton] at hp
    subst hp
    intro hd
    have := Nat.le_of_dvd ha (Int.natCast_dvd.mp hd)
    have := hpa i
    omega
  · -- (ap)
    refine ⟨fun _ => 1, fun _ => 1, q, fun _ => by simp, fun _ => by simp, by omega,
      hx2, ?_⟩
    apply Finset.sum_pos' (fun _ _ => norm_nonneg _)
    refine ⟨N0, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hN0pos, Nat.le_floor hx1⟩, hmodq⟩
    · rw [hFb0]; simp
  · -- (ls)
    obtain ⟨χ, hχ⟩ := exists_char_cond_ge_two (q - 1 + 1) (by omega)
    have hq1 : q - 1 + 1 = q := by omega
    have hcop : Nat.Coprime N0 (q - 1 + 1) := by rw [hq1]; exact hqN0.symm
    have hc0 : (2 : ℝ) ≤ (χ.conductor : ℝ) := by exact_mod_cast hχ
    refine ⟨(χ.conductor : ℝ) / 2, fun _ => 1, fun _ => 1, N0, N0, by linarith,
      fun _ => by simp, fun _ => by simp, hN0pos, hx1, ?_⟩
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    · refine ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply mul_pos
      · apply one_div_pos.mpr
        exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos _)
      · apply Finset.sum_pos' (fun _ _ => norm_nonneg _)
        refine ⟨χ, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by linarith, by linarith⟩
        · rw [Finset.Icc_self, Finset.sum_singleton, hFb0, one_mul, norm_pos_iff]
          exact ((ZMod.unitOfCoprime N0 hcop).isUnit.map χ).ne_zero
  · -- (tI)
    refine ⟨1, fun _ => 1, fun _ => 1, fun y => if y = q then 1 else 0, N0, N0, le_rfl,
      Real.one_le_rpow hF.le (by norm_num), fun _ => by simp, fun _ => by simp, hN0pos, hx1,
      ?_, ?_, ?_⟩
    · intro y hy
      have : y = q := by
        by_contra h
        exact hy (ite_eq_right h)
      rw [this]; exact hqa
    · intro y
      have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
      by_cases hy : y = q
      · subst hy
        dsimp only
        rw [ite_eq_left rfl, norm_one]
        have ht : (1 : ℝ) ≤ (TypeI.tau k q : ℝ) := by exact_mod_cast tau_ge_one k q hk (by omega)
        have hl : (1 : ℝ) ≤ Real.log x ^ (k : ℝ) := Real.one_le_rpow hx4 (Nat.cast_nonneg k)
        nlinarith
      · dsimp only
        rw [ite_eq_right hy, norm_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL0 _)
    · -- `TLeft = 1`, `TMain = 1/φ(q)`
      have hTL : TLeft (mkData K0 pr) ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => if y = q then 1 else 0) ν
          (fun _ => 1) (fun _ => 1) N0 N0 = 1 := by
        unfold TLeft
        dsimp only
        rw [Finset.sum_eq_single_of_mem q (Finset.mem_Icc.mpr ⟨by omega, hqQ⟩)]
        · rw [ite_eq_left rfl, one_mul, Finset.Icc_self, Finset.filter_singleton, ite_eq_left hmodq,
            Finset.sum_singleton, hFb0]
        · intro b _ hb
          rw [ite_eq_right hb, zero_mul]
      have hVr : Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => if y = q then 1 else 0) (0 + 1) N0 =
          1 / ((q.totient : ℝ) : ℂ) := by
        unfold Vr
        dsimp only
        rw [Finset.sum_eq_single_of_mem q]
        · rw [ite_eq_left rfl]
        · rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hqQ⟩, one_dvd _, hqN0⟩
        · intro b _ hb
          rw [ite_eq_right hb, zero_div]
      have hTM : TMain (mkData K0 pr) ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => if y = q then 1 else 0) ν
          (fun _ => 1) (fun _ => 1) N0 N0 1 = 1 / ((q.totient : ℝ) : ℂ) := by
        classical
        unfold TMain
        rw [Nat.floor_one, Finset.sum_range_one]
        have : Subsingleton (ZMod (0 + 1)) := (inferInstance : Subsingleton (ZMod 1))
        rw [Finset.sum_eq_single_of_mem (1 : DirichletCharacter ℂ (0 + 1))]
        · rw [Finset.Icc_self, Finset.sum_singleton, hFb0, hVr,
            MulChar.one_apply (isUnit_of_subsingleton _),
            MulChar.one_apply (isUnit_of_subsingleton _)]
          simp
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, DirichletCharacter.isPrimitive_one_level_one⟩
        · intro b _ hb
          exact absurd (DirichletCharacter.level_one b) hb
      rw [hTL, hTM]
      intro h
      have hφ : ((q.totient : ℝ) : ℂ) = 1 := by
        rw [one_div] at h
        exact inv_eq_one.mp h.symm
      have h1 : q.totient = 1 := by exact_mod_cast hφ
      rcases Nat.totient_eq_one_iff.mp h1 with h | h <;> omega

/-! ### `LivePaper` -/

theorem livePaper : TypeILive.LivePaper := by
  intro c θ Cflat x X hc hC hx hPB
  obtain ⟨hband, hcons, hlow, hup⟩ := hPB
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at this
  have hLL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  have hw0 : ∀ i, 0 ≤ X.w i := fun i => le_trans (mul_nonneg hC hLL) (hlow i)
  -- monotonicity of the `w_i`
  have hstep : ∀ d : ℕ, ∀ i j : Fin X.K, (j : ℕ) = i + d → X.w i ≤ X.w j := by
    intro d
    induction d with
    | zero =>
      intro i j h
      rw [show j = i from Fin.ext (by omega)]
    | succ d ih =>
      intro i j h
      have hj' : (i : ℕ) + d < X.K := by omega
      have h1 := ih i ⟨(i : ℕ) + d, hj'⟩ rfl
      have h2 := hcons ⟨(i : ℕ) + d, hj'⟩ j (by simp; omega)
      have h3 : X.w ⟨(i : ℕ) + d, hj'⟩ ≤ 8 * c * X.w ⟨(i : ℕ) + d, hj'⟩ := by
        have := hw0 ⟨(i : ℕ) + d, hj'⟩
        nlinarith
      linarith
  have hsep : ∀ i j : Fin X.K, (i : ℕ) < j → c * X.w i ≤ X.w j := by
    intro i j hij
    have hi' : (i : ℕ) + 1 < X.K := by omega
    have h1 := hcons i ⟨(i : ℕ) + 1, hi'⟩ rfl
    have h2 := hstep ((j : ℕ) - (i + 1)) ⟨(i : ℕ) + 1, hi'⟩ j (by simp; omega)
    have h3 : c * X.w i ≤ 8 * c * X.w i := by
      have := hw0 i
      nlinarith
    linarith
  -- membership in a band
  have hmemP : ∀ i, ∀ p ∈ P X i,
      p.Prime ∧ Real.exp (X.w i) < p ∧ (p : ℝ) ≤ Real.exp (c * X.w i) := by
    intro i p hp
    unfold P at hp
    rw [Finset.mem_filter, hband i, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hlt, _, hexp⟩, hpp⟩ := hp
    refine ⟨hpp, hexp, ?_⟩
    have : p ≤ ⌊Real.exp (c * X.w i)⌋₊ := Nat.lt_succ_iff.mp hlt
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp this
  refine ⟨⟨Real.one_le_rpow hL hC, ?_, ?_⟩, ?_⟩
  · -- disjoint
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨_, hi1, hi2⟩ := hmemP i p hpi
    obtain ⟨_, hj1, hj2⟩ := hmemP j p hpj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := Real.exp_le_exp.mpr (hsep i j h)
      linarith
    · have := Real.exp_le_exp.mpr (hsep j i h)
      linarith
  · -- `L^{C♭} < p ≤ exp(L^θ)`
    intro i p hp
    obtain ⟨_, h1, h2⟩ := hmemP i p hp
    constructor
    · calc Real.log x ^ Cflat = Real.exp (Real.log (Real.log x) * Cflat) :=
            Real.rpow_def_of_pos (by linarith) _
        _ ≤ Real.exp (X.w i) := Real.exp_le_exp.mpr (by linarith [hlow i])
        _ < p := h1
    · exact h2.trans (Real.exp_le_exp.mpr (hup i))
  · -- nonempty, by Bertrand
    intro hw1 i
    have hw := hw1 i
    have he : 2 ≤ Real.exp (X.w i) := by
      have := Real.add_one_le_exp (X.w i)
      linarith
    have hn : ⌊Real.exp (X.w i)⌋₊ ≠ 0 := by
      have : 1 ≤ ⌊Real.exp (X.w i)⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, ?_⟩
    unfold P
    rw [Finset.mem_filter, hband i, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨?_, hp, (Nat.floor_lt (Real.exp_pos _).le).mp hnp⟩, hp⟩
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have h1 : (p : ℝ) ≤ 2 * (⌊Real.exp (X.w i)⌋₊ : ℝ) := by exact_mod_cast hp2n
    have h2 : (⌊Real.exp (X.w i)⌋₊ : ℝ) ≤ Real.exp (X.w i) := Nat.floor_le (Real.exp_pos _).le
    have h3 : 2 * Real.exp (X.w i) ≤ Real.exp (c * X.w i) := by
      have h4 : Real.exp (X.w i + X.w i) ≤ Real.exp (c * X.w i) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.exp_add] at h4
      nlinarith [Real.exp_pos (X.w i)]
    linarith

/-- Non-vacuity: `TypeILive.Live`. -/
theorem live : TypeILive.Live := ⟨liveInst, livePaper⟩

end TypeILiveProof

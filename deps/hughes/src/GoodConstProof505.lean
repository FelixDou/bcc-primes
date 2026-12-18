import RootGoodConst479

/-! Gate proof of n68 GoodConst.
Route: every atom `c < dZ (m ρ(r))` or `c ≤ dZ (m ρ(r))` of the two tests has an integer multiplier
`|m| ≤ N` and a threshold in the `K+1`-element set `Cfin`. For each `(m, c, σ)` the breakpoints
`{r ∈ window : m ρ(r) - σ c ∈ ℤ}` number at most `256 |ν| |m| + 1` (ρ is injective with
`|ρ r - ρ r'| ≤ 256 |ν| |r - r'|` on the τ-window, from `det(z, wc z) = 1`). On a slab free of all
breakpoints every atom is constant (IVT for the continuous `dZ ∘ (m ρ)`), hence so are both tests,
by congruence through their quantifiers (no reasoning about the sets `E` is needed). -/

namespace GoodConstProof505
open Reg Count Dirty Engine EngineRoot RootDecomp479

/-! ## `dZ` -/

lemma dZ_le (x y : ℝ) : dZ x ≤ |x - y| + dZ y := by
  unfold dZ
  calc |x - (round x : ℝ)| ≤ |x - ((round y : ℤ) : ℝ)| := round_le x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by ring_nf
    _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _

lemma dZ_cont : Continuous dZ := by
  have hL : LipschitzWith 1 dZ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    constructor
    · have := dZ_le y x
      rw [abs_sub_comm] at this
      linarith
    · have := dZ_le x y
      linarith
  exact hL.continuous

lemma dZ_eq (x c : ℝ) (h : dZ x = c) :
    (∃ j : ℤ, x - 1 * c = j) ∨ (∃ j : ℤ, x - (-1) * c = j) := by
  unfold dZ at h
  have hc : 0 ≤ c := h ▸ abs_nonneg _
  rcases (abs_eq hc).mp h with h1 | h1
  · left; exact ⟨round x, by linarith⟩
  · right; exact ⟨round x, by linarith⟩

/-! ## The root slope `ρ` -/

lemma rho_num (ν : ℤ) (z : Vec) (hz : Primitive z) (r r' : ℝ) :
    tau ((ν : ℝ) * r) (wc z) * tau ((ν : ℝ) * r') z - tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') (wc z) =
      -((ν : ℝ) * (r - r')) := by
  have hg := Int.gcd_eq_gcd_ab z.1 z.2
  have h1 : z.1 * Int.gcdA z.1 z.2 + z.2 * Int.gcdB z.1 z.2 = 1 := by
    rw [← hg]; exact_mod_cast hz
  have hdet : (z.1 : ℝ) * (Int.gcdA z.1 z.2 : ℝ) + (z.2 : ℝ) * (Int.gcdB z.1 z.2 : ℝ) = 1 := by
    exact_mod_cast h1
  simp only [tau, wc]
  push_cast
  linear_combination (-(ν : ℝ) * (r - r')) * hdet

lemma rho_diff (ν : ℤ) (z : Vec) (hz : Primitive z) (r r' : ℝ)
    (h1 : tau ((ν : ℝ) * r) z ≠ 0) (h2 : tau ((ν : ℝ) * r') z ≠ 0) :
    rhoR ν r z - rhoR ν r' z =
      -((ν : ℝ) * (r - r')) / (tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') z) := by
  unfold rhoR
  rw [div_sub_div _ _ h1 h2, rho_num ν z hz r r']

lemma rho_lip (ν : ℤ) (z : Vec) (hz : Primitive z) (r r' : ℝ)
    (hr : 1 / 16 ≤ tau ((ν : ℝ) * r) z) (hr' : 1 / 16 ≤ tau ((ν : ℝ) * r') z) :
    |rhoR ν r z - rhoR ν r' z| ≤ 256 * |(ν : ℝ)| * |r - r'| := by
  have p1 : 0 < tau ((ν : ℝ) * r) z := by linarith
  have p2 : 0 < tau ((ν : ℝ) * r') z := by linarith
  rw [rho_diff ν z hz r r' p1.ne' p2.ne', abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos p1 p2),
    div_le_iff₀ (mul_pos p1 p2)]
  have hp : 1 / 256 ≤ tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') z := by nlinarith
  have h0 : 0 ≤ |(ν : ℝ)| * |r - r'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith

lemma rho_inj (ν : ℤ) (hν : ν ≠ 0) (z : Vec) (hz : Primitive z) (r r' : ℝ)
    (hr : 1 / 16 ≤ tau ((ν : ℝ) * r) z) (hr' : 1 / 16 ≤ tau ((ν : ℝ) * r') z)
    (h : rhoR ν r z = rhoR ν r' z) : r = r' := by
  have p1 : 0 < tau ((ν : ℝ) * r) z := by linarith
  have p2 : 0 < tau ((ν : ℝ) * r') z := by linarith
  have e := rho_diff ν z hz r r' p1.ne' p2.ne'
  rw [h, sub_self] at e
  have hd : tau ((ν : ℝ) * r) z * tau ((ν : ℝ) * r') z ≠ 0 := (mul_pos p1 p2).ne'
  have e2 : (ν : ℝ) * (r - r') = 0 := by
    rcases div_eq_zero_iff.mp e.symm with h' | h'
    · linarith
    · exact absurd h' hd
  have hν' : (ν : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hν
  have := (mul_eq_zero.mp e2).resolve_left hν'
  linarith

lemma rho_contOn (ν : ℤ) (z : Vec) (s : Set ℝ) (hs : ∀ t ∈ s, tau ((ν : ℝ) * t) z ≠ 0) :
    ContinuousOn (fun t => rhoR ν t z) s := by
  unfold rhoR
  exact ContinuousOn.div (by unfold tau; fun_prop) (by unfold tau; fun_prop) hs

/-! ## Counting integers of bounded spread -/

lemma int_card (T : Set ℤ) (L : ℕ) (h : ∀ j ∈ T, ∀ j' ∈ T, j' - j ≤ L) :
    T.Finite ∧ T.ncard ≤ L + 1 := by
  rcases T.eq_empty_or_nonempty with hT | ⟨j0, hj0⟩
  · subst hT; simp
  · obtain ⟨jm, hjm, hmin⟩ := Int.exists_least_of_bdd
      ⟨j0 - L, fun j hj => by have := h j hj j0 hj0; linarith⟩ ⟨j0, hj0⟩
    have hsub : T ⊆ (Finset.Icc jm (jm + L) : Set ℤ) := by
      intro j hj
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨hmin j hj, by have := h jm hjm j hj; linarith⟩
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    calc T.ncard ≤ ((Finset.Icc jm (jm + L) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc jm (jm + L)).card := Set.ncard_coe_finset _
      _ = L + 1 := by rw [Int.card_Icc]; omega

/-! ## Breakpoints of one atom -/

/-- `r` in the τ-window with `m ρ(r) - σ c ∈ ℤ` (empty for `m = 0`). -/
def BS (ν : ℤ) (z : Vec) (m : ℤ) (c σ : ℝ) : Set ℝ :=
  {r | m ≠ 0 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16 ∧
    ∃ j : ℤ, (m : ℝ) * rhoR ν r z - σ * c = j}

lemma mem_BS {ν : ℤ} {z : Vec} {m : ℤ} {c σ r : ℝ} :
    r ∈ BS ν z m c σ ↔ (m ≠ 0 ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧
      tau ((ν : ℝ) * r) z ≤ 16 ∧ ∃ j : ℤ, (m : ℝ) * rhoR ν r z - σ * c = j) := Iff.rfl

lemma BS_fin (ν : ℤ) (hν : ν ≠ 0) (z : Vec) (hz : Primitive z) (m : ℤ) (c σ : ℝ) :
    (BS ν z m c σ).Finite ∧ (BS ν z m c σ).ncard ≤ 256 * ν.natAbs * m.natAbs + 1 := by
  obtain ⟨ψ, hψd⟩ : ∃ ψ : ℝ → ℤ, ∀ r, ψ r = round ((m : ℝ) * rhoR ν r z - σ * c) :=
    ⟨_, fun _ => rfl⟩
  have hψ : ∀ r ∈ BS ν z m c σ, ((ψ r : ℤ) : ℝ) = (m : ℝ) * rhoR ν r z - σ * c := by
    intro r hr
    obtain ⟨-, -, -, -, -, j, hj⟩ := mem_BS.mp hr
    rw [hψd, hj, round_intCast]
  have hinj : Set.InjOn ψ (BS ν z m c σ) := by
    intro r hr r' hr' he
    have e1 := hψ r hr
    have e2 := hψ r' hr'
    have hr1 := mem_BS.mp hr
    have hr2 := mem_BS.mp hr'
    have hmul : (m : ℝ) * rhoR ν r z = (m : ℝ) * rhoR ν r' z := by
      have : ((ψ r : ℤ) : ℝ) = ((ψ r' : ℤ) : ℝ) := by rw [he]
      linarith
    have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr1.1
    exact rho_inj ν hν z hz r r' hr1.2.2.2.1 hr2.2.2.2.1 (mul_left_cancel₀ hm hmul)
  have hdiam : ∀ j ∈ ψ '' BS ν z m c σ, ∀ j' ∈ ψ '' BS ν z m c σ,
      j' - j ≤ ((256 * ν.natAbs * m.natAbs : ℕ) : ℤ) := by
    rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩
    have e1 := hψ r hr
    have e2 := hψ r' hr'
    have hr1 := mem_BS.mp hr
    have hr2 := mem_BS.mp hr'
    have hl := rho_lip ν z hz r' r hr2.2.2.2.1 hr1.2.2.2.1
    have hrr : |r' - r| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hr1.2.1, hr1.2.2.1, hr2.2.1, hr2.2.2.1]
    have key : ((ψ r' - ψ r : ℤ) : ℝ) ≤ (((256 * ν.natAbs * m.natAbs : ℕ) : ℤ) : ℝ) := by
      have ec : (((256 * ν.natAbs * m.natAbs : ℕ) : ℤ) : ℝ) = 256 * |(ν : ℝ)| * |(m : ℝ)| := by
        push_cast; rfl
      rw [ec, Int.cast_sub, e1, e2]
      have : (m : ℝ) * rhoR ν r' z - σ * c - ((m : ℝ) * rhoR ν r z - σ * c) =
          (m : ℝ) * (rhoR ν r' z - rhoR ν r z) := by ring
      rw [this]
      calc (m : ℝ) * (rhoR ν r' z - rhoR ν r z) ≤ |(m : ℝ) * (rhoR ν r' z - rhoR ν r z)| :=
            le_abs_self _
        _ = |(m : ℝ)| * |rhoR ν r' z - rhoR ν r z| := abs_mul _ _
        _ ≤ |(m : ℝ)| * (256 * |(ν : ℝ)| * |r' - r|) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
        _ ≤ |(m : ℝ)| * (256 * |(ν : ℝ)| * 1) := by gcongr
        _ = 256 * |(ν : ℝ)| * |(m : ℝ)| := by ring
    exact_mod_cast key
  obtain ⟨hf, hc⟩ := int_card _ _ hdiam
  refine ⟨Set.Finite.of_finite_image hf hinj, ?_⟩
  rw [← hinj.ncard_image]
  exact hc

/-! ## One atom is constant on a breakpoint-free slab -/

lemma atom_const (ν : ℤ) (z : Vec) (m : ℤ) (c a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hτ : ∀ r ∈ Set.Ico a b, 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16)
    (hB : ∀ r ∈ Set.Ico a b, r ∉ BS ν z m c 1 ∧ r ∉ BS ν z m c (-1))
    (r r' : ℝ) (hr : r ∈ Set.Ico a b) (hr' : r' ∈ Set.Ico a b) (hle : r ≤ r') :
    (c < dZ ((m : ℝ) * rhoR ν r z) ↔ c < dZ ((m : ℝ) * rhoR ν r' z)) ∧
      (c ≤ dZ ((m : ℝ) * rhoR ν r z) ↔ c ≤ dZ ((m : ℝ) * rhoR ν r' z)) := by
  by_cases hm : m = 0
  · subst hm; simp
  have hsub : Set.Icc r r' ⊆ Set.Ico a b := fun t ht =>
    ⟨le_trans hr.1 ht.1, lt_of_le_of_lt ht.2 hr'.2⟩
  have hcont : ContinuousOn (fun t => dZ ((m : ℝ) * rhoR ν t z)) (Set.Icc r r') :=
    dZ_cont.comp_continuousOn (continuousOn_const.mul (rho_contOn ν z _ (fun t ht => by
      have := (hτ t (hsub ht)).1
      exact (show (0 : ℝ) < tau ((ν : ℝ) * t) z by linarith).ne')))
  have hno : ∀ t ∈ Set.Icc r r', dZ ((m : ℝ) * rhoR ν t z) ≠ c := by
    intro t ht he
    have ht' := hsub ht
    rcases dZ_eq _ _ he with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (hB t ht').1 (mem_BS.mpr ⟨hm, le_trans ha ht'.1, by linarith [ht'.2],
        (hτ t ht').1, (hτ t ht').2, j, hj⟩)
    · exact (hB t ht').2 (mem_BS.mpr ⟨hm, le_trans ha ht'.1, by linarith [ht'.2],
        (hτ t ht').1, (hτ t ht').2, j, hj⟩)
  refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hle hcont ⟨h2, h1.le⟩
    exact hno t ht hft
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hle hcont ⟨h2, h1.le⟩
    exact hno t ht hft
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hle hcont ⟨h2.le, h1⟩
    exact hno t ht hft
  · by_contra h2
    push Not at h2
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hle hcont ⟨h2.le, h1⟩
    exact hno t ht hft

/-! ## Multiplier bounds -/

lemma val_le (X : Data) (Pmax : ℝ) (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (q : Site X) :
    val q ≤ ⌈Pmax⌉₊ := by
  have h1 : q.2.1 ∈ X.band q.1 := (Finset.mem_filter.mp q.2.2).1
  exact Nat.cast_le.mp (le_trans (hband q.1 q.2.1 h1) (Nat.le_ceil Pmax))

lemma P_le (X : Data) (Pmax : ℝ) (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (i : Fin X.K)
    (p : ℕ) (hp : p ∈ P X i) : p ≤ ⌈Pmax⌉₊ := by
  have h1 : p ∈ X.band i := (Finset.mem_filter.mp hp).1
  exact Nat.cast_le.mp (le_trans (hband i p h1) (Nat.le_ceil Pmax))

lemma card_G (X : Data) (G : Finset (Site X)) (hG : IsG (setup X) G) :
    G.card = X.K * X.J + X.K := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : Site X => q.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin X.K)),
      ({a ∈ G | a.fst = i} : Finset (Site X)).card = X.J + 1 := fun i _ => hG i
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma omission_le (X : Data) (G : Finset (Site X)) (hG : IsG (setup X) G) (Pmax : ℝ)
    (hP : 1 ≤ Pmax) (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (Dd : ℕ)
    (hD : IsOmission X G Dd) : Dd ≤ ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) := by
  obtain ⟨o, -, rfl⟩ := hD
  have h1 : 1 ≤ ⌈Pmax⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈Pmax⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hP (Nat.le_ceil Pmax))
    exact_mod_cast this.ne')
  calc ∏ q ∈ G \ Finset.univ.image o, val q ≤ ∏ q ∈ G \ Finset.univ.image o, ⌈Pmax⌉₊ :=
        Finset.prod_le_prod' (fun q _ => val_le X Pmax hband q)
    _ = ⌈Pmax⌉₊ ^ (G \ Finset.univ.image o).card := Finset.prod_const _
    _ ≤ ⌈Pmax⌉₊ ^ G.card := Nat.pow_le_pow_right h1 (Finset.card_le_card Finset.sdiff_subset)
    _ = ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) := by rw [card_G X G hG]

lemma tuple_le (X : Data) (Pmax : ℝ) (hP : 1 ≤ Pmax)
    (hband : ∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) (I : Finset (Fin X.K)) (istar : Fin X.K)
    (x y : Fin X.K → ℕ) (hx : x ∈ TfTuples X I) (hy : y ∈ ZTuples X I istar) :
    (∏ i, y i) * (∏ i, x i) ≤ ⌈Pmax⌉₊ ^ X.K := by
  have h1 : 1 ≤ ⌈Pmax⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈Pmax⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hP (Nat.le_ceil Pmax))
    exact_mod_cast this.ne')
  rw [← Finset.prod_mul_distrib]
  calc ∏ i, y i * x i ≤ ∏ _i : Fin X.K, ⌈Pmax⌉₊ := by
        apply Finset.prod_le_prod'
        intro i _
        have hxi := Fintype.mem_piFinset.mp hx i
        have hyi := Fintype.mem_piFinset.mp hy i
        by_cases hI : i ∈ I
        · rw [if_pos hI, Finset.mem_singleton] at hxi
          rw [hxi, mul_one]
          by_cases hs : i ∈ I ∧ i ≠ istar
          · rw [if_pos hs] at hyi
            exact P_le X Pmax hband i _ hyi
          · rw [if_neg hs, Finset.mem_singleton] at hyi
            rw [hyi]; exact h1
        · rw [if_neg hI] at hxi
          rw [if_neg (fun h => hI h.1), Finset.mem_singleton] at hyi
          rw [hyi, one_mul]
          exact P_le X Pmax hband i _ hxi
    _ = ⌈Pmax⌉₊ ^ X.K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Assembly -/

theorem goodConst : GoodConst := by
  intro X k ν Pmax z G hν hY hP hz hG hband
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) := ⟨_, rfl⟩
  rw [← hN]
  have hP1 : 1 ≤ ⌈Pmax⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈Pmax⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hP (Nat.le_ceil Pmax))
    exact_mod_cast this.ne')
  have hY1 : 1 ≤ ⌈k.Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    have : (0 : ℝ) < ⌈k.Y⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hY (Nat.le_ceil k.Y))
    exact_mod_cast this.ne')
  -- multiplier bounds against `N`
  have hNP : ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) ≤ N := by
    rw [hN]; exact Nat.le_mul_of_pos_left _ hY1
  obtain ⟨Cfin, hCfin⟩ : ∃ C : Finset ℝ, C = insert (k.Y ^ (-0.7 : ℝ))
      (Finset.univ.image (fun i : Fin X.K => 100 * Real.exp (-(X.w i)))) := ⟨_, rfl⟩
  obtain ⟨Idx, hIdx⟩ : ∃ I : Finset (ℤ × ℝ × ℝ),
      I = Finset.Icc (-(N : ℤ)) N ×ˢ Cfin ×ˢ ({1, -1} : Finset ℝ) := ⟨_, rfl⟩
  have hfin : ∀ t : ℤ × ℝ × ℝ, (BS ν z t.1 t.2.1 t.2.2).Finite := fun t =>
    (BS_fin ν hν z hz _ _ _).1
  refine ⟨Idx.biUnion (fun t => (hfin t).toFinset), ?_, ?_⟩
  · -- the cardinality bound
    have hC : Cfin.card ≤ X.K + 1 := by
      rw [hCfin]
      calc (insert (k.Y ^ (-0.7 : ℝ))
            (Finset.univ.image (fun i : Fin X.K => 100 * Real.exp (-(X.w i))))).card
          ≤ (Finset.univ.image (fun i : Fin X.K => 100 * Real.exp (-(X.w i)))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin X.K)).card + 1 := by
            gcongr; exact Finset.card_image_le
        _ = X.K + 1 := by rw [Finset.card_univ, Fintype.card_fin]
    have hI : Idx.card ≤ (2 * N + 1) * (X.K + 1) * 2 := by
      rw [hIdx, Finset.card_product, Finset.card_product, Int.card_Icc]
      have h3 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [h3]
      calc (2 * N + 1) * (Cfin.card * ({1, -1} : Finset ℝ).card) ≤ (2 * N + 1) * ((X.K + 1) * 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hC Finset.card_le_two)
        _ = (2 * N + 1) * (X.K + 1) * 2 := by ring
    calc (Idx.biUnion (fun t => (hfin t).toFinset)).card
        ≤ ∑ t ∈ Idx, (hfin t).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Idx, (256 * ν.natAbs * N + 1) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [← Set.ncard_eq_toFinset_card _ (hfin t)]
        have h1 := (BS_fin ν hν z hz t.1 t.2.1 t.2.2).2
        have h2 : t.1.natAbs ≤ N := by
          rw [hIdx] at ht
          have := (Finset.mem_product.mp ht).1
          rw [Finset.mem_Icc] at this
          omega
        have : 256 * ν.natAbs * t.1.natAbs ≤ 256 * ν.natAbs * N := Nat.mul_le_mul_left _ h2
        omega
      _ = Idx.card * (256 * ν.natAbs * N + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((2 * N + 1) * (X.K + 1) * 2) * (256 * ν.natAbs * N + 1) := Nat.mul_le_mul_right _ hI
      _ = (2 * N + 1) * (X.K + 1) * (2 * (256 * ν.natAbs * N + 1)) := by ring
  · intro a b ha hb hτ hB r hr r' hr'
    have hnot : ∀ m : ℤ, m.natAbs ≤ N → ∀ c ∈ Cfin, ∀ t ∈ Set.Ico a b,
        t ∉ BS ν z m c 1 ∧ t ∉ BS ν z m c (-1) := by
      intro m hm c hc t ht
      have hmI : m ∈ Finset.Icc (-(N : ℤ)) N := by rw [Finset.mem_Icc]; omega
      constructor
      · intro hmem
        apply hB t ht
        rw [Finset.mem_biUnion]
        refine ⟨(m, c, 1), ?_, (Set.Finite.mem_toFinset _).mpr hmem⟩
        rw [hIdx]
        exact Finset.mem_product.mpr ⟨hmI, Finset.mem_product.mpr ⟨hc, by simp⟩⟩
      · intro hmem
        apply hB t ht
        rw [Finset.mem_biUnion]
        refine ⟨(m, c, -1), ?_, (Set.Finite.mem_toFinset _).mpr hmem⟩
        rw [hIdx]
        exact Finset.mem_product.mpr ⟨hmI, Finset.mem_product.mpr ⟨hc, by simp⟩⟩
    have hatom : ∀ m : ℤ, m.natAbs ≤ N → ∀ c ∈ Cfin,
        (c < dZ ((m : ℝ) * rhoR ν r z) ↔ c < dZ ((m : ℝ) * rhoR ν r' z)) ∧
          (c ≤ dZ ((m : ℝ) * rhoR ν r z) ↔ c ≤ dZ ((m : ℝ) * rhoR ν r' z)) := by
      intro m hm c hc
      rcases le_total r r' with hle | hle
      · exact atom_const ν z m c a b ha hb hτ (hnot m hm c hc) r r' hr hr' hle
      · have := atom_const ν z m c a b ha hb hτ (hnot m hm c hc) r' r hr' hr hle
        exact ⟨this.1.symm, this.2.symm⟩
    have hc1 : k.Y ^ (-0.7 : ℝ) ∈ Cfin := by rw [hCfin]; exact Finset.mem_insert_self _ _
    have hc2 : ∀ i : Fin X.K, 100 * Real.exp (-(X.w i)) ∈ Cfin := fun i => by
      rw [hCfin]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hT1 : Test1r X k G (rhoR ν r z) ↔ Test1r X k G (rhoR ν r' z) := by
      unfold Test1r
      refine forall_congr' fun Dd => forall_congr' fun hDd => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun ℓ => forall_congr' fun _ =>
          forall_congr' fun hℓ2 => ?_
      have hℓ : ℓ ≤ ⌈k.Y⌉₊ := by
        have h1 : k.Y ^ (0.2 : ℝ) ≤ k.Y := by
          calc k.Y ^ (0.2 : ℝ) ≤ k.Y ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
            _ = k.Y := Real.rpow_one _
        exact Nat.cast_le.mp (le_trans hℓ2 (le_trans h1 (Nat.le_ceil k.Y)))
      have hD := omission_le X G hG Pmax hP hband Dd hDd
      have hm : (((ℓ * Dd : ℕ) : ℤ)).natAbs ≤ N := by
        rw [Int.natAbs_natCast]
        calc ℓ * Dd ≤ ⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) := Nat.mul_le_mul hℓ hD
          _ ≤ ⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by omega))
          _ = N := hN.symm
      have e : ∀ x : ℝ, (ℓ : ℝ) * (Dd : ℝ) * x = ((((ℓ * Dd : ℕ) : ℤ)) : ℝ) * x := fun x => by
        push_cast; ring
      rw [e, e]
      exact (hatom _ hm _ hc1).1
    have hT2 : Test2r X G (rhoR ν r z) ↔ Test2r X G (rhoR ν r' z) := by
      unfold Test2r
      refine forall_congr' fun I => forall_congr' fun hI => exists_congr fun E =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
          forall_congr' fun hx => forall_congr' fun _ => forall_congr' fun Dd =>
            forall_congr' fun Dd' => forall_congr' fun hD => forall_congr' fun hD' =>
              forall_congr' fun y => forall_congr' fun hy => forall_congr' fun y' =>
                forall_congr' fun hy' => forall_congr' fun _ => ?_
      have b1 := omission_le X G hG Pmax hP hband Dd hD
      have b2 := omission_le X G hG Pmax hP hband Dd' hD'
      have t1 := tuple_le X Pmax hP hband I (I.max' hI) x y hx hy
      have t2 := tuple_le X Pmax hP hband I (I.max' hI) x y' hx hy'
      have hexp : ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) * ⌈Pmax⌉₊ ^ X.K =
          ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K) := by rw [← pow_add]; ring_nf
      have hA : Dd * (∏ i, y i) * (∏ i, x i) ≤ N := by
        calc Dd * (∏ i, y i) * (∏ i, x i) = Dd * ((∏ i, y i) * (∏ i, x i)) := by ring
          _ ≤ ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) * ⌈Pmax⌉₊ ^ X.K := Nat.mul_le_mul b1 t1
          _ ≤ N := by rw [hexp]; exact hNP
      have hB' : Dd' * (∏ i, y' i) * (∏ i, x i) ≤ N := by
        calc Dd' * (∏ i, y' i) * (∏ i, x i) = Dd' * ((∏ i, y' i) * (∏ i, x i)) := by ring
          _ ≤ ⌈Pmax⌉₊ ^ (X.K * X.J + X.K) * ⌈Pmax⌉₊ ^ X.K := Nat.mul_le_mul b2 t2
          _ ≤ N := by rw [hexp]; exact hNP
      have hm : ((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)) *
          ((∏ i, x i : ℕ) : ℤ)).natAbs ≤ N := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hsub : (((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)).natAbs ≤
            max (Dd * ∏ i, y i) (Dd' * ∏ i, y' i) := by omega
        calc (((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)).natAbs * (∏ i, x i)
            ≤ max (Dd * ∏ i, y i) (Dd' * ∏ i, y' i) * (∏ i, x i) := Nat.mul_le_mul_right _ hsub
          _ ≤ N := by
              rcases le_total (Dd * ∏ i, y i) (Dd' * ∏ i, y' i) with h | h
              · rw [max_eq_right h]; exact hB'
              · rw [max_eq_left h]; exact hA
      have e : ∀ w : ℝ, (((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ) : ℝ) *
          (∏ i, x i : ℕ) * w =
          (((((Dd * ∏ i, y i : ℕ) : ℤ) - ((Dd' * ∏ i, y' i : ℕ) : ℤ)) *
            ((∏ i, x i : ℕ) : ℤ) : ℤ) : ℝ) * w := fun w => by
        push_cast; ring
      rw [e, e]
      exact (hatom _ hm _ (hc2 _)).2
    exact and_congr hT1 hT2

end GoodConstProof505

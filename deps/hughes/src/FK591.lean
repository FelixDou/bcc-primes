import EndBijRemaining577

/-! FiberKernel (paper lines 934-947), proved from FiberStates.

The fiber of a list `G` is the set of states `x` with `grpA x = G`. For `x` in the `G`-fiber and `y` in the
`H`-fiber put `m = x₁ / ∏G`, `s = x₂`, `r = y₁ / ∏H`, `kk = y₂`. Then (FK1) `∏G = D b`, `∏H = D a`;
(FK2) `∏G ∣ x₁`, so `x₁ = ∏G · m`; (FK6, FK7) `conj σ(∏G) σ(∏H) = σ(a) conj σ(b)`; (FK8)
`det(x,y) = D (b m kk - a r s)`; (FK10) `ψ₁ = 1` on the raw indicator when `η(a/Y) η(b/Y) ≠ 0`;
(FK11) the summand is `cK · Dterm(a,b,m,kk,r,s)`; (FK12) its support gives the box bounds;
(FK13) FiberStates reindexes the `H`-fiber and then the `G`-fiber. -/

namespace EngineEndFK591

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

section Basic

variable {X : Data}

theorem val_prime (q : Site X) : Nat.Prime (val q) := (Finset.mem_filter.1 q.2.2).2

theorem prod_val_pos (S : Finset (Site X)) : 0 < ∏ q ∈ S, val q :=
  Finset.prod_pos (fun q _ => (val_prime q).pos)

/-- FK1: `∏G = D b`. -/
theorem prodG_eq_Db (G H : Finset (Site X)) : prodG X G = DprodG X G H * bprodG X G H := by
  unfold prodG DprodG bprodG
  exact (Finset.prod_inter_mul_prod_sdiff G H _).symm

/-- FK1: `∏H = D a`. -/
theorem prodG_eq_Da (G H : Finset (Site X)) : prodG X H = DprodG X G H * aprodG X G H := by
  unfold prodG DprodG aprodG
  rw [Finset.inter_comm]
  exact (Finset.prod_inter_mul_prod_sdiff H G _).symm

/-- FK2: the list product of a state divides its first coordinate. -/
theorem prodG_dvd (hinj : ∀ q q' : Site X, val q = val q' → q = q') {A B : ℝ} (x : AState X A B) :
    (prodG X (grpA x) : ℤ) ∣ (posA x).1 := by
  unfold prodG
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro q _ q' _ hne
    show IsCoprime ((val q : ℕ) : ℤ) ((val q' : ℕ) : ℤ)
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.coprime_primes (val_prime q) (val_prime q')).2 (fun h => hne (hinj q q' h))
  · intro q hq
    exact x.2.2 q hq

/-- FK6: `σ(∏_{q ∈ S} q) = ∏_{q ∈ S} σ_q` for distinct site primes. -/
theorem sig_prod (hinj : ∀ q q' : Site X, val q = val q' → q = q') (σ : ℕ → ℂ) (S : Finset (Site X)) :
    sig σ (∏ q ∈ S, val q) = ∏ q ∈ S, σ (val q) := by
  have hinj' : Set.InjOn (fun q : Site X => val q) (S : Set (Site X)) :=
    fun q _ q' _ h => hinj q q' h
  have h1 : ∏ q ∈ S, val q = ∏ p ∈ S.image (fun q => val q), p :=
    (Finset.prod_image (f := fun p : ℕ => p) hinj').symm
  unfold sig
  rw [h1, Nat.primeFactors_prod]
  · exact Finset.prod_image hinj'
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hp
    exact val_prime q

/-- FK7: the common phase cancels. -/
theorem phase (hinj : ∀ q q' : Site X, val q = val q' → q = q') (σ : ℕ → ℂ) (hσ : ∀ p : ℕ, ‖σ p‖ = 1)
    (G H : Finset (Site X)) :
    (starRingEnd ℂ) (sig σ (prodG X G)) * sig σ (prodG X H) =
      sig σ (aprodG X G H) * (starRingEnd ℂ) (sig σ (bprodG X G H)) := by
  unfold prodG aprodG bprodG
  rw [sig_prod hinj, sig_prod hinj, sig_prod hinj, sig_prod hinj]
  rw [← Finset.prod_inter_mul_prod_sdiff G H (fun q => σ (val q)),
    ← Finset.prod_inter_mul_prod_sdiff H G (fun q => σ (val q)), Finset.inter_comm H G]
  have hP : (starRingEnd ℂ) (∏ q ∈ G ∩ H, σ (val q)) * (∏ q ∈ G ∩ H, σ (val q)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prod,
      Finset.prod_eq_one (fun q _ => hσ (val q))]
    norm_num
  rw [map_mul]
  linear_combination (∏ q ∈ H \ G, σ (val q)) * (starRingEnd ℂ) (∏ q ∈ G \ H, σ (val q)) * hP

end Basic

/-- FK10, the hypothesis-level form (the body of PsiOnRaw). -/
theorem psi_raw (k : Kern) (ν : ℤ) (a b : ℕ) (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1)
    (hne : k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) ≠ 0) :
    k.ψ1 (-((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ))) = 1 := by
  have ha := hη _ (left_ne_zero_of_mul hne)
  have hb := hη _ (right_ne_zero_of_mul hne)
  have hν' : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  have hY' : k.Y ≠ 0 := hY.ne'
  apply hψ
  have heq : -((((ν * ((a : ℤ) - b) : ℤ) : ℝ) / k.Y) / (ν : ℝ)) =
      (b : ℝ) / k.Y - (a : ℝ) / k.Y := by
    push_cast
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- FK10 in the complex form used on the raw indicator. -/
theorem raw_cut (k : Kern) (ν : ℤ) (a b : ℕ) (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) (t : ℤ) :
    ((k.η ((a : ℝ) / k.Y) : ℝ) : ℂ) * ((k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
        ((k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) : ℝ) : ℂ) *
          (if t = ν * ((a : ℤ) - b) then (1 : ℂ) else 0) =
      ((k.η ((a : ℝ) / k.Y) : ℝ) : ℂ) * ((k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) *
        (if t = ν * ((a : ℤ) - b) then (1 : ℂ) else 0) := by
  by_cases ht : t = ν * ((a : ℤ) - b)
  · rw [if_pos ht]
    by_cases h0 : k.η ((a : ℝ) / k.Y) * k.η ((b : ℝ) / k.Y) = 0
    · have h0' : ((k.η ((a : ℝ) / k.Y) : ℝ) : ℂ) * ((k.η ((b : ℝ) / k.Y) : ℝ) : ℂ) = 0 := by
        exact_mod_cast h0
      rw [h0']
      ring
    · subst ht
      rw [psi_raw k ν a b hν hY hη hψ h0]
      simp
  · rw [if_neg ht]
    ring

/-- FK11, kernel part: on the fibers of joined `G, H` inside the window, `KK` is
`edgeC (2^j/D) η(a/Y) η(b/Y) (1_{t = ν(a-b)} - Hnu t)`. -/
theorem kk_fiber (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (j : ℕ) (G H : Finset (Site X))
    (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1)
    (hJ : JoinedG X G H) (hw1 : (2 : ℝ) ^ j ≤ DprodG X G H) (hw2 : (DprodG X G H : ℝ) < 2 * 2 ^ j)
    (x y : AState X (2 ^ j * k.Y * M) N) (hx : grpA x = G) (hy : grpA y = H) (t : ℤ)
    (hdet : det (posA x) (posA y) = (DprodG X G H : ℤ) * t) :
    KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y =
      ((edgeC X * ((2 : ℝ) ^ j / (DprodG X G H : ℝ)) *
          (k.η ((aprodG X G H : ℝ) / k.Y) * k.η ((bprodG X G H : ℝ) / k.Y)) : ℝ) : ℂ) *
        ((if t = ν * ((aprodG X G H : ℤ) - bprodG X G H) then (1 : ℂ) else 0) -
          Hnu k L A0 ν t (aprodG X G H) (bprodG X G H)) := by
  have hD0 : (DprodG X G H : ℤ) ≠ 0 := by
    have := prod_val_pos (G ∩ H)
    unfold DprodG
    exact_mod_cast this.ne'
  have hq : det (posA x) (posA y) / (DprodG X G H : ℤ) = t := by
    rw [hdet, Int.mul_ediv_cancel_left _ hD0]
  have hdvd : (DprodG X G H : ℤ) ∣ det (posA x) (posA y) := by
    rw [hdet]
    exact dvd_mul_right _ _
  have henv : envNu (kAt k j) ν (posA x) (posA y) (DprodG X G H) (aprodG X G H) (bprodG X G H) =
      (2 : ℝ) ^ j / (DprodG X G H : ℝ) *
        (k.η ((aprodG X G H : ℝ) / k.Y) * k.η ((bprodG X G H : ℝ) / k.Y)) *
          k.ψ1 (-(((t : ℝ) / k.Y) / (ν : ℝ))) := by
    have hw' : (kAt k j).d0 ≤ (DprodG X G H : ℝ) ∧ (DprodG X G H : ℝ) < 2 * (kAt k j).d0 :=
      ⟨hw1, hw2⟩
    unfold envNu
    rw [if_pos hdvd, hq, if_pos hw']
    simp only [kAt]
    ring
  show kNuRaw X (kAt k j) ν _ N x y - kNuComp X (kAt k j) L A0 ν _ N x y = _
  unfold kNuRaw kNuComp
  rw [hx, hy, if_pos hJ, if_pos hJ]
  unfold PsiRawNu PsiCompNu
  rw [henv, hq]
  simp only [kAt, Hnu]
  push_cast
  linear_combination ((edgeC X : ℂ) * ((2 : ℂ) ^ j / (DprodG X G H : ℂ))) *
    raw_cut k ν (aprodG X G H) (bprodG X G H) hν hY hη hψ t

/-- The block constant `edgeC (2^j/D) η(a/Y) η(b/Y) σ(a) conj σ(b)`. -/
noncomputable def cK (X : Data) (k : Kern) (σ : ℕ → ℂ) (j : ℕ) (G H : Finset (Site X)) : ℂ :=
  ((edgeC X * ((2 : ℝ) ^ j / (DprodG X G H : ℝ)) *
      (k.η ((aprodG X G H : ℝ) / k.Y) * k.η ((bprodG X G H : ℝ) / k.Y)) : ℝ) : ℂ) *
    sig σ (aprodG X G H) * (starRingEnd ℂ) (sig σ (bprodG X G H))

/-- The summand as a function of `m = x₁/∏G`, `s = x₂`, `r = y₁/∏H`, `kk = y₂`. -/
noncomputable def TT (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ)
    (G H : Finset (Site X)) (m s r kk : ℤ) : ℂ :=
  cK X k σ j G H * Dterm k L A0 ν α β (aprodG X G H) (bprodG X G H) m kk r s

/-- The `H`-fiber sum after reindexing, as a function of `(m, s)`. -/
noncomputable def UU (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ)
    (j : ℕ) (G H : Finset (Site X)) (m s : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    if Int.gcd r kk = 1 then TT X k L A0 ν σ α β j G H m s r kk else 0

theorem alg4 (cg sh sa csb am cbs E Bk car bk : ℂ) (h : cg * sh = sa * csb) :
    cg * am * cbs * (E * Bk) * (sh * car * bk) = E * sa * csb * (am * car * bk * cbs * Bk) := by
  linear_combination (am * cbs * E * Bk * car * bk) * h

/-- FK11: the summand on the two fibers. -/
theorem point (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ)
    (G H : Finset (Site X)) (hν : ν ≠ 0) (hY : 0 < k.Y)
    (hinj : ∀ q q' : Site X, val q = val q' → q = q')
    (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (hψ : ∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1)
    (hσ : ∀ p : ℕ, ‖σ p‖ = 1)
    (hJ : JoinedG X G H) (hw1 : (2 : ℝ) ^ j ≤ DprodG X G H) (hw2 : (DprodG X G H : ℝ) < 2 * 2 ^ j)
    (x y : AState X (2 ^ j * k.Y * M) N) (hx : grpA x = G) (hy : grpA y = H) :
    fSig X (2 ^ j * k.Y * M) N σ α β x * KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y *
        (starRingEnd ℂ) (fSig X (2 ^ j * k.Y * M) N σ α β y) =
      TT X k L A0 ν σ α β j G H ((posA x).1 / (prodG X G : ℤ)) (posA x).2
        ((posA y).1 / (prodG X H : ℤ)) (posA y).2 := by
  obtain ⟨m, hm⟩ : (prodG X G : ℤ) ∣ (posA x).1 := by
    rw [← hx]
    exact prodG_dvd hinj x
  obtain ⟨r, hr⟩ : (prodG X H : ℤ) ∣ (posA y).1 := by
    rw [← hy]
    exact prodG_dvd hinj y
  have hg0 : (prodG X G : ℤ) ≠ 0 := by exact_mod_cast (prod_val_pos G).ne'
  have hh0 : (prodG X H : ℤ) ≠ 0 := by exact_mod_cast (prod_val_pos H).ne'
  have hmq : (posA x).1 / (prodG X G : ℤ) = m := by rw [hm, Int.mul_ediv_cancel_left _ hg0]
  have hrq : (posA y).1 / (prodG X H : ℤ) = r := by rw [hr, Int.mul_ediv_cancel_left _ hh0]
  have hdet : det (posA x) (posA y) = (DprodG X G H : ℤ) *
      ((bprodG X G H : ℤ) * m * (posA y).2 - (aprodG X G H : ℤ) * r * (posA x).2) := by
    unfold det
    rw [hm, hr, prodG_eq_Db G H, prodG_eq_Da G H]
    push_cast
    ring
  rw [kk_fiber X k L A0 ν M N j G H hν hY hη hψ hJ hw1 hw2 x y hx hy _ hdet]
  unfold fSig TT cK Dterm
  rw [hx, hy, hmq, hrq]
  simp only [map_mul, Complex.conj_conj]
  exact alg4 _ _ _ _ _ _ _ _ _ _ (phase hinj σ hσ G H)

/-- FK12: support of the summand. -/
theorem T_support (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ)
    (G H : Finset (Site X)) (m s r kk : ℤ) (hT : TT X k L A0 ν σ α β j G H m s r kk ≠ 0) :
    k.η ((aprodG X G H : ℝ) / k.Y) ≠ 0 ∧ k.η ((bprodG X G H : ℝ) / k.Y) ≠ 0 ∧
      α m ≠ 0 ∧ α r ≠ 0 ∧ β kk ≠ 0 ∧ β s ≠ 0 := by
  unfold TT cK Dterm at hT
  have h1 := left_ne_zero_of_mul hT
  have h2 := right_ne_zero_of_mul hT
  have hE := left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have hE' := Complex.ofReal_ne_zero.1 hE
  have hηη := right_ne_zero_of_mul hE'
  have h3 := left_ne_zero_of_mul h2
  have hcbs := right_ne_zero_of_mul h3
  have h4 := left_ne_zero_of_mul h3
  have hbk := right_ne_zero_of_mul h4
  have h5 := left_ne_zero_of_mul h4
  have ham := left_ne_zero_of_mul h5
  have hcar := right_ne_zero_of_mul h5
  refine ⟨left_ne_zero_of_mul hηη, right_ne_zero_of_mul hηη, ham, ?_, hbk, ?_⟩
  · intro h
    apply hcar
    rw [h, map_zero]
  · intro h
    apply hcbs
    rw [h, map_zero]

theorem box_bounds {d Y M D a r : ℝ} (hd : 0 ≤ d) (hY : 0 ≤ Y) (hM : 0 ≤ M) (h1 : d ≤ D)
    (h2 : D ≤ 2 * d) (ha1 : Y ≤ a) (ha2 : a ≤ 4 * Y) (hr1 : M ≤ r) (hr2 : r ≤ 2 * M) :
    d * Y * M ≤ D * a * r ∧ D * a * r ≤ 16 * (d * Y * M) := by
  have hD : 0 ≤ D := hd.trans h1
  have ha : 0 ≤ a := hY.trans ha1
  have hr : 0 ≤ r := hM.trans hr1
  constructor
  · exact mul_le_mul (mul_le_mul h1 ha1 hY hD) hr1 hM (mul_nonneg hD ha)
  · calc D * a * r ≤ (2 * d) * (4 * Y) * (2 * M) :=
          mul_le_mul (mul_le_mul h2 ha2 ha (by linarith)) hr2 hr (by positivity)
      _ = 16 * (d * Y * M) := by ring

theorem eta_bounds (k : Kern) (hY : 0 < k.Y) (hη : ∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) (a : ℕ)
    (ha : k.η ((a : ℝ) / k.Y) ≠ 0) : k.Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * k.Y := by
  obtain ⟨h1, h2⟩ := hη _ ha
  rw [le_div_iff₀ hY] at h1
  rw [div_le_iff₀ hY] at h2
  constructor <;> linarith

/-- Triple-sum reordering `s, r, kk → kk, r, s`. -/
theorem reorder (f : ℤ → ℤ → ℤ → ℂ) (S1 S2 S3 : Finset ℤ) :
    ∑ s ∈ S1, ∑ r ∈ S2, ∑ kk ∈ S3, f s r kk = ∑ kk ∈ S3, ∑ r ∈ S2, ∑ s ∈ S1, f s r kk := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

theorem merge (I J : Finset ℤ) (c : ℂ) (f : ℤ → ℤ → ℤ → ℤ → ℂ) :
    ∑ m ∈ I, ∑ s ∈ J, (if Int.gcd m s = 1 then
        ∑ r ∈ I, ∑ kk ∈ J, (if Int.gcd r kk = 1 then c * f m kk r s else 0) else 0) =
      c * ∑ m ∈ I, ∑ kk ∈ J, ∑ r ∈ I, ∑ s ∈ J,
        (if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then f m kk r s else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h1 : ∀ s, (if Int.gcd m s = 1 then
        ∑ r ∈ I, ∑ kk ∈ J, (if Int.gcd r kk = 1 then c * f m kk r s else 0) else 0) =
      ∑ r ∈ I, ∑ kk ∈ J, (if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then c * f m kk r s else 0) := by
    intro s
    by_cases hp : Int.gcd m s = 1
    · simp [hp]
    · simp [hp]
  rw [Finset.sum_congr rfl (fun s _ => h1 s)]
  rw [reorder (fun s r kk => if Int.gcd m s = 1 ∧ Int.gcd r kk = 1 then c * f m kk r s else 0) J I J]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun kk _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs <;> simp

/-- FiberKernel from FiberStates. -/
theorem fiberKernel (hFS : FiberStates) : FiberKernel := by
  intro X k L A0 ν M N σ α β j G H hν hY hM hN hinj hη hψ hσ hα hβ hG hH
  by_cases hc : JoinedG X G H ∧ (2 : ℝ) ^ j ≤ DprodG X G H ∧ (DprodG X G H : ℝ) < 2 * 2 ^ j
  · obtain ⟨hJ, hw1, hw2⟩ := hc
    rw [if_pos ⟨hJ, hw1, hw2⟩]
    have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
    -- support for the H-fiber, with (m, s) fixed
    have suppH : ∀ m0 s0 r kk : ℤ, TT X k L A0 ν σ α β j G H m0 s0 r kk ≠ 0 →
        M ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2 * M ∧ N ≤ (kk : ℝ) ∧ (kk : ℝ) ≤ 2 * N ∧
        (∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ kk) ∧
        2 ^ j * k.Y * M ≤ ((prodG X H : ℤ) * r : ℤ) ∧
          ((((prodG X H : ℤ) * r : ℤ)) : ℝ) ≤ 16 * (2 ^ j * k.Y * M) := by
      intro m0 s0 r kk hT
      obtain ⟨hηa, _, _, har, hbk, _⟩ := T_support X k L A0 ν σ α β j G H m0 s0 r kk hT
      obtain ⟨ha1, ha2⟩ := eta_bounds k hY hη _ hηa
      obtain ⟨hr1, hr2⟩ := hα r har
      obtain ⟨hk1, hk2, hkr⟩ := hβ kk hbk
      have hcast : ((((prodG X H : ℤ) * r : ℤ)) : ℝ) =
          (DprodG X G H : ℝ) * (aprodG X G H : ℝ) * (r : ℝ) := by
        rw [prodG_eq_Da G H]
        push_cast
        ring
      have hbb := box_bounds h2j hY.le hM.le hw1 hw2.le ha1 ha2 hr1 hr2
      refine ⟨hr1, hr2, hk1, hk2, hkr, ?_, ?_⟩
      · rw [hcast]
        exact hbb.1
      · rw [hcast]
        exact hbb.2
    -- support for the G-fiber
    have suppG : ∀ m s : ℤ, UU X k L A0 ν M N σ α β j G H m s ≠ 0 →
        M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
        (∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) ∧
        2 ^ j * k.Y * M ≤ ((prodG X G : ℤ) * m : ℤ) ∧
          ((((prodG X G : ℤ) * m : ℤ)) : ℝ) ≤ 16 * (2 ^ j * k.Y * M) := by
      intro m s hU
      unfold UU at hU
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
      obtain ⟨kk, _, hkk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
      have hT : TT X k L A0 ν σ α β j G H m s r kk ≠ 0 := by
        intro h
        apply hkk
        simp [h]
      obtain ⟨_, hηb, ham, _, _, hbs⟩ := T_support X k L A0 ν σ α β j G H m s r kk hT
      obtain ⟨hb1, hb2⟩ := eta_bounds k hY hη _ hηb
      obtain ⟨hm1, hm2⟩ := hα m ham
      obtain ⟨hs1, hs2, hsr⟩ := hβ s hbs
      have hcast : ((((prodG X G : ℤ) * m : ℤ)) : ℝ) =
          (DprodG X G H : ℝ) * (bprodG X G H : ℝ) * (m : ℝ) := by
        rw [prodG_eq_Db G H]
        push_cast
        ring
      have hbb := box_bounds h2j hY.le hM.le hw1 hw2.le hb1 hb2 hm1 hm2
      refine ⟨hm1, hm2, hs1, hs2, hsr, ?_, ?_⟩
      · rw [hcast]
        exact hbb.1
      · rw [hcast]
        exact hbb.2
    -- reindex the H-fiber for each x
    have hU : ∀ x ∈ Finset.univ.filter (fun x : AState X (2 ^ j * k.Y * M) N => grpA x = G),
        ∑ y ∈ Finset.univ.filter (fun y : AState X (2 ^ j * k.Y * M) N => grpA y = H),
          fSig X (2 ^ j * k.Y * M) N σ α β x * KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y *
            (starRingEnd ℂ) (fSig X (2 ^ j * k.Y * M) N σ α β y) =
        UU X k L A0 ν M N σ α β j G H ((posA x).1 / (prodG X G : ℤ)) (posA x).2 := by
      intro x hx
      have hxG := (Finset.mem_filter.1 hx).2
      rw [Finset.sum_congr rfl (fun y hy => point X k L A0 ν M N σ α β j G H hν hY hinj hη hψ hσ
        hJ hw1 hw2 x y hxG (Finset.mem_filter.1 hy).2)]
      exact hFS X (2 ^ j * k.Y * M) M N H
        (TT X k L A0 ν σ α β j G H ((posA x).1 / (prodG X G : ℤ)) (posA x).2) hH hinj hM hN
        (suppH ((posA x).1 / (prodG X G : ℤ)) (posA x).2)
    rw [Finset.sum_congr rfl hU]
    rw [hFS X (2 ^ j * k.Y * M) M N G (UU X k L A0 ν M N σ α β j G H) hG hinj hM hN suppG]
    unfold UU TT
    rw [merge]
    unfold Dprim cK
    push_cast
    ring
  · rw [if_neg hc]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    have hxG := (Finset.mem_filter.1 hx).2
    have hyH := (Finset.mem_filter.1 hy).2
    have hK : KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N x y = 0 := by
      show kNuRaw X (kAt k j) ν _ N x y - kNuComp X (kAt k j) L A0 ν _ N x y = 0
      unfold kNuRaw kNuComp
      rw [hxG, hyH]
      by_cases hJ : JoinedG X G H
      · have hnw : ¬ ((kAt k j).d0 ≤ (DprodG X G H : ℝ) ∧
            (DprodG X G H : ℝ) < 2 * (kAt k j).d0) := by
          simp only [kAt]
          exact fun h => hc ⟨hJ, h⟩
        rw [if_pos hJ, if_pos hJ]
        unfold PsiRawNu PsiCompNu envNu
        rw [if_neg hnw]
        simp
      · rw [if_neg hJ, if_neg hJ]
        simp
    rw [hK, mul_zero, zero_mul]

end EngineEndFK591

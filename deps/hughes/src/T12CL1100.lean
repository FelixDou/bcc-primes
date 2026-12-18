import Cof2T12

/-!
# unit: Lean proofs of `Cof2T12.T12Classes` (n93) and `Cof2T12.T12Log` (n106)

Fresh module `T12CL1100`, fresh namespace `Cof2T12P1100`; imports the frozen `Cof2T12` by name and
restates none of its definitions. Follows the written proof n121:

* the mask `good N` (`N - ν = 𝔞 w`, `w` coprime to `M0 = 2𝔞|ν|`) is periodic modulo `mm = 𝔞 · M0`;
* `G(N) 𝔉(N) = ∑_{(s,t) < mm} Fb (ξ_{st}) (γ_t) N` with `ξ_{st}(b) = e(s,t) 1_{b ≡ s} sig ξ(b)`,
 `γ_t(h) = 1_{h ≡ t} γ(h)` (all `mm²` residue pairs, tuple multiplicities kept);
* the affine transport `n ↦ 𝔞n + ν` between `[k1, k2]` (coprime to `M0`) and `[𝔞k1+ν, 𝔞k2+ν]` (masked);
* hence `∑_{k1 ≤ n ≤ k2} z_n = ∑_{(s,t)} (TLeft − TMain)`, bounded by `mm² B0` through `TIUnif`;
* `TI lam − MT lam = ∑_n lam(n) z_n` for every `lam`, and the Abel inequality with prefix sums for `lam = log`.

Constants: `Ncl = mm²`, `x0 = |ν| + 2` (n93); `Nlog = 4 mm²`, `Ce = 0`, `x0 = |ν| + 2` (n106).
-/

namespace Cof2T12P1100

open Dirty EngineEnd Finset Cof2Plan Cof2T12

/-- `‖sig ξ n‖ ≤ 1` for unit `ξ`. -/
theorem sig_norm_le (ξ : ℕ → ℂ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) (n : ℕ) : ‖sig ξ n‖ ≤ 1 := by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hξ p)

/-- The modulus `mm = 𝔞 · M0 = 2𝔞²|ν|`. -/
def mm (fa : ℕ) (ν : ℤ) : ℕ := fa * M0 fa ν

/-- The mask: `N - ν = 𝔞 w` with `w` coprime to `M0`. -/
def good (fa : ℕ) (ν : ℤ) (N : ℕ) : Prop :=
  ∃ w : ℤ, (N : ℤ) - ν = (fa : ℤ) * w ∧ IsCoprime w ((M0 fa ν : ℕ) : ℤ)

theorem good_mod (fa : ℕ) (ν : ℤ) (N : ℕ) : good fa ν (N % mm fa ν) ↔ good fa ν N := by
  have key := Nat.mod_add_div N (mm fa ν)
  generalize N % mm fa ν = r at key ⊢
  generalize N / mm fa ν = q at key
  have hN : (N : ℤ) = (r : ℤ) + (fa : ℤ) * (((M0 fa ν : ℕ) : ℤ) * (q : ℤ)) := by
    rw [← key]; unfold mm; push_cast; ring
  constructor
  · rintro ⟨w, hw, hc⟩
    refine ⟨w + ((M0 fa ν : ℕ) : ℤ) * (q : ℤ), ?_, ?_⟩
    · rw [hN]; linear_combination hw
    · exact IsCoprime.add_mul_left_left_iff.mpr hc
  · rintro ⟨w, hw, hc⟩
    refine ⟨w + ((M0 fa ν : ℕ) : ℤ) * (-(q : ℤ)), ?_, ?_⟩
    · rw [hN] at hw; linear_combination hw
    · exact IsCoprime.add_mul_left_left_iff.mpr hc

/-- `N(n) = 𝔞n + ν` as a natural (the frozen `.toNat`). -/
def Nn (fa : ℕ) (ν : ℤ) (n : ℕ) : ℕ := ((fa : ℤ) * (n : ℤ) + ν).toNat

theorem Nn_cast (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (n : ℕ) (hn : ν.natAbs < n) :
    ((Nn fa ν n : ℕ) : ℤ) = (fa : ℤ) * n + ν := by
  unfold Nn
  apply Int.toNat_of_nonneg
  have h1 : (n : ℤ) ≤ (fa : ℤ) * n := by
    have h0 : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
    have h00 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h2 : -(ν.natAbs : ℤ) ≤ ν := by
    rw [Int.natCast_natAbs]; exact neg_abs_le ν
  have h3 : (ν.natAbs : ℤ) < n := by exact_mod_cast hn
  linarith

theorem good_affine (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (n N : ℕ) (hN : (N : ℤ) = (fa : ℤ) * n + ν) :
    good fa ν N ↔ Nat.Coprime n (M0 fa ν) := by
  constructor
  · rintro ⟨w, hw, hc⟩
    have hfa0 : (fa : ℤ) ≠ 0 := by exact_mod_cast (show fa ≠ 0 by omega)
    have hwn : w = (n : ℤ) := by
      have : (fa : ℤ) * w = (fa : ℤ) * n := by rw [← hw, hN]; ring
      exact mul_left_cancel₀ hfa0 this
    subst hwn
    exact Nat.isCoprime_iff_coprime.mp hc
  · intro hc
    exact ⟨n, by rw [hN]; ring, Nat.isCoprime_iff_coprime.mpr hc⟩

theorem Nn_mono (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (a b : ℕ) (ha : ν.natAbs < a) (hab : a ≤ b) :
    Nn fa ν a ≤ Nn fa ν b := by
  have ea := Nn_cast fa ν hfa a ha
  have eb := Nn_cast fa ν hfa b (by omega)
  have : ((Nn fa ν a : ℕ) : ℤ) ≤ ((Nn fa ν b : ℕ) : ℤ) := by
    rw [ea, eb]
    have : (a : ℤ) ≤ b := by exact_mod_cast hab
    have h0 : (0 : ℤ) ≤ fa := Nat.cast_nonneg fa
    nlinarith
  exact_mod_cast this

open Classical in
/-- The affine transport between the masked `N`-interval and the coprime `n`-interval. -/
theorem transport (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (k1 k2 : ℕ) (hk1 : ν.natAbs < k1) (hk12 : k1 ≤ k2)
    (φ : ℕ → ℂ) :
    ∑ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2), (if good fa ν N then φ N else 0) =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then φ (Nn fa ν n) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hfa0 : (fa : ℤ) ≠ 0 := by exact_mod_cast (show fa ≠ 0 by omega)
  have hinj : Set.InjOn (Nn fa ν) ↑((Icc k1 k2).filter (fun n => Nat.Coprime n (M0 fa ν))) := by
    intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    have h1 := Nn_cast fa ν hfa a (by omega)
    have h2 := Nn_cast fa ν hfa b (by omega)
    have h3 : ((Nn fa ν a : ℕ) : ℤ) = ((Nn fa ν b : ℕ) : ℤ) := by rw [hab]
    have : (fa : ℤ) * a = (fa : ℤ) * b := by linarith
    exact_mod_cast mul_left_cancel₀ hfa0 this
  rw [← Finset.sum_image hinj]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext N
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hg⟩
    obtain ⟨w, hw, hc⟩ := hg
    have e1 := Nn_cast fa ν hfa k1 hk1
    have e2 := Nn_cast fa ν hfa k2 (by omega)
    have hfa' : (0 : ℤ) < fa := by exact_mod_cast (show 0 < fa by omega)
    have hlo' : ((Nn fa ν k1 : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hlo
    have hhi' : (N : ℤ) ≤ ((Nn fa ν k2 : ℕ) : ℤ) := by exact_mod_cast hhi
    rw [e1] at hlo'
    rw [e2] at hhi'
    have hwk1 : (k1 : ℤ) ≤ w := by
      by_contra h
      push_neg at h
      have : (fa : ℤ) * w < (fa : ℤ) * k1 := mul_lt_mul_of_pos_left h hfa'
      linarith
    have hwk2 : w ≤ (k2 : ℤ) := by
      by_contra h
      push_neg at h
      have : (fa : ℤ) * k2 < (fa : ℤ) * w := mul_lt_mul_of_pos_left h hfa'
      linarith
    have hw0 : ((w.toNat : ℕ) : ℤ) = w := Int.toNat_of_nonneg (by omega)
    refine ⟨w.toNat, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · omega
    · omega
    · rw [← Nat.isCoprime_iff_coprime, hw0]; exact hc
    · unfold Nn
      rw [hw0]
      have : (fa : ℤ) * w + ν = (N : ℤ) := by linarith
      rw [this]
      simp
  · rintro ⟨n, ⟨⟨hn1, hn2⟩, hc⟩, rfl⟩
    have e := Nn_cast fa ν hfa n (by omega)
    exact ⟨⟨Nn_mono fa ν hfa k1 n hk1 hn1, Nn_mono fa ν hfa n k2 (by omega) hn2⟩,
      (good_affine fa ν hfa n _ e).mpr hc⟩

open Classical in
/-- The residue-pair coefficient `e(s,t) = G(s t)`. -/
noncomputable def ecoef (fa : ℕ) (ν : ℤ) (p : ℕ × ℕ) : ℂ := if good fa ν (p.1 * p.2) then 1 else 0

/-- `ξ_{st}(b) = e(s,t) 1_{b ≡ s (mm)} σ(b)`. -/
noncomputable def xiC (fa : ℕ) (ν : ℤ) (σ : ℕ → ℂ) (p : ℕ × ℕ) (b : ℕ) : ℂ :=
  if b % mm fa ν = p.1 then ecoef fa ν p * σ b else 0

/-- `γ_t(h) = 1_{h ≡ t (mm)} γ(h)`. -/
noncomputable def gaC (fa : ℕ) (ν : ℤ) (γ : ℕ → ℂ) (p : ℕ × ℕ) (h : ℕ) : ℂ :=
  if h % mm fa ν = p.2 then γ h else 0

theorem mm_pos (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) : 0 < mm fa ν := by
  have h1 : 0 < ν.natAbs := Int.natAbs_pos.mpr hν
  unfold mm M0
  exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) h1)

open Classical in
/-- Identity (1) of n121: `G(N) 𝔉(N) = ∑_{(s,t)} Fb ξ_{st} γ_t N`. -/
theorem class_identity (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (X : Data) (σ γ : ℕ → ℂ) (N : ℕ) :
    ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), TypeI.Fb X (xiC fa ν σ p) (gaC fa ν γ p) N =
      (if good fa ν N then (1 : ℂ) else 0) * TypeI.Fb X σ γ N := by
  have hm0 := mm_pos fa ν hfa hν
  unfold TypeI.Fb
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hdiv : TypeI.av a ∣ N
  · simp only [hdiv, ↓reduceIte]
    have hbh : TypeI.av a * (N / TypeI.av a) = N := Nat.mul_div_cancel' hdiv
    generalize TypeI.av a = b at hbh ⊢
    generalize N / b = h at hbh ⊢
    have key : ∀ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), xiC fa ν σ p b * gaC fa ν γ p h =
        if (b % mm fa ν, h % mm fa ν) = p then ecoef fa ν p * σ b * γ h else 0 := by
      rintro ⟨s, t⟩ _
      unfold xiC gaC
      by_cases h1 : b % mm fa ν = s <;> by_cases h2 : h % mm fa ν = t <;> simp [h1, h2]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    have hmem : (b % mm fa ν, h % mm fa ν) ∈ range (mm fa ν) ×ˢ range (mm fa ν) := by
      simp [Nat.mod_lt _ hm0]
    rw [if_pos hmem]
    have hg : good fa ν (b % mm fa ν * (h % mm fa ν)) ↔ good fa ν N := by
      rw [← good_mod fa ν (b % mm fa ν * (h % mm fa ν)), ← Nat.mul_mod, good_mod, hbh]
    unfold ecoef
    simp only [hg]
    split_ifs <;> ring
  · simp [hdiv]

theorem xiC_norm (fa : ℕ) (ν : ℤ) (σ : ℕ → ℂ) (hσ : ∀ n, ‖σ n‖ ≤ 1) (p : ℕ × ℕ) (b : ℕ) :
    ‖xiC fa ν σ p b‖ ≤ 1 := by
  unfold xiC ecoef
  split_ifs <;> simp [hσ]

theorem gaC_norm (fa : ℕ) (ν : ℤ) (γ : ℕ → ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) (p : ℕ × ℕ) (h : ℕ) :
    ‖gaC fa ν γ p h‖ ≤ 1 := by
  unfold gaC
  split_ifs <;> simp [hγ]

theorem range_facts (x : ℝ) (ν : ℤ) (hx : (ν.natAbs : ℝ) + 2 ≤ x) (n : ℕ) (hn : ⌊x⌋₊ < n) :
    ν.natAbs < n := by
  have h1 : x < n := Nat.lt_of_floor_lt hn
  have h2 : (ν.natAbs : ℝ) < n := by linarith
  exact_mod_cast h2

theorem lo_bound (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (k : ℕ) (hk : ν.natAbs < k) : 1 ≤ Nn fa ν k := by
  have e := Nn_cast fa ν hfa k hk
  have h1 : (k : ℤ) ≤ (fa : ℤ) * k := by
    have h0 : (1 : ℤ) ≤ fa := by exact_mod_cast hfa
    have h00 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h2 : -(ν.natAbs : ℤ) ≤ ν := by
    rw [Int.natCast_natAbs]; exact neg_abs_le ν
  have h3 : (ν.natAbs : ℤ) < k := by exact_mod_cast hk
  have : (1 : ℤ) ≤ ((Nn fa ν k : ℕ) : ℤ) := by rw [e]; linarith
  exact_mod_cast this

theorem hi_bound (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (x : ℝ) (hx : (ν.natAbs : ℝ) + 2 ≤ x) (k : ℕ)
    (hk1 : ⌊x⌋₊ < k) (hk2 : k ≤ ⌊2 * x⌋₊) :
    ((Nn fa ν k : ℕ) : ℝ) ≤ (2 * (fa : ℝ) + 1) * x := by
  have hn := range_facts x ν hx k hk1
  have e := Nn_cast fa ν hfa k hn
  have e' : ((Nn fa ν k : ℕ) : ℝ) = (fa : ℝ) * k + ν := by
    have : (((Nn fa ν k : ℕ) : ℤ) : ℝ) = (((fa : ℤ) * k + ν : ℤ) : ℝ) := by rw [e]
    push_cast at this
    exact this
  rw [e']
  have hx0 : 0 ≤ x := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hk : (k : ℝ) ≤ 2 * x := by
    have h1 := Nat.floor_le (show 0 ≤ 2 * x by linarith)
    have h2 : (k : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hk2
    linarith
  have hν : (ν : ℝ) ≤ x := by
    have h1 : ν ≤ (ν.natAbs : ℤ) := Int.le_natAbs
    have h2 : (ν : ℝ) ≤ ((ν.natAbs : ℤ) : ℝ) := by exact_mod_cast h1
    have h3 : ((ν.natAbs : ℤ) : ℝ) = (ν.natAbs : ℝ) := Int.cast_natCast _
    linarith
  have hfa0 : (0 : ℝ) ≤ fa := Nat.cast_nonneg _
  nlinarith

/-- Every class datum is admissible for `TIUnif`. -/
theorem adm (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (x : ℝ) (hx : (ν.natAbs : ℝ) + 2 ≤ x)
    (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) (hγ : ∀ h : ℕ, ‖γ h‖ ≤ 1) (hW : WOK x fa ν W)
    (k1 k2 : ℕ) (hk1 : ⌊x⌋₊ < k1) (hk12 : k1 ≤ k2) (hk2 : k2 ≤ ⌊2 * x⌋₊) (p : ℕ × ℕ) :
    TIAdm x fa ν (xiC fa ν (sig ξ) p) (gaC fa ν γ p) (fun y => ((W y : ℝ) : ℂ))
      (Nn fa ν k1) (Nn fa ν k2) := by
  refine ⟨fun n => xiC_norm fa ν _ (sig_norm_le ξ hξ) p n, fun n => gaC_norm fa ν γ hγ p n,
    lo_bound fa ν hfa k1 (range_facts x ν hx k1 hk1), hi_bound fa ν hfa x hx k2 (by omega) hk2, ?_, ?_⟩
  · intro y hy
    have hy' : W y ≠ 0 := by
      intro h; apply hy; simp [h]
    have hc := hW.1 y hy'
    have hd : ν.natAbs ∣ M0 fa ν := ⟨2 * fa, by unfold M0; ring⟩
    exact Nat.Coprime.coprime_dvd_right hd hc
  · intro y
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hW.2 y

/-- `F(n) = 𝔉(𝔞n + ν)`. -/
noncomputable def Fn (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (n : ℕ) : ℂ :=
  TypeI.Fb X (sig ξ) γ (Nn fa ν n)

/-- `A_n = ∑_{y ≤ Q, y ∣ n} W_y`. -/
noncomputable def An (x : ℝ) (W : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊, if y ∣ n then ((W y : ℝ) : ℂ) else 0

open Classical in
/-- `B_n = ∑_{r ≤ R0} ∑*_ψ ψ̄(ν) ψ(N(n)) V_r(N(n))`. -/
noncomputable def Bn (x : ℝ) (fa : ℕ) (ν : ℤ) (W : ℕ → ℝ) (R0 : ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ range ⌊R0⌋₊,
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        (ψ ((Nn fa ν n : ℕ) : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (Nn fa ν n))

/-- `z_n = 1_{(n, M0) = 1} F(n) (A_n - B_n)`. -/
noncomputable def zn (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (W : ℕ → ℝ) (R0 : ℝ) (n : ℕ) :
    ℂ :=
  if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * (An x W n - Bn x fa ν W R0 n) else 0

/-- Interchange of a dependent double sum with an independent one. -/
theorem swap3 {α δ M : Type*} {β : α → Type*} [AddCommMonoid M] (s : Finset α)
    (t : (a : α) → Finset (β a)) (u : Finset δ) (f : (a : α) → β a → δ → M) :
    ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t a, f a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t a, ∑ c ∈ u, f a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t a, f a b c :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t a, f a b c := Finset.sum_comm

theorem TI_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) :
    TI X ξ γ fa ν x lam W = ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((lam n : ℝ) : ℂ) *
      (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * An x W n else 0) := by
  unfold TI
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  unfold An Fn Nn
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, and_true, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  · simp [hc]

open Classical in
theorem MT_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) (R0 : ℝ) :
    MT X ξ γ fa ν x lam W R0 = ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, ((lam n : ℝ) : ℂ) *
      (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * Bn x fa ν W R0 n else 0) := by
  unfold MT
  simp_rw [Finset.sum_filter (fun n : ℕ => Nat.Coprime n (M0 fa ν)), Finset.mul_sum]
  rw [swap3]
  apply Finset.sum_congr rfl
  intro n _
  unfold Bn Fn Nn
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, ↓reduceIte]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro ψ _
    ring
  · simp [hc]

theorem Icc_eq_Ioc (a b : ℕ) : Icc (a + 1) b = Ioc a b := by
  ext n
  simp only [mem_Icc, mem_Ioc]
  omega

/-- `TI lam − MT lam = ∑_n lam(n) z_n` on the frozen interval. -/
theorem diff_eq (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x : ℝ) (lam W : ℕ → ℝ) (R0 : ℝ) :
    TI X ξ γ fa ν x lam W - MT X ξ γ fa ν x lam W R0 =
      ∑ n ∈ Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊, ((lam n : ℝ) : ℂ) * zn X ξ γ fa ν x W R0 n := by
  rw [TI_eq, MT_eq, ← Finset.sum_sub_distrib, Icc_eq_Ioc]
  apply Finset.sum_congr rfl
  intro n _
  unfold zn
  split_ifs <;> ring

open Classical in
theorem TLeft_sum (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (x : ℝ) (X : Data) (ξ γ : ℕ → ℂ)
    (W : ℕ → ℝ) (hW : WOK x fa ν W) (k1 k2 : ℕ) (hk1 : ν.natAbs < k1) (hk12 : k1 ≤ k2) :
    ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν),
        TypeI.TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p) (gaC fa ν γ p)
          (Nn fa ν k1) (Nn fa ν k2) =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * An x W n else 0) := by
  unfold TypeI.TLeft
  have step : ∀ y ∈ Icc 1 ⌊x ^ (9 / 20 : ℝ)⌋₊,
      ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), ((W y : ℝ) : ℂ) *
        ∑ N ∈ (Icc (Nn fa ν k1) (Nn fa ν k2)).filter (fun N : ℕ => (N : ℤ) ≡ ν [ZMOD (y : ℤ)]),
          TypeI.Fb X (xiC fa ν (sig ξ) p) (gaC fa ν γ p) N =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then
        (if y ∣ n then ((W y : ℝ) : ℂ) * Fn X ξ γ fa ν n else 0) else 0) := by
    intro y _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [class_identity fa ν hfa hν X (sig ξ) γ]
    rw [Finset.sum_filter]
    have hsw : ∀ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2),
        (if (N : ℤ) ≡ ν [ZMOD (y : ℤ)] then
          (if good fa ν N then (1 : ℂ) else 0) * TypeI.Fb X (sig ξ) γ N else 0) =
        if good fa ν N then (if (N : ℤ) ≡ ν [ZMOD (y : ℤ)] then TypeI.Fb X (sig ξ) γ N else 0)
          else 0 := by
      intro N _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hsw, transport fa ν hfa k1 k2 hk1 hk12, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [mem_Icc] at hn
    by_cases hc : Nat.Coprime n (M0 fa ν)
    · simp only [eq_true hc, ↓reduceIte]
      by_cases hWy : W y = 0
      · simp [hWy]
      · have hcop : Nat.Coprime y fa := by
          have hd : fa ∣ M0 fa ν := ⟨2 * ν.natAbs, by unfold M0; ring⟩
          exact Nat.Coprime.coprime_dvd_right hd (hW.1 y hWy)
        have hiff : ((Nn fa ν n : ℕ) : ℤ) ≡ ν [ZMOD (y : ℤ)] ↔ y ∣ n := by
          rw [Nn_cast fa ν hfa n (by omega), Int.modEq_iff_dvd]
          have : ν - ((fa : ℤ) * n + ν) = -((fa * n : ℕ) : ℤ) := by push_cast; ring
          rw [this, dvd_neg, Int.natCast_dvd_natCast]
          exact Nat.Coprime.dvd_mul_left hcop
        by_cases hyn : y ∣ n
        · rw [if_pos (hiff.mpr hyn), if_pos hyn]
          rfl
        · rw [if_neg (mt hiff.mp hyn), if_neg hyn, mul_zero]
    · simp [hc]
  rw [Finset.sum_comm, Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  unfold An
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, ↓reduceIte]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  · simp [hc]

open Classical in
theorem TMain_sum (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (x : ℝ) (X : Data) (ξ γ : ℕ → ℂ)
    (W : ℕ → ℝ) (R0 : ℝ) (k1 k2 : ℕ) (hk1 : ν.natAbs < k1) (hk12 : k1 ≤ k2) :
    ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν),
        TypeI.TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p) (gaC fa ν γ p)
          (Nn fa ν k1) (Nn fa ν k2) R0 =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n * Bn x fa ν W R0 n else 0) := by
  unfold TypeI.TMain
  rw [← swap3]
  have step : ∀ j ∈ range ⌊R0⌋₊, ∀ ψ ∈ (univ : Finset (DirichletCharacter ℂ (j + 1))).filter
      (fun ψ => ψ.IsPrimitive),
      ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), (starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) *
        ∑ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2), TypeI.Fb X (xiC fa ν (sig ξ) p) (gaC fa ν γ p) N *
          ψ (N : ZMod (j + 1)) * TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) N =
      ∑ n ∈ Icc k1 k2, (if Nat.Coprime n (M0 fa ν) then Fn X ξ γ fa ν n *
        ((starRingEnd ℂ) (ψ (ν : ZMod (j + 1))) * (ψ ((Nn fa ν n : ℕ) : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) (Nn fa ν n))) else 0) := by
    intro j _ ψ _
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, class_identity fa ν hfa hν X (sig ξ) γ]
    have hsw : ∀ N ∈ Icc (Nn fa ν k1) (Nn fa ν k2),
        (if good fa ν N then (1 : ℂ) else 0) * TypeI.Fb X (sig ξ) γ N * ψ (N : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) N =
        if good fa ν N then TypeI.Fb X (sig ξ) γ N * ψ (N : ZMod (j + 1)) *
          TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) (j + 1) N else 0 := by
      intro N _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hsw, transport fa ν hfa k1 k2 hk1 hk12, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold Fn
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun ψ hψ => step j hj ψ hψ)), swap3]
  apply Finset.sum_congr rfl
  intro n _
  unfold Bn
  by_cases hc : Nat.Coprime n (M0 fa ν)
  · simp only [eq_true hc, ↓reduceIte]
    simp_rw [Finset.mul_sum]
  · simp [hc]

/-- The class transport on `[k1, k2]`: `‖∑ z_n‖ ≤ mm² B0`. -/
theorem block (fa : ℕ) (ν : ℤ) (hfa : 1 ≤ fa) (hν : ν ≠ 0) (x : ℝ) (hx : (ν.natAbs : ℝ) + 2 ≤ x)
    (X : Data) (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (R0 B0 : ℝ)
    (hξ : ∀ p : ℕ, ‖ξ p‖ ≤ 1) (hγ : ∀ h : ℕ, ‖γ h‖ ≤ 1) (hW : WOK x fa ν W)
    (hU : TIUnif X x fa ν R0 B0) (k1 k2 : ℕ) (hk1 : ⌊x⌋₊ < k1) (hk12 : k1 ≤ k2)
    (hk2 : k2 ≤ ⌊2 * x⌋₊) :
    ‖∑ n ∈ Icc k1 k2, zn X ξ γ fa ν x W R0 n‖ ≤ ((mm fa ν : ℕ) : ℝ) ^ 2 * B0 := by
  have hk1' := range_facts x ν hx k1 hk1
  have hz : ∑ n ∈ Icc k1 k2, zn X ξ γ fa ν x W R0 n =
      ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν),
        (TypeI.TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p)
            (gaC fa ν γ p) (Nn fa ν k1) (Nn fa ν k2) -
          TypeI.TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) ν (xiC fa ν (sig ξ) p)
            (gaC fa ν γ p) (Nn fa ν k1) (Nn fa ν k2) R0) := by
    rw [Finset.sum_sub_distrib, TLeft_sum fa ν hfa hν x X ξ γ W hW k1 k2 hk1' hk12,
      TMain_sum fa ν hfa hν x X ξ γ W R0 k1 k2 hk1' hk12, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold zn
    split_ifs <;> ring
  rw [hz]
  calc _ ≤ ∑ p ∈ range (mm fa ν) ×ˢ range (mm fa ν), B0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        exact hU _ _ _ _ _ (adm fa ν hfa x hx ξ γ W hξ hγ hW k1 k2 hk1 hk12 hk2 p)
    _ = ((mm fa ν : ℕ) : ℝ) ^ 2 * B0 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- n93: `Cof2T12.T12Classes`, with `Ncl = (2𝔞²|ν|)²`, `x0 = |ν| + 2`. -/
theorem t12Classes : Cof2T12.T12Classes := by
  intro fa ν hfa hν
  refine ⟨((mm fa ν : ℕ) : ℝ) ^ 2, (ν.natAbs : ℝ) + 2, by positivity, ?_⟩
  intro x hx X ξ γ W R0 B0 hξ hγ hW hU
  have hx0 : 0 ≤ x := by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith
  have hfl : ⌊x⌋₊ + 1 ≤ ⌊2 * x⌋₊ := by
    rw [← Nat.floor_add_one hx0]
    exact Nat.floor_le_floor (by have := Nat.cast_nonneg (α := ℝ) ν.natAbs; linarith)
  rw [diff_eq]
  have h1 : ∑ n ∈ Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊, ((((fun _ => (1 : ℝ)) n : ℝ)) : ℂ) * zn X ξ γ fa ν x W R0 n =
      ∑ n ∈ Icc (⌊x⌋₊ + 1) ⌊2 * x⌋₊, zn X ξ γ fa ν x W R0 n := by
    apply Finset.sum_congr rfl
    intro n _
    simp
  rw [h1]
  exact block fa ν hfa hν x hx X ξ γ W R0 B0 hξ hγ hW hU (⌊x⌋₊ + 1) ⌊2 * x⌋₊ (by omega) hfl le_rfl

/-- Abel's inequality with prefix sums. -/
theorem abel_le (a : ℕ → ℝ) (z : ℕ → ℂ) (C : ℝ) (α β : ℕ) (hab : α ≤ β)
    (ha0 : ∀ k, α ≤ k → 0 ≤ a k) (hmono : ∀ k, α ≤ k → a k ≤ a (k + 1))
    (hP : ∀ k, α ≤ k → k ≤ β → ‖∑ n ∈ Icc α k, z n‖ ≤ C) :
    ‖∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n‖ ≤ 2 * a β * C := by
  have key : ∀ j, α + j ≤ β →
      ‖∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n - ((a (α + j) : ℝ) : ℂ) * ∑ n ∈ Icc α (α + j), z n‖ ≤
        (a (α + j) - a α) * C := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hPj := hP (α + j) (by omega) (by omega)
      have hm := hmono (α + j) (by omega)
      rw [show α + (j + 1) = α + j + 1 by omega, Finset.sum_Icc_succ_top (show α ≤ α + j + 1 by omega),
        Finset.sum_Icc_succ_top (show α ≤ α + j + 1 by omega)]
      have expand : (∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n + ((a (α + j + 1) : ℝ) : ℂ) * z (α + j + 1)) -
          ((a (α + j + 1) : ℝ) : ℂ) * (∑ n ∈ Icc α (α + j), z n + z (α + j + 1)) =
          (∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n - ((a (α + j) : ℝ) : ℂ) * ∑ n ∈ Icc α (α + j), z n) -
            (((a (α + j + 1) - a (α + j) : ℝ)) : ℂ) * ∑ n ∈ Icc α (α + j), z n := by
        push_cast; ring
      rw [expand]
      have hn2 : ‖(((a (α + j + 1) - a (α + j) : ℝ)) : ℂ) * ∑ n ∈ Icc α (α + j), z n‖ ≤
          (a (α + j + 1) - a (α + j)) * C := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hPj (by linarith)
      calc _ ≤ ‖∑ n ∈ Icc α (α + j), ((a n : ℝ) : ℂ) * z n - ((a (α + j) : ℝ) : ℂ) *
              ∑ n ∈ Icc α (α + j), z n‖ +
            ‖(((a (α + j + 1) - a (α + j) : ℝ)) : ℂ) * ∑ n ∈ Icc α (α + j), z n‖ := norm_sub_le _ _
        _ ≤ (a (α + j) - a α) * C + (a (α + j + 1) - a (α + j)) * C := add_le_add ih' hn2
        _ = (a (α + j + 1) - a α) * C := by ring
  have h := key (β - α) (by omega)
  rw [show α + (β - α) = β by omega] at h
  have hPb := hP β hab le_rfl
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hP α le_rfl hab)
  have haβ := ha0 β hab
  have haα := ha0 α le_rfl
  have h2 : ‖((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ ≤ a β * C := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg haβ]
    exact mul_le_mul_of_nonneg_left hPb haβ
  calc ‖∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n‖
      = ‖(∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n - ((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n) +
          ((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ := by rw [sub_add_cancel]
    _ ≤ ‖∑ n ∈ Icc α β, ((a n : ℝ) : ℂ) * z n - ((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ +
          ‖((a β : ℝ) : ℂ) * ∑ n ∈ Icc α β, z n‖ := norm_add_le _ _
    _ ≤ (a β - a α) * C + a β * C := add_le_add h h2
    _ ≤ 2 * a β * C := by nlinarith

/-- n106: `Cof2T12.T12Log`, with `Nlog = 4 (2𝔞²|ν|)²`, `Ce = 0`, `x0 = |ν| + 2`. -/
theorem t12Log : Cof2T12.T12Log := by
  intro c κ θ C2 B1 fa K0 hc hκ hθ hθκ hB1 hfa hK0 Cflat hCflat ν hν
  refine ⟨4 * ((mm fa ν : ℕ) : ℝ) ^ 2, 0, (ν.natAbs : ℝ) + 2, by positivity, le_refl 0, ?_⟩
  intro x hx X hXK ξ γ W Ct hBand hξ hγ hW hCt hU
  have hν1 : (1 : ℝ) ≤ ν.natAbs := by
    have : 1 ≤ ν.natAbs := Int.natAbs_pos.mpr hν
    exact_mod_cast this
  have hx3 : 3 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hfl : ⌊x⌋₊ + 1 ≤ ⌊2 * x⌋₊ := by
    rw [← Nat.floor_add_one hx0]
    exact Nat.floor_le_floor (by linarith)
  set B0 := Ct * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) with hB0def
  have hB0 : 0 ≤ B0 := by
    have h1 : 0 ≤ Real.log x ^ C2 := Real.rpow_nonneg hL.le _
    have h2 : 0 ≤ (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (Real.rpow_nonneg hL.le _) _
    have h3 : 0 ≤ Ct * x := mul_nonneg hCt hx0
    exact mul_nonneg (mul_nonneg h3 h1) h2
  rw [diff_eq]
  have hβpos : (1 : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by
    have : 1 ≤ ⌊2 * x⌋₊ := by omega
    exact_mod_cast this
  have hβle : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hlogβ : Real.log (⌊2 * x⌋₊ : ℝ) ≤ 2 * Real.log x := by
    have h1 : Real.log (⌊2 * x⌋₊ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hβle
    have h2 : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hab := abel_le (fun n : ℕ => Real.log (n : ℝ)) (zn X ξ γ fa ν x W (Real.log x ^ B1))
    (((mm fa ν : ℕ) : ℝ) ^ 2 * B0) (⌊x⌋₊ + 1) ⌊2 * x⌋₊ hfl
    (fun k hk => Real.log_nonneg (by
      have : 1 ≤ k := by omega
      exact_mod_cast this))
    (fun k hk => Real.log_le_log (by
      have : 1 ≤ k := by omega
      have : (1 : ℝ) ≤ k := by exact_mod_cast this
      linarith) (by push_cast; linarith))
    (fun k hk1 hk2 => block fa ν hfa hν x hx X ξ γ W (Real.log x ^ B1) B0 hξ hγ hW hU (⌊x⌋₊ + 1) k
      (by omega) hk1 hk2)
  have hm2 : 0 ≤ ((mm fa ν : ℕ) : ℝ) ^ 2 * B0 := mul_nonneg (by positivity) hB0
  calc _ ≤ 2 * Real.log (⌊2 * x⌋₊ : ℝ) * (((mm fa ν : ℕ) : ℝ) ^ 2 * B0) := hab
    _ ≤ 2 * (2 * Real.log x) * (((mm fa ν : ℕ) : ℝ) ^ 2 * B0) := by
        apply mul_le_mul_of_nonneg_right _ hm2
        linarith
    _ = (4 * ((mm fa ν : ℕ) : ℝ) ^ 2 * Ct + 0) * x * Real.log x ^ (C2 + 1) *
          (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_add_one hL.ne', hB0def]
        ring

end Cof2T12P1100

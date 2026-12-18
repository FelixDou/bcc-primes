import EngAsmPlan

/-!
# unit: local feasibility of `EngineAsm.Plan.CauchyStep` (the paper lines 881-883)

Fresh namespace `Cauchy852`. The only import is the frozen `EngAsmPlan` (sha256 1df57d7e...),
whose closure is the original 26-file chain under `EngAsmDefs` (sha256 35dc70961a6b83d0).
No frozen definition is restated: `Sf`, `Tf`, `Af`, `cf`, `Hs` below are helper abbreviations
that are definitionally the `let`s of `CauchyStep`.
-/

namespace Cauchy852

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead ArcsAL Complex
open ComplexConjugate
open Classical

/-! ## Helpers -/

/-- Every tuple product is positive: each coordinate is a prime of its band. -/
theorem aval_pos (X : Data) (a : Tup X) : 0 < aval a := by
  unfold aval
  apply Finset.prod_pos
  intro i _
  have h2 := (a i).2
  unfold P at h2
  exact (Finset.mem_filter.1 h2).2.pos

theorem aval_int_pos (X : Data) (a : Tup X) : (0 : ℤ) < ((aval a : ℕ) : ℤ) := by
  exact_mod_cast aval_pos X a

theorem aval_int_ne (X : Data) (a : Tup X) : ((aval a : ℕ) : ℤ) ≠ 0 :=
  (aval_int_pos X a).ne'

/-- The `S_Y(h)` of `CauchyStep` (the same text as its `let S`). -/
noncomputable def Sf (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (h : ℤ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0

/-- The `T_Y` of `CauchyStep` (the same text as its `let T`). -/
noncomputable def Tf (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) : ℂ :=
  ∑ a : Tup X, sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((aval a : ℕ) : ℤ) ∣ m * kk + ν then
        γ ((m * kk + ν) / ((aval a : ℕ) : ℤ)) * α m * β kk else 0

/-- The inner `(m, kk)` sum of `S_Y(h)` at a fixed tuple. -/
noncomputable def Af (X : Data) (ν : ℤ) (M N : ℝ) (α β : ℤ → ℂ) (a : Tup X) (h : ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
    if m * kk + ν = ((aval a : ℕ) : ℤ) * h then α m * β kk else 0

/-- The weight `ξ(a) η(a/Y)` of a tuple. -/
noncomputable def cf (X : Data) (k : Kern) (ξ : ℕ → ℂ) (a : Tup X) : ℂ :=
  sig ξ (aval a) * (k.η ((aval a : ℝ) / k.Y) : ℂ)

theorem Sf_eq (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (h : ℤ) :
    Sf X k ν M N ξ α β h = ∑ a : Tup X, cf X k ξ a * Af X ν M N α β a h := rfl

/-- All quotients `(m kk + ν)/a`: a finite set containing every `h` that can occur. -/
noncomputable def Hs (X : Data) (ν : ℤ) (M N : ℝ) : Finset ℤ :=
  ((Finset.univ : Finset (Tup X)) ×ˢ
      (Finset.Icc (1 : ℤ) ⌊2 * M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2 * N⌋)).image
    (fun p => (p.2.1 * p.2.2 + ν) / ((aval p.1 : ℕ) : ℤ))

theorem mem_Hs {X : Data} {ν : ℤ} {M N : ℝ} (a : Tup X) {m kk h : ℤ}
    (hm : m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋) (hk : kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋)
    (he : m * kk + ν = ((aval a : ℕ) : ℤ) * h) : h ∈ Hs X ν M N := by
  unfold Hs
  rw [Finset.mem_image]
  refine ⟨(a, m, kk), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hm, hk⟩
  · show (m * kk + ν) / ((aval a : ℕ) : ℤ) = h
    rw [he, Int.mul_ediv_cancel_left _ (aval_int_ne X a)]

theorem Sf_eq_zero_of_not_mem {X : Data} {k : Kern} {ν : ℤ} {M N : ℝ} {ξ : ℕ → ℂ}
    {α β : ℤ → ℂ} {h : ℤ} (hh : h ∉ Hs X ν M N) : Sf X k ν M N ξ α β h = 0 := by
  rw [Sf_eq]
  apply Finset.sum_eq_zero
  intro a _
  have : Af X ν M N α β a h = 0 := by
    unfold Af
    apply Finset.sum_eq_zero
    intro m hm
    apply Finset.sum_eq_zero
    intro kk hk
    rw [if_neg]
    intro he
    exact hh (mem_Hs a hm hk he)
  rw [this, mul_zero]

/-! ## Moving one finite sum inside several others -/

theorem swap4 {ι κ μ ρ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ) (v : Finset ρ)
    (f : ι → κ → μ → ρ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, f i j l q =
      ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ i ∈ s, f i j l q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

theorem swap5 {ι κ μ ρ τ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset μ) (v : Finset ρ)
    (w : Finset τ) (f : ι → κ → μ → ρ → τ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ p ∈ w, f i j l q p =
      ∑ j ∈ t, ∑ l ∈ u, ∑ q ∈ v, ∑ p ∈ w, ∑ i ∈ s, f i j l q p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]

/-! ## The linear identity: `T = ∑_h γ(h) S(h)` -/

theorem T_eq_sum (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ)
    (α β : ℤ → ℂ) :
    Tf X k ν M N γ ξ α β = ∑ h ∈ Hs X ν M N, γ h * Sf X k ν M N ξ α β h := by
  unfold Tf Sf
  simp only [Finset.mul_sum]
  rw [swap4]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_congr rfl fun kk hk => ?_
  by_cases hd : ((aval a : ℕ) : ℤ) ∣ m * kk + ν
  · rw [if_pos hd, Finset.sum_eq_single ((m * kk + ν) / ((aval a : ℕ) : ℤ))]
    · rw [if_pos (Int.mul_ediv_cancel' hd).symm]
      ring
    · intro h _ hne
      rw [if_neg, mul_zero, mul_zero]
      intro he
      apply hne
      rw [he, Int.mul_ediv_cancel_left _ (aval_int_ne X a)]
    · intro hn
      exact absurd (mem_Hs a hm hk (Int.mul_ediv_cancel' hd).symm) hn
  · rw [if_neg hd, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro h _
    rw [if_neg, mul_zero, mul_zero]
    intro he
    exact hd ⟨h, he⟩

/-! ## The quadratic identity at fixed `(a, b)` -/

theorem L_ab (a b : ℕ) (ha : 0 < a) (ν : ℤ) (Im In H : Finset ℤ)
    (hH : ∀ m ∈ Im, ∀ kk ∈ In, ∀ h : ℤ, m * kk + ν = (a : ℤ) * h → h ∈ H)
    (α β : ℤ → ℂ) :
    ∑ h ∈ H.filter (fun h => 0 < h),
      (∑ m ∈ Im, ∑ kk ∈ In, if m * kk + ν = (a : ℤ) * h then α m * β kk else 0) *
      conj (∑ r ∈ Im, ∑ s ∈ In, if r * s + ν = (b : ℤ) * h then α r * β s else 0)
    = ∑ m ∈ Im, ∑ kk ∈ In, ∑ r ∈ Im, ∑ s ∈ In,
        if rawQ ν a b m kk r s then α m * conj (α r) * β kk * conj (β s) else 0 := by
  simp only [map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [swap5]
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_congr rfl fun kk hk => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  by_cases hq : rawQ ν a b m kk r s
  · obtain ⟨h0, h0pos, e1, e2⟩ := hq
    rw [if_pos ⟨h0, h0pos, e1, e2⟩, Finset.sum_eq_single h0]
    · rw [if_pos e1, if_pos e2, map_mul]
      ring
    · intro h _ hne
      rw [if_neg, zero_mul]
      intro he
      apply hne
      exact mul_left_cancel₀ ha' (he.symm.trans e1)
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_filter]
      exact ⟨hH m hm kk hk h0 e1, h0pos⟩
  · rw [if_neg hq]
    apply Finset.sum_eq_zero
    intro h hh
    rw [Finset.mem_filter] at hh
    by_cases e1 : m * kk + ν = (a : ℤ) * h
    · by_cases e2 : r * s + ν = (b : ℤ) * h
      · exact absurd ⟨h, hh.2, e1, e2⟩ hq
      · rw [if_neg e2, map_zero, mul_zero]
    · rw [if_neg e1, zero_mul]

/-! ## The quadratic identity: `∑_{h>0} S(h) conj S(h) = ∑_{a,b} ...` -/

theorem quad (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) :
    ∑ h ∈ (Hs X ν M N).filter (fun h => 0 < h),
        Sf X k ν M N ξ α β h * conj (Sf X k ν M N ξ α β h) =
    ∑ a : Tup X, ∑ b : Tup X,
      sig ξ (aval a) * (starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a : ℝ) / k.Y) * k.η ((aval b : ℝ) / k.Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
          ∑ r ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ s ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
            if rawQ ν (aval a) (aval b) m kk r s then
              α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β s) else 0 := by
  have e1 : ∀ h, Sf X k ν M N ξ α β h * conj (Sf X k ν M N ξ α β h) =
      ∑ a : Tup X, ∑ b : Tup X, (cf X k ξ a * conj (cf X k ξ b)) *
        (Af X ν M N α β a h * conj (Af X ν M N α β b h)) := by
    intro h
    rw [Sf_eq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    ring
  rw [Finset.sum_congr rfl fun h _ => e1 h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  have hL := L_ab (aval a) (aval b) (aval_pos X a) ν (Finset.Icc (1 : ℤ) ⌊2 * M⌋)
    (Finset.Icc (1 : ℤ) ⌊2 * N⌋) (Hs X ν M N)
    (fun m hm kk hk h he => mem_Hs a hm hk he) α β
  unfold Af
  rw [hL]
  congr 1
  unfold cf
  rw [map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-! ## The support of `S` -/

theorem support_bound {X : Data} {k : Kern} {ν : ℤ} {M N : ℝ} {ξ : ℕ → ℂ} {α β : ℤ → ℂ}
    (hY : 0 < k.Y) (hη : ∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0)
    (hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν)
    (h : ℤ) (hS : Sf X k ν M N ξ α β h ≠ 0) :
    0 < h ∧ (h : ℝ) * k.Y ≤ 4 * M * N + ν := by
  rw [Sf_eq] at hS
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  have hηa : k.η ((aval a : ℝ) / k.Y) ≠ 0 := by
    intro h0
    apply ha
    unfold cf
    rw [h0]
    simp
  have hA : Af X ν M N α β a h ≠ 0 := right_ne_zero_of_mul ha
  unfold Af at hA
  obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  obtain ⟨kk, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  have he : m * kk + ν = ((aval a : ℕ) : ℤ) * h := by
    by_contra hne
    rw [if_neg hne] at hk'
    exact hk' rfl
  rw [if_pos he] at hk'
  have hp := hpos m hm kk hk (left_ne_zero_of_mul hk') (right_ne_zero_of_mul hk')
  have hApos := aval_int_pos X a
  have hhpos : 0 < h := by
    rw [he] at hp
    exact pos_of_mul_pos_right hp hApos.le
  refine ⟨hhpos, ?_⟩
  have hge : 1 ≤ (aval a : ℝ) / k.Y := by
    by_contra hlt
    push_neg at hlt
    exact hηa (hη _ (Or.inl hlt))
  have hYa : k.Y ≤ (aval a : ℝ) := by
    rwa [le_div_iff₀ hY, one_mul] at hge
  have hm1 := Finset.mem_Icc.1 hm
  have hk1 := Finset.mem_Icc.1 hk
  have hmR : (m : ℝ) ≤ 2 * M := le_trans (Int.cast_le.2 hm1.2) (Int.floor_le _)
  have hkR : (kk : ℝ) ≤ 2 * N := le_trans (Int.cast_le.2 hk1.2) (Int.floor_le _)
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1.1
  have hk0 : (1 : ℝ) ≤ kk := by exact_mod_cast hk1.1
  have heR : (m : ℝ) * kk + ν = (aval a : ℝ) * h := by exact_mod_cast he
  have hh1 : (0 : ℝ) < h := by exact_mod_cast hhpos
  have hmk : (m : ℝ) * kk ≤ 2 * M * (2 * N) :=
    mul_le_mul hmR hkR (by linarith) (by linarith)
  calc (h : ℝ) * k.Y ≤ (h : ℝ) * (aval a : ℝ) := mul_le_mul_of_nonneg_left hYa hh1.le
    _ = (m : ℝ) * kk + ν := by rw [heR]; ring
    _ ≤ 4 * M * N + ν := by linarith

/-! ## The main theorem, stated with the helper names -/

theorem main (X : Data) (k : Kern) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ)
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < k.Y) (hν : (|ν| : ℝ) ≤ M * N)
    (hV : ∀ i : Fin X.K, Vb X i ≠ 0)
    (hη : ∀ t : ℝ, (t < 1 ∨ 4 < t) → k.η t = 0)
    (hγ : ∀ h : ℤ, ‖γ h‖ ≤ 1)
    (hpos : ∀ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∀ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        α m ≠ 0 → β kk ≠ 0 → 0 < m * kk + ν) :
    (Function.support (Sf X k ν M N ξ α β)).Finite ∧
    (∀ h : ℤ, Sf X k ν M N ξ α β h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y) ∧
    Summable (fun h : ℤ => γ h * Sf X k ν M N ξ α β h) ∧
    Summable (fun h : {h : ℤ // 0 < h} => ‖Sf X k ν M N ξ α β h‖ ^ 2) ∧
    Tf X k ν M N γ ξ α β = ∑' h : ℤ, γ h * Sf X k ν M N ξ α β h ∧
    (((∑' h : {h : ℤ // 0 < h}, ‖Sf X k ν M N ξ α β h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β ∧
    ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) *
      ‖QXi X k ν M N ξ α β‖ := by
  set S := Sf X k ν M N ξ α β with hSdef
  set H := Hs X ν M N with hHdef
  have hSH : ∀ h, h ∉ H → S h = 0 := fun h hh => Sf_eq_zero_of_not_mem hh
  have hνle : (ν : ℝ) ≤ (|ν| : ℝ) := by
    have := le_abs_self (ν : ℝ)
    simpa using this
  -- (2) the support of S
  have h2 : ∀ h : ℤ, S h ≠ 0 → 0 < h ∧ (h : ℝ) ≤ (4 * M * N + (|ν| : ℝ)) / k.Y := by
    intro h hS
    obtain ⟨hp, hle⟩ := support_bound hY hη hpos h hS
    refine ⟨hp, ?_⟩
    rw [le_div_iff₀ hY]
    linarith
  -- (1) finiteness
  have h1 : (Function.support S).Finite := by
    apply (Finset.finite_toSet H).subset
    intro h hh
    by_contra hn
    exact hh (hSH h hn)
  -- (3) summability of γ S
  have h3 : Summable (fun h : ℤ => γ h * S h) := by
    apply summable_of_ne_finset_zero (s := H)
    intro h hh
    rw [hSH h hh, mul_zero]
  -- (4) summability of ‖S‖² on h > 0
  have h4 : Summable (fun h : {h : ℤ // 0 < h} => ‖S h‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := H.subtype (fun h => 0 < h))
    intro h hh
    rw [Finset.mem_subtype] at hh
    rw [hSH h hh, norm_zero]
    ring
  -- (5) T as a sum over h
  have h5 : Tf X k ν M N γ ξ α β = ∑' h : ℤ, γ h * S h := by
    rw [tsum_eq_sum (s := H) (fun h hh => by rw [hSH h hh, mul_zero])]
    exact T_eq_sum X k ν M N γ ξ α β
  -- (6) the exact identity
  have hR : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 =
      ∑ h ∈ H.filter (fun h => 0 < h), ‖S h‖ ^ 2 := by
    rw [tsum_eq_sum (s := H.subtype (fun h => 0 < h)) (fun h hh => by
      rw [Finset.mem_subtype] at hh
      rw [hSH h hh, norm_zero]
      ring)]
    exact Finset.sum_subtype_eq_sum_filter (fun h => ‖S h‖ ^ 2)
  have hP0 : ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (hV i)
  have h6 : (((∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2) : ℝ) : ℂ) =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ) * QXi X k ν M N ξ α β := by
    rw [hR]
    unfold QXi
    rw [mul_inv_cancel_left₀ hP0, ← quad X k ν M N ξ α β]
    push_cast
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Complex.mul_conj']
  -- (7) the inequality
  set z : ℝ := (4 * M * N + (|ν| : ℝ)) / k.Y with hzdef
  set I : Finset ℤ := Finset.Icc (1 : ℤ) ⌊z⌋ with hIdef
  have hSI : ∀ h, h ∉ I → S h = 0 := by
    intro h hh
    by_contra hne
    obtain ⟨hp, hle⟩ := h2 h hne
    apply hh
    rw [Finset.mem_Icc]
    exact ⟨hp, Int.le_floor.2 hle⟩
  have hT : Tf X k ν M N γ ξ α β = ∑ h ∈ I, γ h * S h := by
    rw [h5, tsum_eq_sum (s := I) (fun h hh => by rw [hSI h hh, mul_zero])]
  have hR' : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 = ∑ h ∈ I, ‖S h‖ ^ 2 := by
    rw [tsum_eq_sum (s := I.subtype (fun h => 0 < h)) (fun h hh => by
      rw [Finset.mem_subtype] at hh
      rw [hSI h hh, norm_zero]
      ring)]
    refine (Finset.sum_subtype_eq_sum_filter (fun h => ‖S h‖ ^ 2)).trans ?_
    rw [Finset.filter_true_of_mem]
    intro h hh
    have := (Finset.mem_Icc.1 hh).1
    omega
  have hRnn : 0 ≤ ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 :=
    tsum_nonneg fun h => sq_nonneg _
  have hPnn : 0 ≤ (∏ i : Fin X.K, Vb X i ^ 2 : ℝ) :=
    Finset.prod_nonneg fun i _ => sq_nonneg _
  have hRP : ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 =
      (∏ i : Fin X.K, Vb X i ^ 2) * ‖QXi X k ν M N ξ α β‖ := by
    have := congrArg (fun w : ℂ => ‖w‖) h6
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRnn,
      Real.norm_of_nonneg hPnn] at this
    exact this
  have hCS : ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := by
    rw [hT]
    calc ‖∑ h ∈ I, γ h * S h‖ ^ 2 ≤ (∑ h ∈ I, ‖S h‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          calc ‖∑ h ∈ I, γ h * S h‖ ≤ ∑ h ∈ I, ‖γ h * S h‖ := norm_sum_le _ _
            _ ≤ ∑ h ∈ I, ‖S h‖ := by
              apply Finset.sum_le_sum
              intro h _
              rw [norm_mul]
              calc ‖γ h‖ * ‖S h‖ ≤ 1 * ‖S h‖ :=
                    mul_le_mul_of_nonneg_right (hγ h) (norm_nonneg _)
                _ = ‖S h‖ := one_mul _
      _ ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hz0 : 0 ≤ z := by
    rw [hzdef]
    apply div_nonneg _ hY.le
    have : (0 : ℝ) ≤ (|ν| : ℝ) := by positivity
    positivity
  have hcard : (I.card : ℝ) ≤ 5 * M * N / k.Y := by
    have hcz : (I.card : ℝ) ≤ z := by
      rw [hIdef, Int.card_Icc, add_sub_cancel_right]
      have hf : 0 ≤ ⌊z⌋ := Int.floor_nonneg.2 hz0
      have hc : ((⌊z⌋.toNat : ℕ) : ℝ) = ((⌊z⌋ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hf]
      rw [hc]
      exact Int.floor_le z
    calc (I.card : ℝ) ≤ z := hcz
      _ ≤ 5 * M * N / k.Y := by
        rw [hzdef]
        apply div_le_div_of_nonneg_right _ hY.le
        linarith
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  calc ‖Tf X k ν M N γ ξ α β‖ ^ 2 ≤ (I.card : ℝ) * ∑ h ∈ I, ‖S h‖ ^ 2 := hCS
    _ = (I.card : ℝ) * ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 := by rw [hR']
    _ ≤ (5 * M * N / k.Y) * ∑' h : {h : ℤ // 0 < h}, ‖S h‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard hRnn
    _ = (5 * M * N / k.Y) * (∏ i : Fin X.K, Vb X i ^ 2) * ‖QXi X k ν M N ξ α β‖ := by
        rw [hRP]
        ring

/-- The frozen statement `EngineAsm.Plan.CauchyStep` (the paper lines 881-883). -/
theorem cauchyStep : EngineAsm.Plan.CauchyStep := by
  intro X k ν M N γ ξ α β hM hN hY hν hV hη hγ hpos
  exact main X k ν M N γ ξ α β hM hN hY hν hV hη hγ hpos

end Cauchy852

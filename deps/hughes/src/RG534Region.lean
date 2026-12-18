import RG534Grid

/-! unit, module 3 of 4: the region of a key, written as four conditions
`mm * r ≤ G(s,t)` (one per inequality of `InW`), and the count of ambiguous cubes
per column. -/

namespace RG534

open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487

/-- Key membership gives primitivity and `|z₂| ≤ T`. -/
theorem key_facts {X : Data} {ν : ℤ} {T : ℝ} {p : Key X} (hp : p ∈ keys X ν T) :
    Primitive p.1 ∧ |((p.1.2 : ℤ) : ℝ)| ≤ T := by
  classical
  unfold keys at hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hp1, _⟩ := hp
  rw [Finset.mem_product, Finset.mem_filter] at hp1
  obtain ⟨⟨hbox, hcnu⟩, _⟩ := hp1
  refine ⟨hcnu.1, ?_⟩
  unfold boxT at hbox
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hbox
  obtain ⟨_, h1, h2⟩ := hbox
  have hf : ((⌊T⌋ : ℤ) : ℝ) ≤ T := Int.floor_le T
  rw [abs_le]
  constructor
  · have : ((-⌊T⌋ : ℤ) : ℝ) ≤ ((p.1.2 : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith
  · have : ((p.1.2 : ℤ) : ℝ) ≤ ((⌊T⌋ : ℤ) : ℝ) := by exact_mod_cast h2
    linarith

/-- The four inequalities of `InW` at the real root `q`. -/
def P1 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  A ≤ (gEr ν A B q.1 q.2.1 q.2.2 z).1
def P2 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  (gEr ν A B q.1 q.2.1 q.2.2 z).1 ≤ 16 * A
def P3 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  B ≤ (gEr ν A B q.1 q.2.1 q.2.2 z).2
def P4 (ν : ℤ) (A B : ℝ) (z : Vec) (q : ℝ × ℝ × ℝ) : Prop :=
  (gEr ν A B q.1 q.2.1 q.2.2 z).2 ≤ 2 * B

theorem mem_region_iff {X : Data} {k : Kern} {ν : ℤ} {A B : ℝ} {p : Key X}
    {q : ℝ × ℝ × ℝ} :
    q ∈ region X k ν A B p ↔ q ∈ rootBox ∧
      (P1 ν A B p.1 q ∧ P2 ν A B p.1 q ∧ P3 ν A B p.1 q ∧ P4 ν A B p.1 q) ∧
      badRoot X k ν p.2.1 q.2.2 := Iff.rfl

theorem le_iff_of_eq_mul {X Y c g w : ℝ} (hc : 0 < c) (e : X - Y = c * (g - w)) :
    Y ≤ X ↔ w ≤ g := by
  constructor
  · intro h
    have h0 : 0 ≤ c * (g - w) := by rw [← e]; linarith
    have := (mul_nonneg_iff_of_pos_left hc).mp h0
    linarith
  · intro h
    have h0 : 0 ≤ c * (g - w) := mul_nonneg hc.le (by linarith)
    rw [← e] at h0
    linarith

/-- `m = ν z₂` as a real. -/
noncomputable def mz (ν : ℤ) (z : Vec) : ℝ := (ν : ℝ) * (z.2 : ℝ)

noncomputable def G1 (z : Vec) (s _t : ℝ) : ℝ := (z.1 : ℝ) - 1 / s
noncomputable def G2 (z : Vec) (s _t : ℝ) : ℝ := 16 / s - (z.1 : ℝ)
noncomputable def G3 (ν : ℤ) (A B : ℝ) (z : Vec) (s t : ℝ) : ℝ :=
  (z.1 : ℝ) - 1 / t - mz ν z / (A * B * s * t)
noncomputable def G4 (ν : ℤ) (A B : ℝ) (z : Vec) (s t : ℝ) : ℝ :=
  2 / t + mz ν z / (A * B * s * t) - (z.1 : ℝ)

theorem P1_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hs : 0 < q.1) :
    P1 ν A B z q ↔ mz ν z * q.2.2 ≤ G1 z q.1 q.2.1 := by
  unfold P1 G1 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hA hs)
  have h1 : A * q.1 * (1 / q.1) = A := by field_simp
  linear_combination h1

theorem P2_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hs : 0 < q.1) :
    P2 ν A B z q ↔ (-mz ν z) * q.2.2 ≤ G2 z q.1 q.2.1 := by
  unfold P2 G2 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hA hs)
  have h1 : A * q.1 * (16 / q.1) = 16 * A := by field_simp
  linear_combination (-1 : ℝ) * h1

theorem P3_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : 0 < q.1) (ht : 0 < q.2.1) :
    P3 ν A B z q ↔ mz ν z * q.2.2 ≤ G3 ν A B z q.1 q.2.1 := by
  unfold P3 G3 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hB ht)
  have h1 : B * q.2.1 * (1 / q.2.1) = B := by field_simp
  have h2 : B * q.2.1 * ((ν : ℝ) * (z.2 : ℝ) / (A * B * q.1 * q.2.1)) =
      (ν : ℝ) * (z.2 : ℝ) / (A * q.1) := by
    field_simp
  linear_combination h1 + h2

theorem P4_iff {ν : ℤ} {A B : ℝ} {z : Vec} {q : ℝ × ℝ × ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : 0 < q.1) (ht : 0 < q.2.1) :
    P4 ν A B z q ↔ (-mz ν z) * q.2.2 ≤ G4 ν A B z q.1 q.2.1 := by
  unfold P4 G4 mz
  simp only [gEr, tau]
  apply le_iff_of_eq_mul (mul_pos hB ht)
  have h1 : B * q.2.1 * (2 / q.2.1) = 2 * B := by field_simp
  have h2 : B * q.2.1 * ((ν : ℝ) * (z.2 : ℝ) / (A * B * q.1 * q.2.1)) =
      (ν : ℝ) * (z.2 : ℝ) / (A * q.1) := by
    field_simp
  linear_combination (-1 : ℝ) * h1 - h2

/-- The quotient term of `G3`, `G4` moves by at most `9h` when `(s,t)` moves by `h`. -/
theorem abs_quot_sub_le {m A B s t s0 t0 h : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hm : |m| ≤ A * B / 2) (hs : 1 ≤ s) (hs' : s ≤ 16) (ht : 1 ≤ t)
    (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (ht0' : t0 ≤ 2)
    (hds : |s - s0| ≤ h) (hdt : |t - t0| ≤ h) :
    |m / (A * B * s * t) - m / (A * B * s0 * t0)| ≤ 9 * h := by
  have hAB : 0 < A * B := mul_pos hA hB
  have hs0' : 0 < s := by linarith
  have ht0'' : 0 < t := by linarith
  have hs00 : 0 < s0 := by linarith
  have ht00 : 0 < t0 := by linarith
  have e : m / (A * B * s * t) - m / (A * B * s0 * t0) =
      (m / (A * B)) * (1 / (s * t) - 1 / (s0 * t0)) := by
    field_simp
  rw [e, abs_mul]
  have h1 : |m / (A * B)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hAB, div_le_iff₀ hAB]
    linarith
  have h2 : |1 / (s * t) - 1 / (s0 * t0)| ≤ |s * t - s0 * t0| :=
    abs_inv_sub_le (by nlinarith) (by nlinarith)
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have h3 : |s * t - s0 * t0| ≤ 18 * h := by
    have e2 : s * t - s0 * t0 = s * (t - t0) + t0 * (s - s0) := by ring
    rw [e2]
    have k1 : |s * (t - t0)| ≤ 16 * h := by
      rw [abs_mul, abs_of_pos hs0']
      exact mul_le_mul hs' hdt (abs_nonneg _) (by norm_num)
    have k2 : |t0 * (s - s0)| ≤ 2 * h := by
      rw [abs_mul, abs_of_pos ht00]
      exact mul_le_mul ht0' hds (abs_nonneg _) (by norm_num)
    calc |s * (t - t0) + t0 * (s - s0)| ≤ |s * (t - t0)| + |t0 * (s - s0)| := abs_add_le _ _
      _ ≤ 16 * h + 2 * h := add_le_add k1 k2
      _ = 18 * h := by ring
  calc |m / (A * B)| * |1 / (s * t) - 1 / (s0 * t0)| ≤ (1 / 2) * (18 * h) :=
        mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by norm_num)
    _ = 9 * h := by ring

section lip
variable {s t s0 t0 h : ℝ}

theorem G1_lip (z : Vec) (hs : 1 ≤ s) (hs0 : 1 ≤ s0) (hds : |s - s0| ≤ h) :
    |G1 z s t - G1 z s0 t0| ≤ 16 * h := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have e : G1 z s t - G1 z s0 t0 = 1 / s0 - 1 / s := by unfold G1; ring
  rw [e]
  calc |1 / s0 - 1 / s| ≤ |s0 - s| := abs_inv_sub_le hs0 hs
    _ = |s - s0| := abs_sub_comm _ _
    _ ≤ h := hds
    _ ≤ 16 * h := by linarith

theorem G2_lip (z : Vec) (hs : 1 ≤ s) (hs0 : 1 ≤ s0) (hds : |s - s0| ≤ h) :
    |G2 z s t - G2 z s0 t0| ≤ 16 * h := by
  have e : G2 z s t - G2 z s0 t0 = 16 * (1 / s - 1 / s0) := by unfold G2; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  have := abs_inv_sub_le hs hs0
  have h2 : |1 / s - 1 / s0| ≤ h := this.trans hds
  linarith

theorem G3_lip (ν : ℤ) (A B : ℝ) (z : Vec) (hA : 0 < A) (hB : 0 < B)
    (hm : |mz ν z| ≤ A * B / 2) (hs : 1 ≤ s) (hs' : s ≤ 16) (ht : 1 ≤ t)
    (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (ht0' : t0 ≤ 2)
    (hds : |s - s0| ≤ h) (hdt : |t - t0| ≤ h) :
    |G3 ν A B z s t - G3 ν A B z s0 t0| ≤ 16 * h := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have e : G3 ν A B z s t - G3 ν A B z s0 t0 =
      (1 / t0 - 1 / t) - (mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)) := by
    unfold G3; ring
  rw [e]
  have k1 : |1 / t0 - 1 / t| ≤ h := by
    calc |1 / t0 - 1 / t| ≤ |t0 - t| := abs_inv_sub_le ht0 ht
      _ = |t - t0| := abs_sub_comm _ _
      _ ≤ h := hdt
  have k2 := abs_quot_sub_le hA hB hm hs hs' ht hs0 ht0 ht0' hds hdt
  calc _ ≤ |1 / t0 - 1 / t| +
        |mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)| := abs_sub _ _
    _ ≤ h + 9 * h := add_le_add k1 k2
    _ ≤ 16 * h := by linarith

theorem G4_lip (ν : ℤ) (A B : ℝ) (z : Vec) (hA : 0 < A) (hB : 0 < B)
    (hm : |mz ν z| ≤ A * B / 2) (hs : 1 ≤ s) (hs' : s ≤ 16) (ht : 1 ≤ t)
    (hs0 : 1 ≤ s0) (ht0 : 1 ≤ t0) (ht0' : t0 ≤ 2)
    (hds : |s - s0| ≤ h) (hdt : |t - t0| ≤ h) :
    |G4 ν A B z s t - G4 ν A B z s0 t0| ≤ 16 * h := by
  have hh : 0 ≤ h := le_trans (abs_nonneg _) hds
  have e : G4 ν A B z s t - G4 ν A B z s0 t0 =
      2 * (1 / t - 1 / t0) + (mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)) := by
    unfold G4; ring
  rw [e]
  have k1 : |2 * (1 / t - 1 / t0)| ≤ 2 * h := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := (abs_inv_sub_le ht ht0).trans hdt
    linarith
  have k2 := abs_quot_sub_le hA hB hm hs hs' ht hs0 ht0 ht0' hds hdt
  calc _ ≤ |2 * (1 / t - 1 / t0)| +
        |mz ν z / (A * B * s * t) - mz ν z / (A * B * s0 * t0)| := abs_add_le _ _
    _ ≤ 2 * h + 9 * h := add_le_add k1 k2
    _ ≤ 16 * h := by linarith

end lip

/-- A cell on which `P` takes both truth values. -/
def ambP (P : ℝ × ℝ × ℝ → Prop) (Q : Cell) : Prop :=
  ∃ q ∈ Q.set, ∃ q' ∈ Q.set, P q ∧ ¬ P q'

open Classical in
/-- Per column, a condition `mm * r ≤ G(s,t)` with `|mm| ≥ 1` and `G` moving by at most
`16/N` across a base rectangle is ambiguous on at most 34 cubes. -/
theorem column_bound {N : ℕ} (hN : 1 ≤ N) (P : ℝ × ℝ × ℝ → Prop) (mm : ℝ) (G : ℝ → ℝ → ℝ)
    (hP : ∀ q ∈ rootBox, P q ↔ mm * q.2.2 ≤ G q.1 q.2.1) (hmm : 1 ≤ |mm|)
    (hLip : ∀ s t s0 t0 : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t → t ≤ 2 → 1 ≤ s0 → s0 ≤ 16 →
      1 ≤ t0 → t0 ≤ 2 → |s - s0| ≤ 1 / (N : ℝ) → |t - t0| ≤ 1 / (N : ℝ) →
      |G s t - G s0 t0| ≤ 16 / (N : ℝ))
    {i j : ℕ} (hi : i < 15 * N) (hj : j < N) :
    ((Finset.range N).filter (fun k => ambP P (mkCell N i j k))).card ≤ 34 := by
  classical
  have hn := npos hN
  have hi' : (i : ℝ) ≤ 15 * (N : ℝ) := by
    have : i ≤ 15 * N := hi.le
    exact_mod_cast this
  have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.le
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hn.le
  have hi15 : (i : ℝ) / N ≤ 15 := by rw [div_le_iff₀ hn]; linarith
  have hj1 : (j : ℝ) / N ≤ 1 := by rw [div_le_iff₀ hn]; linarith
  have ws : (1 + ((i : ℝ) + 1) / N) - (1 + (i : ℝ) / N) = 1 / (N : ℝ) := by ring
  have wt : (1 + ((j : ℝ) + 1) / N) - (1 + (j : ℝ) / N) = 1 / (N : ℝ) := by ring
  have hsub : (Finset.range N).filter (fun k => ambP P (mkCell N i j k)) ⊆
      (Finset.range N).filter (fun k : ℕ =>
        (N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) - 16 - 1 ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) + 16) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    obtain ⟨q, hq, q', hq', hPq, hPq'⟩ := hk.2
    have bq := mkCell_bounds hN hq
    have bq' := mkCell_bounds hN hq'
    have rq := mkCell_sub_rootBox hq
    have rq' := mkCell_sub_rootBox hq'
    obtain ⟨⟨rs1, rs2⟩, ⟨rt1, rt2⟩, _⟩ := rq
    obtain ⟨⟨rs1', rs2'⟩, ⟨rt1', rt2'⟩, _⟩ := rq'
    have dq1 : |q.1 - (1 + (i : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq.1.1, bq.1.2]
    have dq2 : |q.2.1 - (1 + (j : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq.2.1.1, bq.2.1.2]
    have dq1' : |q'.1 - (1 + (i : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq'.1.1, bq'.1.2]
    have dq2' : |q'.2.1 - (1 + (j : ℝ) / N)| ≤ 1 / (N : ℝ) := by
      rw [abs_le]; constructor <;> linarith [bq'.2.1.1, bq'.2.1.2]
    have hg := hLip q.1 q.2.1 (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) rs1 rs2 rt1 rt2
      (by linarith) (by linarith) (by linarith) (by linarith) dq1 dq2
    have hg' := hLip q'.1 q'.2.1 (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) rs1' rs2' rt1' rt2'
      (by linarith) (by linarith) (by linarith) (by linarith) dq1' dq2'
    exact amb_window hmm hn bq.2.2 bq'.2.2 hg hg' ((hP q (mkCell_sub_rootBox hq)).mp hPq)
      (fun h => hPq' ((hP q' (mkCell_sub_rootBox hq')).mpr h))
  refine le_trans (Finset.card_le_card hsub) ?_
  have hw := card_window N
    ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) - 16 - 1)
    ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) + 16) (by linarith)
  have h34 : ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) + 16) -
      ((N : ℝ) * (G (1 + (i : ℝ) / N) (1 + (j : ℝ) / N) / mm) - 16 - 1) + 1 = (34 : ℝ) := by
    ring
  rw [h34] at hw
  exact_mod_cast hw

open Classical in
/-- A condition constant on `rootBox` is ambiguous on no cell. -/
theorem column_const {N : ℕ} (P : ℝ × ℝ × ℝ → Prop)
    (hc : (∀ q ∈ rootBox, P q) ∨ (∀ q ∈ rootBox, ¬ P q)) (i j : ℕ) :
    ((Finset.range N).filter (fun k => ambP P (mkCell N i j k))).card ≤ 34 := by
  classical
  have e : (Finset.range N).filter (fun k => ambP P (mkCell N i j k)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro k _ ⟨q, hq, q', hq', h1, h2⟩
    rcases hc with hc | hc
    · exact h2 (hc q' (mkCell_sub_rootBox hq'))
    · exact hc q (mkCell_sub_rootBox hq) h1
  rw [e]
  simp

/-- A nonzero integer has absolute value at least one as a real. -/
theorem one_le_abs_intCast {x : ℤ} (hx : x ≠ 0) : (1 : ℝ) ≤ |(x : ℝ)| := by
  have h := Int.one_le_abs hx
  have : ((1 : ℤ) : ℝ) ≤ ((|x| : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_abs] at this
  simpa using this

/-- Standing data for one key. -/
structure Setup (ν : ℤ) (A B : ℝ) (z : Vec) : Prop where
  hν : ν ≠ 0
  hA : 2 ≤ A
  hB : 2 ≤ B
  hprim : Primitive z
  hm : |mz ν z| ≤ A * B / 2

/-- In the degenerate case `ν z₂ = 0`, each of the four conditions is constant on `rootBox`. -/
theorem degenerate {ν : ℤ} {A B : ℝ} {z : Vec} (S : Setup ν A B z) (h0 : mz ν z = 0) :
    ((∀ q ∈ rootBox, P1 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P1 ν A B z q)) ∧
    ((∀ q ∈ rootBox, P2 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P2 ν A B z q)) ∧
    ((∀ q ∈ rootBox, P3 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P3 ν A B z q)) ∧
    ((∀ q ∈ rootBox, P4 ν A B z q) ∨ (∀ q ∈ rootBox, ¬ P4 ν A B z q)) := by
  have hA : 0 < A := by linarith [S.hA]
  have hB : 0 < B := by linarith [S.hB]
  have hz2 : z.2 = 0 := by
    unfold mz at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (by exact_mod_cast h) S.hν
    · exact_mod_cast h
  have hz1 : z.1 = 1 ∨ z.1 = -1 := by
    have hp := S.hprim
    unfold Primitive at hp
    rw [hz2, Int.gcd_zero_right] at hp
    exact Int.natAbs_eq_iff.mp hp
  have hz1r : (z.1 : ℝ) = 1 ∨ (z.1 : ℝ) = -1 := by
    rcases hz1 with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  have hmz : mz ν z = 0 := h0
  -- facts on rootBox
  have box : ∀ q ∈ rootBox, 0 < q.1 ∧ 1 / q.1 ≤ 1 ∧ 1 ≤ 16 / q.1 ∧ 0 < q.2.1 ∧
      1 / q.2.1 ≤ 1 ∧ 1 ≤ 2 / q.2.1 ∧ 0 < 1 / q.1 ∧ 0 < 1 / q.2.1 ∧ 0 < 16 / q.1 ∧
      0 < 2 / q.2.1 := by
    intro q hq
    obtain ⟨⟨s1, s2⟩, ⟨t1, t2⟩, _⟩ := hq
    have hs : 0 < q.1 := by linarith
    have ht : 0 < q.2.1 := by linarith
    refine ⟨hs, (div_le_one hs).mpr s1, (one_le_div hs).mpr s2, ht, (div_le_one ht).mpr t1,
      (one_le_div ht).mpr t2, by positivity, by positivity, by positivity, by positivity⟩
  rcases hz1r with ha | ha
  · refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
    · intro q hq
      obtain ⟨hs, i1, _, _, _, _, _, _, _, _⟩ := box q hq
      rw [P1_iff hA hs, hmz]; unfold G1; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, i2, _, _, _, _, _, _, _⟩ := box q hq
      rw [P2_iff hA hs, hmz]; unfold G2; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, i3, _, _, _, _, _⟩ := box q hq
      rw [P3_iff hA hB hs ht]; unfold G3; rw [hmz, ha]; simp only [zero_div]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, _, i4, _, _, _, _⟩ := box q hq
      rw [P4_iff hA hB hs ht]; unfold G4; rw [hmz, ha]; simp only [zero_div]; linarith
  · refine ⟨Or.inr ?_, Or.inl ?_, Or.inr ?_, Or.inl ?_⟩
    · intro q hq
      obtain ⟨hs, _, _, _, _, _, p1, _, _, _⟩ := box q hq
      rw [P1_iff hA hs, hmz]; unfold G1; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, _, _, _, _, _, _, p3, _⟩ := box q hq
      rw [P2_iff hA hs, hmz]; unfold G2; rw [ha]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, _, _, _, p2, _, _⟩ := box q hq
      rw [P3_iff hA hB hs ht]; unfold G3; rw [hmz, ha]; simp only [zero_div]; linarith
    · intro q hq
      obtain ⟨hs, _, _, ht, _, _, _, _, _, p4⟩ := box q hq
      rw [P4_iff hA hB hs ht]; unfold G4; rw [hmz, ha]; simp only [zero_div]; linarith

open Classical in
/-- The column bound for each of the four conditions. -/
theorem columns {ν : ℤ} {A B : ℝ} {z : Vec} (S : Setup ν A B z) {N : ℕ} (hN : 1 ≤ N)
    {i j : ℕ} (hi : i < 15 * N) (hj : j < N) :
    ((Finset.range N).filter (fun k => ambP (P1 ν A B z) (mkCell N i j k))).card ≤ 34 ∧
    ((Finset.range N).filter (fun k => ambP (P2 ν A B z) (mkCell N i j k))).card ≤ 34 ∧
    ((Finset.range N).filter (fun k => ambP (P3 ν A B z) (mkCell N i j k))).card ≤ 34 ∧
    ((Finset.range N).filter (fun k => ambP (P4 ν A B z) (mkCell N i j k))).card ≤ 34 := by
  have hA : 0 < A := by linarith [S.hA]
  have hB : 0 < B := by linarith [S.hB]
  by_cases h0 : mz ν z = 0
  · obtain ⟨c1, c2, c3, c4⟩ := degenerate S h0
    exact ⟨column_const _ c1 i j, column_const _ c2 i j, column_const _ c3 i j,
      column_const _ c4 i j⟩
  · have hint : mz ν z = ((ν * z.2 : ℤ) : ℝ) := by unfold mz; push_cast; ring
    have hne : ν * z.2 ≠ 0 := by
      intro h
      apply h0
      rw [hint, h]
      simp
    have hm1 : 1 ≤ |mz ν z| := by rw [hint]; exact one_le_abs_intCast hne
    have hm1' : 1 ≤ |-mz ν z| := by rw [abs_neg]; exact hm1
    have hh : ∀ x : ℝ, 16 * (1 / (N : ℝ)) = 16 / (N : ℝ) := fun _ => by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine column_bound hN _ (mz ν z) (G1 z) ?_ hm1 ?_ hi hj
      · intro q hq
        exact P1_iff hA (by linarith [hq.1.1])
      · intro s t s0 t0 hs _ _ _ hs0 _ _ _ hds _
        rw [← hh 0]
        exact G1_lip z hs hs0 hds
    · refine column_bound hN _ (-mz ν z) (G2 z) ?_ hm1' ?_ hi hj
      · intro q hq
        exact P2_iff hA (by linarith [hq.1.1])
      · intro s t s0 t0 hs _ _ _ hs0 _ _ _ hds _
        rw [← hh 0]
        exact G2_lip z hs hs0 hds
    · refine column_bound hN _ (mz ν z) (G3 ν A B z) ?_ hm1 ?_ hi hj
      · intro q hq
        exact P3_iff hA hB (by linarith [hq.1.1]) (by linarith [hq.2.1.1])
      · intro s t s0 t0 hs hs' ht _ hs0 _ ht0 ht0' hds hdt
        rw [← hh 0]
        exact G3_lip ν A B z hA hB S.hm hs hs' ht hs0 ht0 ht0' hds hdt
    · refine column_bound hN _ (-mz ν z) (G4 ν A B z) ?_ hm1' ?_ hi hj
      · intro q hq
        exact P4_iff hA hB (by linarith [hq.1.1]) (by linarith [hq.2.1.1])
      · intro s t s0 t0 hs hs' ht _ hs0 _ ht0 ht0' hds hdt
        rw [← hh 0]
        exact G4_lip ν A B z hA hB S.hm hs hs' ht hs0 ht0 ht0' hds hdt

end RG534

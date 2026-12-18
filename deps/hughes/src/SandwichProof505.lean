import RootSandwich479

/-! Gate proof of n69 Sandwich.
Construction: reference point `r = a`, `φ_j = 1/τ_j(a)`, `h = 256 |ν| Z2 δ`, `C = 16 |ν| Z2/(A B)`.
On the slab `|1/τ_j(r) - φ_j| ≤ h`; the `t`-correction `ν z_2/(A s)` is at most `B C τ` in absolute value.
Outer: `s ∈ [max(1, φ_j - h), min(16, 16(φ_j + h))]`, `t ∈ [max(1, φ_j - h - C), min(2, 2φ_j + 2h + C)]`.
Inner: `s ∈ [max(1, φ_j + h), min(16, 16(φ_j - h))]`, `t ∈ [max(1, φ_j + h + C), min(2, 2φ_j - 2h - C)]`.
Area gap `≤ 15 (6h + 4C) + 34 h = 124 h + 60 C`, below the frozen bound. -/

namespace SandwichProof505
open Reg Count Dirty Engine EngineRoot RootDecomp479

lemma fmax_ge_b {n : ℕ} (b : ℝ) (f : Fin n → ℝ) : b ≤ Finset.univ.fold max b f :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

lemma fmax_ge {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (j : Fin n) : f j ≤ Finset.univ.fold max b f :=
  (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)

lemma fmax_le {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (c : ℝ) (hb : b ≤ c) (hf : ∀ j, f j ≤ c) :
    Finset.univ.fold max b f ≤ c :=
  (Finset.fold_max_le _).2 ⟨hb, fun j _ => hf j⟩

lemma fmin_le_b {n : ℕ} (b : ℝ) (f : Fin n → ℝ) : Finset.univ.fold min b f ≤ b :=
  (Finset.fold_min_le _).2 (Or.inl le_rfl)

lemma fmin_le {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (j : Fin n) : Finset.univ.fold min b f ≤ f j :=
  (Finset.fold_min_le _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)

lemma le_fmin {n : ℕ} (b : ℝ) (f : Fin n → ℝ) (c : ℝ) (hb : c ≤ b) (hf : ∀ j, c ≤ f j) :
    c ≤ Finset.univ.fold min b f :=
  (Finset.le_fold_min _).2 ⟨hb, fun j _ => hf j⟩

/-- `τ` moves by at most `|ν| Z2 δ` on the slab. -/
lemma tau_var {ν : ℤ} {Z2 a δ r : ℝ} {z : Vec} (hz : |((z.2 : ℤ) : ℝ)| ≤ Z2)
    (hr : r ∈ Set.Ico a (a + δ)) (hδ : 0 < δ) :
    |tau ((ν : ℝ) * r) z - tau ((ν : ℝ) * a) z| ≤ |(ν : ℝ)| * Z2 * δ := by
  have e : tau ((ν : ℝ) * r) z - tau ((ν : ℝ) * a) z = -((ν : ℝ) * (r - a) * ((z.2 : ℤ) : ℝ)) := by
    unfold tau; ring
  rw [e, abs_neg, abs_mul, abs_mul]
  have h1 : |r - a| ≤ δ := by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  calc |(ν : ℝ)| * |r - a| * |((z.2 : ℤ) : ℝ)| ≤ |(ν : ℝ)| * δ * |((z.2 : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (abs_nonneg _)
    _ ≤ |(ν : ℝ)| * δ * Z2 := mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg _) hδ.le)
    _ = |(ν : ℝ)| * Z2 * δ := by ring

/-- `1/τ` moves by at most `256 u` when `τ` moves by `u` inside `[1/16, 16]`. -/
lemma inv_var {τr τa u : ℝ} (hr1 : 1 / 16 ≤ τr) (ha1 : 1 / 16 ≤ τa) (hd : |τr - τa| ≤ u) :
    1 / τa - 256 * u ≤ 1 / τr ∧ 1 / τr ≤ 1 / τa + 256 * u := by
  have hr0 : 0 < τr := by linarith
  have ha0 : 0 < τa := by linarith
  have key : 1 / τr - 1 / τa = (τa - τr) * ((1 / τr) * (1 / τa)) := by
    field_simp
  have hy : 1 / τr ≤ 16 := by rw [div_le_iff₀ hr0]; linarith
  have hφ : 1 / τa ≤ 16 := by rw [div_le_iff₀ ha0]; linarith
  have hp0 : 0 ≤ (1 / τr) * (1 / τa) :=
    mul_nonneg (one_div_nonneg.mpr hr0.le) (one_div_nonneg.mpr ha0.le)
  have hp : (1 / τr) * (1 / τa) ≤ 256 := by
    have := mul_le_mul hy hφ (one_div_nonneg.mpr ha0.le) (by norm_num)
    linarith
  have hd' : |τa - τr| ≤ u := by rwa [abs_sub_comm]
  have hu0 : 0 ≤ u := le_trans (abs_nonneg _) hd
  have hb : |1 / τr - 1 / τa| ≤ 256 * u := by
    rw [key, abs_mul, abs_of_nonneg hp0]
    calc |τa - τr| * ((1 / τr) * (1 / τa)) ≤ u * 256 := mul_le_mul hd' hp hp0 hu0
      _ = 256 * u := by ring
  rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- The `t`-correction of `gEr` is at most `B C τ`. -/
lemma w_bound {ν : ℤ} {A B s τ Z2 z2 : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 1 ≤ s)
    (hτ : 1 / 16 ≤ τ) (hz : |z2| ≤ Z2) :
    |(ν : ℝ) * z2 / (A * s)| ≤ B * (16 * |(ν : ℝ)| * Z2 / (A * B)) * τ := by
  have hAs : 0 < A * s := mul_pos hA (by linarith)
  have hA' : A ≠ 0 := hA.ne'
  have hB' : B ≠ 0 := hB.ne'
  rw [abs_div, abs_mul, abs_of_pos hAs]
  have e : B * (16 * |(ν : ℝ)| * Z2 / (A * B)) * τ = (16 * τ) * (|(ν : ℝ)| * Z2 / A) := by
    field_simp
  rw [e]
  have hZ0 : 0 ≤ Z2 := le_trans (abs_nonneg _) hz
  have h1 : |(ν : ℝ)| * |z2| / (A * s) ≤ |(ν : ℝ)| * Z2 / A := by
    rw [div_le_div_iff₀ hAs hA]
    have k1 : |(ν : ℝ)| * |z2| * A ≤ |(ν : ℝ)| * Z2 * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) hA.le
    have k2 : |(ν : ℝ)| * Z2 * A ≤ |(ν : ℝ)| * Z2 * (A * s) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (abs_nonneg _) hZ0)
    linarith
  have h2 : 0 ≤ |(ν : ℝ)| * Z2 / A := div_nonneg (mul_nonneg (abs_nonneg _) hZ0) hA.le
  have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 16 * τ by linarith) h2
  linarith

/-- Inner containment at one point. -/
lemma inner_pt {A B s t0 τ y φ h Cc w : ℝ} (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ)
    (hyτ : y * τ = 1) (hy1 : φ - h ≤ y) (hy2 : y ≤ φ + h) (hw : |w| ≤ B * Cc * τ)
    (hs1 : φ + h ≤ s) (hs2 : s ≤ 16 * (φ - h)) (ht1 : φ + h + Cc ≤ t0)
    (ht2 : t0 ≤ 2 * φ - 2 * h - Cc) :
    InW A B (A * s * τ, B * t0 * τ - w) := by
  have hw1 := le_abs_self w
  have hw2 := neg_abs_le w
  have e1 : 1 ≤ s * τ := by
    have := mul_le_mul_of_nonneg_right (show y ≤ s by linarith) hτ.le
    linarith
  have e2 : s * τ ≤ 16 := by
    have := mul_le_mul_of_nonneg_right (show s ≤ 16 * y by linarith) hτ.le
    have k : 16 * y * τ = 16 := by rw [mul_assoc, hyτ, mul_one]
    linarith
  have e3 : 1 + Cc * τ ≤ t0 * τ := by
    have := mul_le_mul_of_nonneg_right (show y + Cc ≤ t0 by linarith) hτ.le
    have k : (y + Cc) * τ = 1 + Cc * τ := by rw [add_mul, hyτ]
    linarith
  have e4 : t0 * τ ≤ 2 - Cc * τ := by
    have := mul_le_mul_of_nonneg_right (show t0 ≤ 2 * y - Cc by linarith) hτ.le
    have k : (2 * y - Cc) * τ = 2 - Cc * τ := by rw [sub_mul, mul_assoc, hyτ, mul_one]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show A ≤ A * s * τ
    have := mul_le_mul_of_nonneg_left e1 hA.le
    have k : A * (s * τ) = A * s * τ := by ring
    linarith
  · show A * s * τ ≤ 16 * A
    have := mul_le_mul_of_nonneg_left e2 hA.le
    have k : A * (s * τ) = A * s * τ := by ring
    linarith
  · show B ≤ B * t0 * τ - w
    have := mul_le_mul_of_nonneg_left e3 hB.le
    have k : B * (t0 * τ) = B * t0 * τ := by ring
    have k2 : B * (1 + Cc * τ) = B + B * Cc * τ := by ring
    linarith
  · show B * t0 * τ - w ≤ 2 * B
    have := mul_le_mul_of_nonneg_left e4 hB.le
    have k : B * (t0 * τ) = B * t0 * τ := by ring
    have k2 : B * (2 - Cc * τ) = 2 * B - B * Cc * τ := by ring
    linarith

/-- Outer containment at one point. -/
lemma outer_pt {A B s t0 τ y φ h Cc w : ℝ} (hA : 0 < A) (hB : 0 < B) (hτ : 0 < τ)
    (hyτ : y * τ = 1) (hy0 : 0 < y) (hy1 : φ - h ≤ y) (hy2 : y ≤ φ + h)
    (hw : |w| ≤ B * Cc * τ) (hin : InW A B (A * s * τ, B * t0 * τ - w)) :
    φ - h ≤ s ∧ s ≤ 16 * (φ + h) ∧ φ - h - Cc ≤ t0 ∧ t0 ≤ 2 * φ + 2 * h + Cc := by
  obtain ⟨i1, i2, i3, i4⟩ := hin
  have i1' : A ≤ A * s * τ := i1
  have i2' : A * s * τ ≤ 16 * A := i2
  have i3' : B ≤ B * t0 * τ - w := i3
  have i4' : B * t0 * τ - w ≤ 2 * B := i4
  have hw1 := le_abs_self w
  have hw2 := neg_abs_le w
  have ks : s * τ * y = s := by
    calc s * τ * y = s * (y * τ) := by ring
      _ = s := by rw [hyτ, mul_one]
  have kt : t0 * τ * y = t0 := by
    calc t0 * τ * y = t0 * (y * τ) := by ring
      _ = t0 := by rw [hyτ, mul_one]
  have kc : Cc * τ * y = Cc := by
    calc Cc * τ * y = Cc * (y * τ) := by ring
      _ = Cc := by rw [hyτ, mul_one]
  have e1 : 1 ≤ s * τ := le_of_mul_le_mul_left (by linarith [i1'] : A * 1 ≤ A * (s * τ)) hA
  have e2 : s * τ ≤ 16 := le_of_mul_le_mul_left (by linarith [i2'] : A * (s * τ) ≤ A * 16) hA
  have e3 : 1 - Cc * τ ≤ t0 * τ :=
    le_of_mul_le_mul_left (by nlinarith [i3'] : B * (1 - Cc * τ) ≤ B * (t0 * τ)) hB
  have e4 : t0 * τ ≤ 2 + Cc * τ :=
    le_of_mul_le_mul_left (by nlinarith [i4'] : B * (t0 * τ) ≤ B * (2 + Cc * τ)) hB
  have f1 := mul_le_mul_of_nonneg_right e1 hy0.le
  have f2 := mul_le_mul_of_nonneg_right e2 hy0.le
  have f3 := mul_le_mul_of_nonneg_right e3 hy0.le
  have f4 := mul_le_mul_of_nonneg_right e4 hy0.le
  have g3 : (1 - Cc * τ) * y = y - Cc := by
    have : (1 - Cc * τ) * y = y - Cc * τ * y := by ring
    rw [this, kc]
  have g4 : (2 + Cc * τ) * y = 2 * y + Cc := by
    have : (2 + Cc * τ) * y = 2 * y + Cc * τ * y := by ring
    rw [this, kc]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem sandwich : Sandwich := by
  intro ν A B Z2 a δ n z hA hB hδ hZ2 hz hτ
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = |(ν : ℝ)| * Z2 * δ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 256 * u := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = 16 * |(ν : ℝ)| * Z2 / (A * B) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg (mul_nonneg (abs_nonneg _) hZ2) hδ.le
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  have hC0 : 0 ≤ Cc := by
    rw [hCc]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hZ2) (mul_pos hA hB).le
  have ha : a ∈ Set.Ico a (a + δ) := ⟨le_refl a, by linarith⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → ℝ, ∀ j, φ j = 1 / tau ((ν : ℝ) * a) (z j) :=
    ⟨fun j => 1 / tau ((ν : ℝ) * a) (z j), fun _ => rfl⟩
  have hpos : ∀ j, ∀ r ∈ Set.Ico a (a + δ), 0 < tau ((ν : ℝ) * r) (z j) := fun j r hr => by
    linarith [(hτ j r hr).1]
  have hvar : ∀ j, ∀ r ∈ Set.Ico a (a + δ),
      φ j - h ≤ 1 / tau ((ν : ℝ) * r) (z j) ∧ 1 / tau ((ν : ℝ) * r) (z j) ≤ φ j + h := by
    intro j r hr
    have := inv_var (hτ j r hr).1 (hτ j a ha).1 (tau_var (ν := ν) (hz j) hr hδ)
    rw [hφ j, hh, hu]
    exact this
  have hwb : ∀ j, ∀ r ∈ Set.Ico a (a + δ), ∀ s : ℝ, 1 ≤ s →
      |(ν : ℝ) * (((z j).2 : ℤ) : ℝ) / (A * s)| ≤ B * Cc * tau ((ν : ℝ) * r) (z j) := by
    intro j r hr s hs
    rw [hCc]
    exact w_bound hA hB hs (hτ j r hr).1 (hz j)
  have hyτ : ∀ j, ∀ r ∈ Set.Ico a (a + δ), 1 / tau ((ν : ℝ) * r) (z j) * tau ((ν : ℝ) * r) (z j) = 1 :=
    fun j r hr => one_div_mul_cancel (hpos j r hr).ne'
  -- the eight edges
  obtain ⟨sO1, hsO1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j - h) := ⟨_, rfl⟩
  obtain ⟨sO2, hsO2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 16 (fun j => 16 * (φ j + h)) := ⟨_, rfl⟩
  obtain ⟨sI1, hsI1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j + h) := ⟨_, rfl⟩
  obtain ⟨sI2, hsI2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 16 (fun j => 16 * (φ j - h)) := ⟨_, rfl⟩
  obtain ⟨tO1, htO1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j - h - Cc) := ⟨_, rfl⟩
  obtain ⟨tO2, htO2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 2 (fun j => 2 * φ j + 2 * h + Cc) :=
    ⟨_, rfl⟩
  obtain ⟨tI1, htI1⟩ : ∃ v : ℝ, v = Finset.univ.fold max 1 (fun j => φ j + h + Cc) := ⟨_, rfl⟩
  obtain ⟨tI2, htI2⟩ : ∃ v : ℝ, v = Finset.univ.fold min 2 (fun j => 2 * φ j - 2 * h - Cc) :=
    ⟨_, rfl⟩
  -- basic fold facts
  have sO1_b : 1 ≤ sO1 := hsO1 ▸ fmax_ge_b _ _
  have sO1_f : ∀ j, φ j - h ≤ sO1 := fun j => hsO1 ▸ fmax_ge _ (fun j => φ j - h) j
  have sO2_b : sO2 ≤ 16 := hsO2 ▸ fmin_le_b _ _
  have sO2_f : ∀ j, sO2 ≤ 16 * (φ j + h) := fun j => hsO2 ▸ fmin_le _ (fun j => 16 * (φ j + h)) j
  have sI1_b : 1 ≤ sI1 := hsI1 ▸ fmax_ge_b _ _
  have sI1_f : ∀ j, φ j + h ≤ sI1 := fun j => hsI1 ▸ fmax_ge _ (fun j => φ j + h) j
  have sI2_b : sI2 ≤ 16 := hsI2 ▸ fmin_le_b _ _
  have sI2_f : ∀ j, sI2 ≤ 16 * (φ j - h) := fun j => hsI2 ▸ fmin_le _ (fun j => 16 * (φ j - h)) j
  have tO1_b : 1 ≤ tO1 := htO1 ▸ fmax_ge_b _ _
  have tO1_f : ∀ j, φ j - h - Cc ≤ tO1 := fun j => htO1 ▸ fmax_ge _ (fun j => φ j - h - Cc) j
  have tO2_b : tO2 ≤ 2 := htO2 ▸ fmin_le_b _ _
  have tO2_f : ∀ j, tO2 ≤ 2 * φ j + 2 * h + Cc := fun j =>
    htO2 ▸ fmin_le _ (fun j => 2 * φ j + 2 * h + Cc) j
  have tI1_b : 1 ≤ tI1 := htI1 ▸ fmax_ge_b _ _
  have tI1_f : ∀ j, φ j + h + Cc ≤ tI1 := fun j => htI1 ▸ fmax_ge _ (fun j => φ j + h + Cc) j
  have tI2_b : tI2 ≤ 2 := htI2 ▸ fmin_le_b _ _
  have tI2_f : ∀ j, tI2 ≤ 2 * φ j - 2 * h - Cc := fun j =>
    htI2 ▸ fmin_le _ (fun j => 2 * φ j - 2 * h - Cc) j
  -- nesting
  have n1 : sO1 ≤ sI1 := by
    rw [hsO1]; exact fmax_le _ _ _ sI1_b (fun j => (by linarith [sI1_f j] : φ j - h ≤ sI1))
  have n2 : sI2 ≤ sO2 := by
    rw [hsO2]; exact le_fmin _ _ _ sI2_b (fun j => (by linarith [sI2_f j] : sI2 ≤ 16 * (φ j + h)))
  have n3 : tO1 ≤ tI1 := by
    rw [htO1]; exact fmax_le _ _ _ tI1_b (fun j => (by linarith [tI1_f j] : φ j - h - Cc ≤ tI1))
  have n4 : tI2 ≤ tO2 := by
    rw [htO2]; exact le_fmin _ _ _ tI2_b
      (fun j => (by linarith [tI2_f j] : tI2 ≤ 2 * φ j + 2 * h + Cc))
  -- gaps between edges
  have d1 : sI1 ≤ sO1 + 2 * h := by
    rw [hsI1]; exact fmax_le _ _ _ (by linarith)
      (fun j => (by linarith [sO1_f j] : φ j + h ≤ sO1 + 2 * h))
  have d2 : sO2 - 32 * h ≤ sI2 := by
    rw [hsI2]; exact le_fmin _ _ _ (by linarith)
      (fun j => (by linarith [sO2_f j] : sO2 - 32 * h ≤ 16 * (φ j - h)))
  have d3 : tI1 ≤ tO1 + 2 * h + 2 * Cc := by
    rw [htI1]; exact fmax_le _ _ _ (by linarith)
      (fun j => (by linarith [tO1_f j] : φ j + h + Cc ≤ tO1 + 2 * h + 2 * Cc))
  have d4 : tO2 - 4 * h - 2 * Cc ≤ tI2 := by
    rw [htI2]; exact le_fmin _ _ _ (by linarith)
      (fun j => (by linarith [tO2_f j] : tO2 - 4 * h - 2 * Cc ≤ 2 * φ j - 2 * h - Cc))
  refine ⟨⟨sI1, sI2⟩, ⟨tI1, tI2⟩, ⟨sO1, sO2⟩, ⟨tO1, tO2⟩, sO1_b, sO2_b, tO1_b, tO2_b, n1, n2, n3, n4,
    ?_, ?_, ?_⟩
  · -- inner containment
    intro r hr s hs t0 ht j
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨ht1, ht2⟩ := ht
    have hs1' : sI1 ≤ s := hs1
    have hs2' : s ≤ sI2 := hs2
    have ht1' : tI1 ≤ t0 := ht1
    have ht2' : t0 ≤ tI2 := ht2
    show InW A B (A * s * tau ((ν : ℝ) * r) (z j),
      B * t0 * tau ((ν : ℝ) * r) (z j) - (ν : ℝ) * (((z j).2 : ℤ) : ℝ) / (A * s))
    exact inner_pt hA hB (hpos j r hr) (hyτ j r hr) (hvar j r hr).1 (hvar j r hr).2
      (hwb j r hr s (by linarith)) (by linarith [sI1_f j]) (by linarith [sI2_f j])
      (by linarith [tI1_f j]) (by linarith [tI2_f j])
  · -- outer containment
    intro r hr s t0 hs1 hs2 ht1 ht2 hall
    have key : ∀ j, φ j - h ≤ s ∧ s ≤ 16 * (φ j + h) ∧ φ j - h - Cc ≤ t0 ∧
        t0 ≤ 2 * φ j + 2 * h + Cc := fun j =>
      outer_pt hA hB (hpos j r hr) (hyτ j r hr) (one_div_pos.mpr (hpos j r hr))
        (hvar j r hr).1 (hvar j r hr).2 (hwb j r hr s hs1) (hall j)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show sO1 ≤ s
      rw [hsO1]; exact fmax_le _ _ _ hs1 (fun j => (key j).1)
    · show s ≤ sO2
      rw [hsO2]; exact le_fmin _ _ _ hs2 (fun j => (key j).2.1)
    · show tO1 ≤ t0
      rw [htO1]; exact fmax_le _ _ _ ht1 (fun j => (key j).2.2.1)
    · show t0 ≤ tO2
      rw [htO2]; exact le_fmin _ _ _ ht2 (fun j => (key j).2.2.2)
  · -- area gap
    show max 0 (sO2 - sO1) * max 0 (tO2 - tO1) - max 0 (sI2 - sI1) * max 0 (tI2 - tI1) ≤ _
    have X15 : max 0 (sO2 - sO1) ≤ 15 := max_le (by norm_num) (by linarith)
    have Y1 : max 0 (tO2 - tO1) ≤ 1 := max_le (by norm_num) (by linarith)
    have X'0 : 0 ≤ max 0 (sI2 - sI1) := le_max_left _ _
    have Y'0 : 0 ≤ max 0 (tI2 - tI1) := le_max_left _ _
    have XX' : max 0 (sI2 - sI1) ≤ max 0 (sO2 - sO1) := max_le_max le_rfl (by linarith)
    have YY' : max 0 (tI2 - tI1) ≤ max 0 (tO2 - tO1) := max_le_max le_rfl (by linarith)
    have Xd : max 0 (sO2 - sO1) - max 0 (sI2 - sI1) ≤ 34 * h := by
      have : max 0 (sO2 - sO1) ≤ max 0 (sI2 - sI1) + 34 * h :=
        max_le (by linarith) (by linarith [le_max_right 0 (sI2 - sI1)])
      linarith
    have Yd : max 0 (tO2 - tO1) - max 0 (tI2 - tI1) ≤ 6 * h + 4 * Cc := by
      have : max 0 (tO2 - tO1) ≤ max 0 (tI2 - tI1) + (6 * h + 4 * Cc) :=
        max_le (by linarith) (by linarith [le_max_right 0 (tI2 - tI1)])
      linarith
    have p1 : max 0 (sO2 - sO1) * (max 0 (tO2 - tO1) - max 0 (tI2 - tI1)) ≤ 15 * (6 * h + 4 * Cc) :=
      mul_le_mul X15 Yd (by linarith) (by norm_num)
    have p2 : max 0 (tI2 - tI1) * (max 0 (sO2 - sO1) - max 0 (sI2 - sI1)) ≤ 1 * (34 * h) :=
      mul_le_mul (le_trans YY' Y1) Xd (by linarith) (by norm_num)
    have split : max 0 (sO2 - sO1) * max 0 (tO2 - tO1) - max 0 (sI2 - sI1) * max 0 (tI2 - tI1) =
        max 0 (sO2 - sO1) * (max 0 (tO2 - tO1) - max 0 (tI2 - tI1)) +
          max 0 (tI2 - tI1) * (max 0 (sO2 - sO1) - max 0 (sI2 - sI1)) := by ring
    have e1 : 4096 * |(ν : ℝ)| * Z2 * δ = 4096 * u := by rw [hu]; ring
    have e2 : 512 * |(ν : ℝ)| * Z2 * δ = 512 * u := by rw [hu]; ring
    have e3 : 16 * |(ν : ℝ)| * Z2 / (A * B) = Cc := hCc.symm
    rw [e1, e2, e3]
    have q : 0 ≤ 16 * (4096 * u) * (512 * u + Cc) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hu0)) (by linarith)
    rw [hh] at p1 p2
    linarith

end SandwichProof505

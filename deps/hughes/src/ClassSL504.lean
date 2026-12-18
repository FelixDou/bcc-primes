import RootClassAlgebra479

open Matrix

namespace ClassSL504

/-- SL(2,-) transported along a ring isomorphism. -/
def slCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    SpecialLinearGroup (Fin 2) R ≃ SpecialLinearGroup (Fin 2) S where
  toFun A := SpecialLinearGroup.map e.toRingHom A
  invFun B := SpecialLinearGroup.map e.symm.toRingHom B
  left_inv A := by
    ext i j
    simp
  right_inv B := by
    ext i j
    simp

/-- The entrywise pairing of two determinant-one matrices has determinant one. -/
theorem det_pair {R S : Type*} [CommRing R] [CommRing S]
    (B : SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S) :
    (Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j)).det = 1 := by
  have h1 := B.1.2
  have h2 := B.2.2
  rw [Matrix.det_fin_two] at h1 h2 ⊢
  ext
  · simpa using h1
  · simpa using h2

/-- SL(2, R × S) is SL(2,R) × SL(2,S) as a set. -/
def slProd (R S : Type*) [CommRing R] [CommRing S] :
    SpecialLinearGroup (Fin 2) (R × S) ≃
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S where
  toFun A := (SpecialLinearGroup.map (RingHom.fst R S) A,
    SpecialLinearGroup.map (RingHom.snd R S) A)
  invFun B := ⟨Matrix.of fun i j => ((B.1 : Matrix (Fin 2) (Fin 2) R) i j,
      (B.2 : Matrix (Fin 2) (Fin 2) S) i j), det_pair B⟩
  left_inv A := by
    ext i j <;> simp
  right_inv B := by
    rcases B with ⟨B1, B2⟩
    ext i j <;> rfl

/-- Multiplicativity of #SL(2, ZMod -) on coprime moduli (Chinese remainder theorem). -/
theorem card_sl_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (m * n))) =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod m)) *
        Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)) := by
  rw [Nat.card_congr (slCongr (ZMod.chineseRemainder h)), Nat.card_congr (slProd _ _),
    Nat.card_prod]

/-- #SL(2, F_p) = p (p^2 - 1). -/
theorem card_sl_prime {p : ℕ} (hp : p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1) := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hp2 := hp.two_le
  have hp1 : 0 < p - 1 := by omega
  apply Nat.div_eq_of_eq_mul_left hp1
  have hsub : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub, mul_one, sq]
  rw [hsub]
  ring

theorem card_sl_prime_real {p : ℕ} (hp : p.Prime) :
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) =
      (p : ℝ) ^ 3 * (1 - ((p : ℝ) ^ 2)⁻¹) := by
  rw [card_sl_prime hp]
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast [Nat.cast_sub h1]
  field_simp

theorem card_sl_one : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 1)) = 1 := by
  let _ : Unique (SpecialLinearGroup (Fin 2) (ZMod 1)) :=
    { default := 1, uniq := fun a => Subtype.ext (Subsingleton.elim _ _) }
  simp


end ClassSL504

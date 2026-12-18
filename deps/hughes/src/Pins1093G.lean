import Pins1093E

/-! Character sums for MT128, MT130, MT134 of `Cof2PlanPins2.PlanDefsPins` (n99). -/

namespace Pins1093

open Cof2Plan Finset

theorem prim_iff_prime {p : ℕ} [NeZero p] (hp : p.Prime) (ψ : DirichletCharacter ℂ p) :
    ψ.IsPrimitive ↔ ψ ≠ 1 := by
  rw [DirichletCharacter.isPrimitive_def]
  constructor
  · intro h h1
    rw [h1, DirichletCharacter.conductor_one] at h
    exact hp.one_lt.ne h
  · intro h
    rcases (Nat.dvd_prime hp).1 (DirichletCharacter.conductor_dvd_level ψ) with h1 | h1
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h1) h
    · exact h1

theorem prim_iff_4 (ψ : DirichletCharacter ℂ (3 + 1)) : ψ.IsPrimitive ↔ ψ ≠ 1 := by
  rw [DirichletCharacter.isPrimitive_def]
  constructor
  · intro h h1
    rw [h1, DirichletCharacter.conductor_one] at h
    norm_num at h
  · intro h
    have hd := DirichletCharacter.conductor_dvd_level ψ
    have hmem : ψ.conductor ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    rw [show Nat.divisors 4 = {1, 2, 4} by decide] at hmem
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2 | h4
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h1) h
    · exfalso
      have hf := DirichletCharacter.factorsThrough_conductor ψ
      rw [h2] at hf
      have he := hf.eq_changeLevel
      rw [chi2_eq_one hf.χ₀, DirichletCharacter.changeLevel_one] at he
      exact h he
    · exact h4

theorem sum_prim (r : ℕ) [NeZero r] (hprim : ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive ↔ ψ ≠ 1)
    {_i : DecidablePred (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive)} (a : ZMod r) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive), ψ a =
      (if a = 1 then (r.totient : ℂ) else 0) - (1 : DirichletCharacter ℂ r) a := by
  have h : (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive) = univ.erase 1 := by
    ext ψ; simp [hprim ψ]
  rw [h, Finset.sum_erase_eq_sub (Finset.mem_univ _), DirichletCharacter.sum_characters_eq]

theorem charsum_swap (r : ℕ) {_i : DecidablePred (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive)}
    (S : Finset ℕ) (ν : ZMod r) (A B : ℕ → ℂ) (N : ℕ → ℕ) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ ν) * ∑ n ∈ S, A n * ψ (N n : ZMod r) * B n =
    ∑ n ∈ S, A n * B n * ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ ν) * ψ (N n : ZMod r) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun ψ _ => by ring))

theorem one_apply_unit {r : ℕ} (a : ZMod r) (b : ZMod r) (h : a * b = 1) :
    (1 : DirichletCharacter ℂ r) a = 1 := MulChar.one_apply (isUnit_iff_exists_inv.2 ⟨b, h⟩)

theorem prim3_val {_i : DecidablePred (fun ψ : DirichletCharacter ℂ (2 + 1) => ψ.IsPrimitive)} (m : ℕ) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (2 + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ ((1 : ℤ) : ZMod (2 + 1))) * ψ (m : ZMod (2 + 1)) =
    if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1 := by
  simp only [Int.cast_one, map_one, one_mul]
  rw [sum_prim (2 + 1) (prim_iff_prime (by norm_num)), ← ZMod.natCast_mod m (2 + 1)]
  have ht : Nat.totient (2 + 1) = 2 := by decide
  have hlt : m % (2 + 1) < 3 := Nat.mod_lt _ (by norm_num)
  have hm3 : m % 3 = m % (2 + 1) := rfl
  rw [hm3, ht]
  generalize m % (2 + 1) = k at hlt ⊢
  interval_cases k
  · rw [if_neg (by decide), MulChar.map_nonunit _ (by decide)]; norm_num
  · rw [if_pos (by decide), one_apply_unit _ 1 (by decide)]; norm_num
  · rw [if_neg (by decide), one_apply_unit _ 2 (by decide)]; norm_num

theorem prim4_val {_i : DecidablePred (fun ψ : DirichletCharacter ℂ (3 + 1) => ψ.IsPrimitive)} (m : ℕ) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (3 + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ ((1 : ℤ) : ZMod (3 + 1))) * ψ (m : ZMod (3 + 1)) =
    if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by
  simp only [Int.cast_one, map_one, one_mul]
  rw [sum_prim (3 + 1) prim_iff_4, ← ZMod.natCast_mod m (3 + 1)]
  have ht : Nat.totient (3 + 1) = 2 := by decide
  have hlt : m % (3 + 1) < 4 := Nat.mod_lt _ (by norm_num)
  have hm4 : m % 4 = m % (3 + 1) := rfl
  rw [hm4, ht]
  generalize m % (3 + 1) = k at hlt ⊢
  interval_cases k
  · rw [if_neg (by decide), MulChar.map_nonunit _ (by decide)]; norm_num
  · rw [if_pos (by decide), one_apply_unit _ 1 (by decide)]; norm_num
  · rw [if_neg (by decide), MulChar.map_nonunit _ (by decide)]; norm_num
  · rw [if_neg (by decide), one_apply_unit _ 3 (by decide)]; norm_num

theorem conj2_5 (ψ : DirichletCharacter ℂ (4 + 1)) :
    (starRingEnd ℂ) (ψ ((2 : ℤ) : ZMod (4 + 1))) = ψ 3 := by
  have hu : IsUnit (2 : ZMod (4 + 1)) := isUnit_iff_exists_inv.2 ⟨3, by decide⟩
  have hn : ‖ψ 2‖ = 1 := by
    have := DirichletCharacter.unit_norm_eq_one ψ hu.unit
    rwa [IsUnit.unit_spec] at this
  have h23 : ψ 2 * ψ 3 = 1 := by
    rw [← map_mul, show (2 : ZMod (4 + 1)) * 3 = 1 from by decide, map_one]
  rw [Int.cast_ofNat, ← Complex.inv_eq_conj hn]
  exact inv_eq_of_mul_eq_one_right h23

theorem prim5_val {_i : DecidablePred (fun ψ : DirichletCharacter ℂ (4 + 1) => ψ.IsPrimitive)} (m : ℕ) :
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (4 + 1))).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ ((2 : ℤ) : ZMod (4 + 1))) * ψ (m : ZMod (4 + 1)) =
    if m % 5 = 0 then 0 else if m % 5 = 2 then 3 else -1 := by
  have hc : ∀ ψ : DirichletCharacter ℂ (4 + 1),
      (starRingEnd ℂ) (ψ ((2 : ℤ) : ZMod (4 + 1))) * ψ (m : ZMod (4 + 1)) = ψ (3 * (m : ZMod (4 + 1))) := by
    intro ψ; rw [conj2_5, map_mul]
  simp only [hc]
  rw [sum_prim (4 + 1) (prim_iff_prime (by norm_num)), ← ZMod.natCast_mod m (4 + 1)]
  have ht : Nat.totient (4 + 1) = 4 := by decide
  have hlt : m % (4 + 1) < 5 := Nat.mod_lt _ (by norm_num)
  have hm5 : m % 5 = m % (4 + 1) := rfl
  rw [hm5, ht]
  generalize m % (4 + 1) = k at hlt ⊢
  interval_cases k
  · rw [if_neg (by decide), MulChar.map_nonunit _ (by decide)]; norm_num
  · rw [if_neg (by decide), one_apply_unit _ 2 (by decide)]; norm_num
  · rw [if_pos (by decide), one_apply_unit _ 1 (by decide)]; norm_num
  · rw [if_neg (by decide), one_apply_unit _ 4 (by decide)]; norm_num
  · rw [if_neg (by decide), one_apply_unit _ 3 (by decide)]; norm_num

end Pins1093

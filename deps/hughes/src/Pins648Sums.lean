import Pins648Circle
import Pins648Fixture

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Pins648
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
open EngineHeadPins602

lemma raw_two (b : ℕ) (m k r s : ℤ) :
    rawQ (-1) 2 b m k r s ↔
      0 < (m*k-1)/2 ∧ m*k-1 = 2*((m*k-1)/2) ∧ r*s-1 = b*((m*k-1)/2) := by
  constructor
  · rintro ⟨h, hp, h1, h2⟩
    have hh : (m*k-1)/2 = h := by norm_num at h1; omega
    rw [hh]
    norm_num at h1 h2 ⊢
    exact ⟨hp, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    refine ⟨(m*k-1)/2, hp, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using h1
    · simpa [sub_eq_add_neg] using h2

lemma raw_three (b : ℕ) (m k r s : ℤ) :
    rawQ (-1) 3 b m k r s ↔
      0 < (m*k-1)/3 ∧ m*k-1 = 3*((m*k-1)/3) ∧ r*s-1 = b*((m*k-1)/3) := by
  constructor
  · rintro ⟨h, hp, h1, h2⟩
    have hh : (m*k-1)/3 = h := by norm_num at h1; omega
    rw [hh]
    norm_num at h1 h2 ⊢
    exact ⟨hp, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    refine ⟨(m*k-1)/3, hp, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using h1
    · simpa [sub_eq_add_neg] using h2

lemma qxi : QXi fixture kernel (-1) 1 2 xi alpha beta = 72 / 25 := by
  classical
  unfold QXi
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  norm_num [kernel, sig_two, sig_three, box2, box4, raw_two, raw_three,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]

lemma qmaj : QMaj fixture kernel 1 1 (-1) 1 2 xi alpha beta = 72 / 5 - 36 / 25 * Complex.I := by
  classical
  unfold QMaj
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  simp_rw [hnu_fixture]
  norm_num [kernel, sig_two, sig_three, box2, box4,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]
  all_goals ring

lemma cop : copSum fixture kernel 1 1 (-1) 1 2 xi alpha beta = -72 / 25 + 36 / 25 * Complex.I := by
  classical
  unfold copSum
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  unfold Dfull Dterm
  simp_rw [hnu_fixture]
  norm_num [kernel, sig_two, sig_three, box2, box4,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]
  all_goals ring

lemma gcd : gcdSum fixture kernel 1 1 (-1) 1 2 xi alpha beta = -216 / 25 := by
  classical
  unfold gcdSum
  rw [norm_factor]
  simp_rw [sum_tuples]
  simp only [aval_a2, aval_a3]
  simp_rw [hnu_fixture]
  norm_num [kernel, sig_two, sig_three, box2, box4, raw_two, raw_three,
    alpha, beta, map_add, map_mul, map_div, map_ofNat, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]

end Pins648

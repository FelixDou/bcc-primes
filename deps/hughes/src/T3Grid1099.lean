import Cof2T3
noncomputable section
open Finset Real Cof2T3
namespace CofT3Grid1099

lemma cell_bounds (J d : ℕ) (hJ : 1 ≤ J) (hd : 1 ≤ d) :
    0 < cLo J d ∧ cLo J d < d ∧ (d:ℝ) ≤ cHi J d ∧ cHi J d = rho J * cLo J d := by
  have hJr : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hr : 1 < rho J := by dsimp [rho]; have h := one_div_pos.mpr hJr; linarith
  have hr0 : 0 < rho J := by linarith
  have hlog : 0 < log (rho J) := log_pos hr
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz : 0 ≤ log (d:ℝ) / log (rho J) := div_nonneg (log_nonneg hd1) hlog.le
  have hid : rho J ^ (log (d:ℝ) / log (rho J)) = d := by
    rw [rpow_def_of_pos hr0, mul_div_cancel₀ _ hlog.ne', exp_log hd0]
  have hceil := Nat.ceil_lt_add_one hz
  have hceil' := Nat.le_ceil (log (d:ℝ) / log (rho J))
  refine ⟨rpow_pos_of_pos hr0 _, ?_, ?_, ?_⟩
  · rw [← hid]
    apply rpow_lt_rpow_of_exponent_lt hr
    dsimp [cellIdx]
    linarith
  · rw [← hid]
    exact rpow_le_rpow_of_exponent_le hr.le hceil'
  · unfold cHi cLo
    calc
      _ = rho J ^ (1 + ((cellIdx J d : ℝ) - 1)) := by congr 1; ring
      _ = rho J ^ (1:ℝ) * rho J ^ ((cellIdx J d : ℝ) - 1) := rpow_add hr0 _ _
      _ = _ := by rw [rpow_one]

lemma pair_facts (x : ℝ) (p : ℕ × ℕ) (hx : 0 ≤ x) (hp : p ∈ Pairs x) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ x < (p.1*p.2:ℕ) ∧ ((p.1*p.2:ℕ):ℝ) ≤ 2*x := by
  obtain ⟨n, hn, hpn⟩ := mem_biUnion.mp hp
  have he := Nat.mem_divisorsAntidiagonal.mp hpn
  have hN := mem_Ioc.mp hn
  have hn0 : n ≠ 0 := by omega
  have heq : p.1*p.2 = n := he.1
  have hd : 0 < p.1 := by nlinarith [Nat.zero_le p.2]
  have hk : 0 < p.2 := by nlinarith [Nat.zero_le p.1]
  refine ⟨hd,hk,?_,?_⟩
  · rw [heq]
    exact (Nat.floor_lt hx).mp hN.1
  · rw [heq]
    exact (Nat.cast_le.mpr hN.2).trans (Nat.floor_le (by positivity))

lemma outside_windows (x : ℝ) (J d k : ℕ) (hx : 0 < x) (hJ : 1 ≤ J)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hout : ¬ Cof2T3.Inner x J d k) :
    ((d*k:ℕ):ℝ) ≤ rho J*x ∨ 2*x / rho J < ((d*k:ℕ):ℝ) := by
  obtain ⟨hlo, hld, hdu, hrel⟩ := cell_bounds J d hJ hd
  have hr : 0 < rho J := by dsimp [rho]; positivity
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hhi : 0 < cHi J d := (lt_of_lt_of_le hd0 hdu)
  unfold Cof2T3.Inner at hout
  by_cases hlow : x / cLo J d < (k:ℝ)
  · right
    have hh : 2*x / cHi J d < (k:ℝ) := lt_of_not_ge (fun h => hout ⟨hlow,h⟩)
    have hh' := (div_lt_iff₀ hhi).mp hh
    have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hmult := mul_lt_mul_of_pos_right hld hkpos
    rw [hrel] at hh'
    rw [div_lt_iff₀ hr]
    push_cast
    nlinarith
  · left
    have hl : (k:ℝ) * cLo J d ≤ x := (le_div_iff₀ hlo).mp (le_of_not_gt hlow)
    have hb := mul_le_mul_of_nonneg_right hdu hk0
    rw [hrel] at hb
    push_cast
    nlinarith

end CofT3Grid1099

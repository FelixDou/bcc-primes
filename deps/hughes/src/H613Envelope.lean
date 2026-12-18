import H613Kernel
import H613Chain
namespace HeadV613
open Reg Count Dirty Engine EngineRoot Finset
variable {X : Data}
lemma ListPair.bp_not_two_pow (F : ListPair X) (i : Fin X.K) (hi : 2 < (F.b i).val) (j : ℕ) :
    F.bp ≠ 2^j := by
  intro he
  have hp := (Finset.mem_filter.mp (F.b i).property).2
  have hd : (F.b i).val ∣ F.bp := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [he] at hd
  have h2 := hp.dvd_of_dvd_pow hd
  exact (not_le_of_gt hi) (Nat.le_of_dvd (by decide) h2)
lemma ListPair.bp_ge_twice (F : ListPair X) (i j : Fin X.K) (hij : j ≠ i) :
    2*(F.b i).val ≤ F.bp := by
  classical
  have hj : j ∈ (univ : Finset (Fin X.K)).erase i := by simp [hij]
  have hprod : (F.b j).val ≤ ∏ k ∈ univ.erase i, (F.b k).val :=
    Finset.single_le_prod (fun k _ => (Finset.mem_filter.mp (F.b k).property).2.one_lt.le) hj
  have htwo := (Finset.mem_filter.mp (F.b j).property).2.two_le
  change 2*(F.b i).val ≤ ∏ k, (F.b k).val
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  nlinarith
lemma ListPair.ap_upper (F : ListPair X)
    (hb : ∀ i p, p ∈ P X i → (p : ℝ) ≤ Real.exp (2*X.w i)) :
    (F.ap : ℝ) ≤ Real.exp (2*∑ i, X.w i) := by
  have hi : (F.ap : ℝ) ≤ ∏ i, Real.exp (2*X.w i) := by
    simp only [ListPair.ap, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hb i _ (F.a i).property)
  rw [← Real.exp_sum] at hi
  simpa only [Finset.mul_sum] using hi
lemma ListPair.bp_upper (F : ListPair X)
    (hb : ∀ i p, p ∈ P X i → (p : ℝ) ≤ Real.exp (2*X.w i)) :
    (F.bp : ℝ) ≤ Real.exp (2*∑ i, X.w i) := by
  have hi : (F.bp : ℝ) ≤ ∏ i, Real.exp (2*X.w i) := by
    simp only [ListPair.bp, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hb i _ (F.b i).property)
  rw [← Real.exp_sum] at hi
  simpa only [Finset.mul_sum] using hi
lemma ListPair.d_upper (F : ListPair X)
    (hb : ∀ i p, p ∈ P X i → (p : ℝ) ≤ Real.exp (2*X.w i)) :
    (F.d : ℝ) ≤ Real.exp (2*(X.J : ℝ)*(∑ i, X.w i)) := by
  have hi (i : Fin X.K) : (∏ p ∈ F.common i, (p.val : ℝ)) ≤ Real.exp (2*X.w i)^X.J := by
    calc
      _ ≤ ∏ _p ∈ F.common i, Real.exp (2*X.w i) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => hb i _ p.property)
      _ = _ := by simp [F.card]
  have h : (F.d : ℝ) ≤ ∏ i, Real.exp (2*X.w i)^X.J := by
    rw [ListPair.d,ListPair.core,lists_prod]
    push_cast
    exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (fun i _ => hi i)
  simp_rw [← Real.exp_nat_mul] at h
  rw [← Real.exp_sum] at h
  convert h using 1
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma ListPair.total_upper (F : ListPair X)
    (hb : ∀ i p, p ∈ P X i → (p : ℝ) ≤ Real.exp (2*X.w i)) :
    (F.d*F.ap*F.bp : ℝ) ≤ Real.exp (2*((X.J : ℝ)+2)*(∑ i, X.w i)) := by
  calc
    _ ≤ Real.exp (2*(X.J : ℝ)*(∑ i, X.w i))*Real.exp (2*∑ i, X.w i)*
        Real.exp (2*∑ i, X.w i) :=
      mul_le_mul (mul_le_mul (F.d_upper hb) (F.ap_upper hb) (Nat.cast_nonneg _) (Real.exp_pos _).le)
        (F.bp_upper hb) (Nat.cast_nonneg _) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
lemma dyadic_args (a b : ℕ) (hba : b < a) (hab : a ≤ 2*b)
    (hb : 0 < b) (hn : b ≠ 2^(Nat.log 2 b)) :
    let Y : ℝ := 2^(Nat.log 2 b)
    1 ≤ Y ∧ 1 < (b : ℝ)/Y ∧ (b : ℝ)/Y < 2 ∧
    1 < (a : ℝ)/Y ∧ (a : ℝ)/Y < 4 ∧ |((b : ℝ)-a)/Y| ≤ 4 := by
  dsimp
  let Y : ℝ := 2^(Nat.log 2 b)
  have hY1 : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hY : 0 < Y := by linarith
  obtain ⟨hlo,hup⟩ := dyadic_window b hb
  have hlo' : 2^(Nat.log 2 b) < b := lt_of_le_of_ne hlo hn.symm
  have hbr : Y < (b : ℝ) := by dsimp [Y]; exact_mod_cast hlo'
  have hbr' : (b : ℝ) < 2*Y := by dsimp [Y]; exact_mod_cast hup
  have hbar : (b : ℝ) < a := by exact_mod_cast hba
  have habr : (a : ℝ) ≤ 2*b := by exact_mod_cast hab
  have hb1 : 1 < (b : ℝ)/Y := (lt_div_iff₀ hY).mpr (by linarith)
  have hb2 : (b : ℝ)/Y < 2 := (div_lt_iff₀ hY).mpr (by linarith)
  have ha1 : 1 < (a : ℝ)/Y := (lt_div_iff₀ hY).mpr (by linarith)
  have ha4 : (a : ℝ)/Y < 4 := (div_lt_iff₀ hY).mpr (by linarith)
  refine ⟨hY1,hb1,hb2,ha1,ha4,?_⟩
  rw [abs_le,sub_div]
  constructor <;> linarith
lemma coordinate_real_bounds (d a b : ℕ) (h : ℤ) (x : ℝ)
    (hd : 0 < d) (hb : 0 < b) (hba : b < a)
    (hx : 2 ≤ x) (hxlo : x ≤ (h : ℝ)) (hxhi : (h : ℝ) ≤ x+1)
    (hprod : (d*a*b : ℝ) ≤ x/2) :
    x^(1/6 : ℝ) ≤ ((d : ℤ)*a*(b*h-1) : ℤ) ∧
    (((d : ℤ)*a*(b*h-1) : ℤ) : ℝ) ≤ x^(2 : ℝ) := by
  have hh : (2 : ℤ) ≤ h := by exact_mod_cast (hx.trans hxlo)
  have hq := (coordinate_bounds d a b h (by exact_mod_cast hd)
    (by exact_mod_cast hb) (by exact_mod_cast hba) hh).1
  have hqr : (h : ℝ) ≤ (((d : ℤ)*a*(b*h-1) : ℤ) : ℝ) := by exact_mod_cast hq
  constructor
  · have hp : x^(1/6 : ℝ) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) (show (1/6 : ℝ) ≤ 1 by norm_num)
    exact hp.trans (hxlo.trans hqr)
  · rw [Real.rpow_two]
    push_cast
    have h0 : (0 : ℝ) ≤ d*a*b := by positivity
    have h1 := mul_le_mul_of_nonneg_left hxhi h0
    have h2 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ x+1 by linarith)
    have ha0 : (0 : ℝ) ≤ d*a := by positivity
    nlinarith
end HeadV613

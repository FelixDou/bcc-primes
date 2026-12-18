import TypeIPieces972
import F993ProductTools
noncomputable section
namespace F993MeanCert
theorem prime_factor (p : Real) (hp : 1 < p) :
  (1/(1-1/p))*(1/(p-1))+1 = (1+1/(p*(p-1)))*(1/(1-1/p)) := by
  have hp0 : Not (p = 0) := by linarith
  have hpm : Not (p-1 = 0) := by linarith
  have he : 1-1/p = (p-1)/p := by field_simp <;> ring
  rw [he]
  field_simp
  <;> ring
end F993MeanCert

noncomputable section
open Classical Finset Real
namespace F993Mean

def rho (n : ℕ) : ℝ := 1/(n.totient : ℝ)
def primeFactor (p : ℕ) : ℝ :=
  (1+1/((p : ℝ)*((p : ℝ)-1)))*(1-(p : ℝ)⁻¹)⁻¹

theorem prime_series (p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => rho (p^e)) (primeFactor p) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ hp0).mpr hp1
  have hg := hasSum_geometric_of_lt_one (inv_nonneg.mpr hp0.le) hq
  have ht : HasSum (fun e : ℕ => rho (p^(e+1)))
      ((1-(p : ℝ)⁻¹)⁻¹*((p : ℝ)-1)⁻¹) := by
    convert hg.mul_right ((p : ℝ)-1)⁻¹ using 1
    funext e
    simp only [rho, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one, one_div, mul_inv_rev, inv_pow]
    ring
  have hs := (hasSum_nat_add_iff (f := fun e : ℕ => rho (p^e)) 1).mp ht
  convert hs using 1
  simp only [sum_range_one, pow_zero, rho, Nat.totient_one, Nat.cast_one, div_one]
  symm
  simpa only [primeFactor, one_div] using F993MeanCert.prime_factor p hp1

theorem euler_hasSum (M : ℕ) :
    HasSum (fun n : Nat.factoredNumbers (Nat.primesLE M) => rho (n : ℕ))
      (∏ p ∈ Nat.primesLE M, primeFactor p) := by
  have hf1 : rho 1 = 1 := by simp [rho]
  have hmul {m n : ℕ} (h : m.Coprime n) : rho (m*n) = rho m*rho n := by
    simp only [rho, Nat.totient_mul h, Nat.cast_mul, one_div, mul_inv_rev]
    ring
  have hnorm {p : ℕ} (hp : p.Prime) : Summable (fun e : ℕ => ‖rho (p^e)‖) := by
    convert (prime_series p hp).summable using 1
    funext e
    exact Real.norm_of_nonneg (by unfold rho; positivity)
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => hnorm hp) (Nat.primesLE M)).2
  have hfilter : (Nat.primesLE M).filter Nat.Prime = Nat.primesLE M := by
    apply filter_true_of_mem
    intro p hp
    exact (Nat.mem_primesLE.mp hp).2
  rw [hfilter] at h
  convert h using 1
  apply prod_congr rfl
  intro p hp
  exact (prime_series p (Nat.mem_primesLE.mp hp).2).tsum_eq.symm

theorem finite_sum_le_euler (M : ℕ) :
    (∑ n ∈ Icc 1 M, rho n) ≤ ∏ p ∈ Nat.primesLE M, primeFactor p := by
  let D := Icc 1 M
  have hD (n : ℕ) (hn : n ∈ D) : n ∈ Nat.factoredNumbers (Nat.primesLE M) := by
    rw [Nat.mem_factoredNumbers']
    intro p hp hpd
    have hpos : 0 < n := by have := (mem_Icc.mp hn).1; omega
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hpos hpd).trans (mem_Icc.mp hn).2,hp⟩
  let lift : {n // n ∈ D} → Nat.factoredNumbers (Nat.primesLE M) :=
    fun n => ⟨n.val,hD n.val n.property⟩
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun t : Nat.factoredNumbers (Nat.primesLE M) => t.val) hab
  have h := sum_le_hasSum (D.attach.image lift)
    (fun d _ => by unfold rho; positivity) (euler_hasSum M)
  rw [sum_image hinj.injOn] at h
  change (∑ n ∈ D.attach, rho (n : ℕ)) ≤ _ at h
  rw [sum_attach (f := rho)] at h
  exact h

end F993Mean

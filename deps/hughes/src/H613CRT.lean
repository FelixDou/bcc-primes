import HeadNonvac605
namespace HeadV613
set_option maxHeartbeats 800000

lemma crt_raw (a b q1 q2 : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (haq : a < q1) (hbq : b < q2) (hq : q2 < q1) :
    ∃ h m r : ℤ,
      (q1 : ℤ)*q2 ≤ h ∧ h < 2*q1*q2 ∧
      m*q1+1 = a*h ∧ r*q2+1 = b*h := by
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.coprime_of_lt_prime ha.ne' haq hq1).symm hq1.one_lt
  obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (Nat.coprime_of_lt_prime hb.ne' hbq hq2).symm hq2.one_lt
  have hcop : q1.Coprime q2 := (Nat.coprime_primes hq1 hq2).mpr hq.ne'
  let h0 := Nat.chineseRemainder hcop u v
  have hh0 : (h0 : ℕ) < q1*q2 := Nat.chineseRemainder_lt_mul hcop u v hq1.ne_zero hq2.ne_zero
  have hu' : Nat.ModEq q1 (a*u) 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq1.one_lt] using hu
  have hv' : Nat.ModEq q2 (b*v) 1 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq2.one_lt] using hv
  have h1 : Nat.ModEq q1 (a*(h0 : ℕ)) 1 := (h0.property.1.mul_left a).trans hu'
  have h2 : Nat.ModEq q2 (b*(h0 : ℕ)) 1 := (h0.property.2.mul_left b).trans hv'
  let h : ℤ := (h0 : ℕ)+(q1 : ℤ)*q2
  have hd1 : (q1 : ℤ) ∣ (a : ℤ)*h-1 := by
    have hd := h1.symm.dvd
    push_cast at hd
    convert dvd_add hd (dvd_mul_right (q1 : ℤ) ((a : ℤ)*q2)) using 1 <;> dsimp [h] <;> ring
  have hd2 : (q2 : ℤ) ∣ (b : ℤ)*h-1 := by
    have hd := h2.symm.dvd
    push_cast at hd
    convert dvd_add hd (dvd_mul_right (q2 : ℤ) ((b : ℤ)*q1)) using 1 <;> dsimp [h] <;> ring
  obtain ⟨m,hm⟩ := hd1
  obtain ⟨r,hr⟩ := hd2
  refine ⟨h,m,r,?_,?_,?_,?_⟩
  · dsimp [h]; omega
  · have hh : ((h0 : ℕ) : ℤ) < (q1 : ℤ)*q2 := by exact_mod_cast hh0
    dsimp [h]; linarith
  · linarith only [hm]
  · linarith only [hr]

lemma raw_sizes (a b q1 q2 h m r : ℤ)
    (hb : 2 ≤ b) (hba : b < a) (hab : a < 2*b)
    (hq2 : 2 ≤ q2) (hq : q2 < q1) (hqq : q1 ≤ 2*q2)
    (hlo : q1*q2 ≤ h) (hhi : h < 2*q1*q2)
    (hm : m*q1+1=a*h) (hr : r*q2+1=b*h) :
    q2 ≤ m ∧ q2 ≤ r ∧ m ≤ 2*r ∧ r ≤ 2*m ∧ m < 2*a*q2 := by
  have hp : 0 < q1 := by omega
  have hp2 : 0 < q2 := by omega
  have hprod : 1 ≤ q1*q2 := by nlinarith
  have hh : 1 ≤ h := by omega
  have hmlo : q2 ≤ m := by
    have hai : 2 ≤ a := by omega
    have haH := mul_le_mul_of_nonneg_right hai (by omega : 0 ≤ h)
    nlinarith only [hm,haH,hlo,hprod,hp]
  have hrlo : q2 ≤ r := by
    have hbH := mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ h)
    have hqp := mul_le_mul_of_nonneg_right hq.le (by omega : 0 ≤ q2)
    nlinarith only [hr,hbH,hlo,hqp,hprod,hp2]
  have hmr : m ≤ 2*r := by
    have hai : a ≤ 2*b-1 := by omega
    have haH := mul_le_mul_of_nonneg_right hai (by omega : 0 ≤ h)
    have hqmul := mul_le_mul_of_nonneg_left hq.le (by omega : 0 ≤ 2*r)
    nlinarith only [hm,hr,haH,hqmul,hh,hp]
  have hrm : r ≤ 2*m := by
    have hbH := mul_le_mul_of_nonneg_right hba.le (by omega : 0 ≤ h)
    have hqmul := mul_le_mul_of_nonneg_left hqq (by omega : 0 ≤ m)
    nlinarith only [hm,hr,hbH,hqmul,hp2]
  have hupper : m < 2*a*q2 := by
    have ha0 : 0 < a := by omega
    have hmul := mul_lt_mul_of_pos_left hhi ha0
    nlinarith only [hm,hmul,hp]
  exact ⟨hmlo,hrlo,hmr,hrm,hupper⟩

end HeadV613

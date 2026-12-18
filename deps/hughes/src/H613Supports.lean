import H613CRT
namespace HeadV613
set_option maxHeartbeats 800000
open EngineHead

noncomputable def twoInd (a b : ℤ) (z : ℤ) : ℂ := if z = a ∨ z = b then 1 else 0
lemma twoInd_norm (a b z : ℤ) : ‖twoInd a b z‖ ≤ 1 := by
  unfold twoInd
  split_ifs <;> norm_num
lemma twoInd_support (a b z : ℤ) (hz : twoInd a b z ≠ 0) : z = a ∨ z = b := by
  by_contra hn
  simp [twoInd,hn] at hz
lemma twoInd_one_left (a b : ℤ) : twoInd a b a = 1 := if_pos (Or.inl rfl)
lemma twoInd_one_right (a b : ℤ) : twoInd a b b = 1 := if_pos (Or.inr rfl)

lemma prime_sift (q : ℕ) (Z : ℝ) (hq : q.Prime) (hZ : Z < q) :
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ (q : ℤ) := by
  intro p hp hpZ hd
  have hd' : p ∣ q := by exact_mod_cast hd
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd'
  subst p
  linarith

lemma support_instance (a b : ℕ) (u Z : ℝ)
    (hb : 2 ≤ b) (hba : b < a) (hab : a < 2*b)
    (hu : 1 ≤ u) (hau : (a : ℝ) ≤ u) (hZu : Z ≤ u) :
    ∃ (M N : ℝ) (α β : ℤ → ℂ),
      u ≤ M ∧ u ≤ N ∧ M*N ≤ 32*(a : ℝ)*u^2 ∧
      (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M) ∧
      (∀ m : ℤ, ‖α m‖ ≤ 1) ∧
      (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2*N ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ s) ∧
      (∀ s : ℤ, ‖β s‖ ≤ 1) ∧
      ∃ m kk r s : ℤ,
        m ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ kk ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ ∧
        r ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ s ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ ∧
        α m = 1 ∧ α r = 1 ∧ β kk = 1 ∧ β s = 1 ∧ rawQ 1 a b m kk r s := by
  classical
  let n : ℕ := ⌈u⌉₊
  have hun : u ≤ (n : ℝ) := Nat.le_ceil u
  have hn : n ≠ 0 := by intro h; simp [h] at hun; linarith
  have hnu : (n : ℝ) ≤ 2*u := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ u by linarith)
    change (n : ℝ) < u+1 at h
    linarith
  obtain ⟨q2,hq2,hnq,hq2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  obtain ⟨q1,hq1,hq,hqq⟩ := Nat.exists_prime_lt_and_le_two_mul q2 hq2.ne_zero
  have huq : u < (q2 : ℝ) := hun.trans_lt (by exact_mod_cast hnq)
  have haq2 : a < q2 := by exact_mod_cast (hau.trans_lt huq)
  have ha : 0 < a := by omega
  have hb0 : 0 < b := by omega
  obtain ⟨h,m,r,hlo,hhi,hm,hr⟩ := crt_raw a b q1 q2 ha hb0 hq1 hq2
    (haq2.trans hq) (hba.trans haq2) hq
  obtain ⟨hmlo,hrlo,hmr,hrm,hmup⟩ := raw_sizes a b q1 q2 h m r
    (by exact_mod_cast hb) (by exact_mod_cast hba) (by exact_mod_cast hab)
    (by exact_mod_cast hq2.two_le) (by exact_mod_cast hq) (by exact_mod_cast hqq) hlo hhi hm hr
  let M : ℝ := min (m : ℝ) (r : ℝ)
  let N : ℝ := q2
  let α := twoInd m r
  let β := twoInd (q1 : ℤ) (q2 : ℤ)
  have hM : u ≤ M := le_min (huq.le.trans (by exact_mod_cast hmlo))
    (huq.le.trans (by exact_mod_cast hrlo))
  have hN : u ≤ N := huq.le
  have hm0 : (0 : ℝ) ≤ m := (Nat.cast_nonneg q2).trans (by exact_mod_cast hmlo)
  have hr0 : (0 : ℝ) ≤ r := (Nat.cast_nonneg q2).trans (by exact_mod_cast hrlo)
  have hms : M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M := by
    refine ⟨min_le_left _ _,?_⟩
    dsimp [M]
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_min (by linarith only [hm0])
      (by exact_mod_cast hmr)
  have hrs : M ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2*M := by
    refine ⟨min_le_right _ _,?_⟩
    dsimp [M]
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_min (by exact_mod_cast hrm)
      (by linarith only [hr0])
  have hq1s : N ≤ ((q1 : ℤ) : ℝ) ∧ ((q1 : ℤ) : ℝ) ≤ 2*N := by
    change (q2 : ℝ) ≤ q1 ∧ (q1 : ℝ) ≤ 2*(q2 : ℝ)
    exact ⟨by exact_mod_cast hq.le,by exact_mod_cast hqq⟩
  have hq2s : N ≤ ((q2 : ℤ) : ℝ) ∧ ((q2 : ℤ) : ℝ) ≤ 2*N := by
    exact ⟨le_rfl,by dsimp [N]; norm_cast; omega⟩
  have hαs (z : ℤ) (hz : α z ≠ 0) : M ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*M := by
    rcases twoInd_support _ _ _ hz with rfl | rfl
    · exact hms
    · exact hrs
  have hβs (z : ℤ) (hz : β z ≠ 0) : N ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*N ∧
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → ¬ (p : ℤ) ∣ z := by
    rcases twoInd_support _ _ _ hz with rfl | rfl
    · exact ⟨hq1s.1,hq1s.2,prime_sift q1 Z hq1 (hZu.trans_lt (huq.trans (by exact_mod_cast hq)))⟩
    · exact ⟨hq2s.1,hq2s.2,prime_sift q2 Z hq2 (hZu.trans_lt huq)⟩
  have hbudget : M*N ≤ 32*(a : ℝ)*u^2 := by
    have hqbound : (q2 : ℝ) ≤ 4*u := by
      have hqr : (q2 : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hq2n
      linarith
    have hmu : (m : ℝ) ≤ 2*(a : ℝ)*q2 := by exact_mod_cast hmup.le
    have hMup := hms.1.trans hmu
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ q2 := Nat.cast_nonneg _
    have hsq : (q2 : ℝ)^2 ≤ (4*u)^2 := pow_le_pow_left₀ hq0 hqbound 2
    calc
      M*N ≤ (2*(a : ℝ)*q2)*q2 := mul_le_mul_of_nonneg_right hMup hq0
      _ = 2*(a : ℝ)*(q2 : ℝ)^2 := by ring
      _ ≤ 2*(a : ℝ)*(4*u)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 32*(a : ℝ)*u^2 := by ring
  have range_mem (B : ℝ) (hB : 1 ≤ B) (z : ℤ) (hz : B ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*B) :
      z ∈ Finset.Icc (1 : ℤ) ⌊2*B⌋ := by
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hB.trans hz.1,Int.le_floor.mpr hz.2⟩
  refine ⟨M,N,α,β,hM,hN,hbudget,hαs,twoInd_norm _ _,hβs,twoInd_norm _ _,
    m,q1,r,q2,range_mem M (hu.trans hM) m hms,
    range_mem N (hu.trans hN) q1 hq1s,range_mem M (hu.trans hM) r hrs,
    range_mem N (hu.trans hN) q2 hq2s,twoInd_one_left _ _,twoInd_one_right _ _,
    twoInd_one_left _ _,twoInd_one_right _ _,h,?_,hm,hr⟩
  have hq1z : (2 : ℤ) ≤ q1 := by exact_mod_cast hq1.two_le
  have hq2z : (2 : ℤ) ≤ q2 := by exact_mod_cast hq2.two_le
  nlinarith
end HeadV613

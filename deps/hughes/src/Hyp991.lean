import CofTIISum

namespace Hyp991

open Dirty EngineEnd ArcsAL Finset CofTII

open Classical in
noncomputable def G (X : Data) (ξ γ : ℕ → ℂ) (h : ℤ) : ℂ :=
  ∑ t : Tup X, if ((aval t : ℕ) : ℤ) ∣ h then sig ξ (aval t) * Gam γ (h / ((aval t : ℕ) : ℤ)) else 0

theorem natIntFb : NatIntFb := by
  intro X ξ γ h hh
  unfold TypeI.Fb
  refine Finset.sum_congr rfl (fun a _ => ?_)
  change (if aval a ∣ h.toNat then sig ξ (aval a) * γ (h.toNat / aval a) else 0) = _
  generalize aval a = Q
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, h = (N : ℤ) := ⟨h.toNat, (Int.toNat_of_nonneg hh.le).symm⟩
  have hN : 0 < N := by exact_mod_cast hh
  simp only [Int.toNat_natCast]
  by_cases hd : Q ∣ N
  · have hd' : (Q : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hd
    have hQ : 0 < Q := Nat.pos_of_dvd_of_pos hd hN
    have hq : 0 < N / Q := Nat.div_pos (Nat.le_of_dvd hN hd) hQ
    have hcast : ((N : ℤ) / (Q : ℤ)) = ((N / Q : ℕ) : ℤ) := by push_cast; rfl
    have hG : Gam γ ((N : ℤ) / (Q : ℤ)) = γ (N / Q) := by
      unfold Gam; rw [hcast, if_pos (by exact_mod_cast hq), Int.toNat_natCast]
    simp only [hd, hd', ite_true, hG]
  · have hd' : ¬ (Q : ℤ) ∣ (N : ℤ) := fun h' => hd (Int.natCast_dvd_natCast.mp h')
    simp only [hd, hd', ite_false]

theorem fb_eq_G (X : Data) (ξ γ : ℕ → ℂ) (h : ℤ) (hh : 0 < h) :
    TypeI.Fb X (sig ξ) γ h.toNat = G X ξ γ h := by
  rw [natIntFb X ξ γ h hh]; rfl

open Classical in
theorem hyp_eq (X : Data) (ξ γ : ℕ → ℂ) (ν : ℤ) (M N T : ℝ) (α β : ℤ → ℂ) :
    CofPlan.HypSum X ν M N T (Gam γ) ξ α β =
      ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
        if T < ((m * kk : ℤ) : ℝ) ∧ ((m * kk : ℤ) : ℝ) ≤ 2 * T then
          α m * β kk * G X ξ γ (m * kk + ν) else 0 := by
  unfold CofPlan.HypSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun kk _ => ?_)
  by_cases hC : T < ((m * kk : ℤ) : ℝ) ∧ ((m * kk : ℤ) : ℝ) ≤ 2 * T
  · rw [if_pos hC]
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases hD : ((aval t : ℕ) : ℤ) ∣ m * kk + ν
    · rw [if_pos ⟨hC.1, hC.2, hD⟩, if_pos hD]; ring
    · rw [if_neg (fun h => hD h.2.2), if_neg hD]; ring
  · rw [if_neg hC]
    refine Finset.sum_eq_zero (fun t _ => ?_)
    rw [if_neg (fun h => hC ⟨h.1, h.2.1⟩), mul_zero]

open Classical in
theorem rhs_ne_zero {M N T : ℝ} {a b : ℤ → ℂ} {g : ℂ} {m k : ℤ}
    (h : (if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T then
      dmask M a m * dmask N b k * g else 0) ≠ 0) :
    (T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T) ∧ (M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
      (N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) ∧ a m ≠ 0 ∧ b k ≠ 0 ∧
      (if T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T then
        dmask M a m * dmask N b k * g else 0) = a m * b k * g := by
  by_cases hW : T < ((m * k : ℤ) : ℝ) ∧ ((m * k : ℤ) : ℝ) ≤ 2 * T
  · rw [if_pos hW] at h ⊢
    unfold dmask at h ⊢
    by_cases hm : M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M
    · by_cases hk : N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N
      · rw [if_pos hm, if_pos hk] at h ⊢
        refine ⟨hW, hm, hk, ?_, ?_, rfl⟩
        · intro h0; apply h; rw [h0]; ring
        · intro h0; apply h; rw [h0]; ring
      · rw [if_neg hk] at h; simp at h
    · rw [if_neg hm] at h; simp at h
  · rw [if_neg hW] at h; exact absurd rfl h

open Classical in
theorem dyadicHypSum (hGF : GridFacts) : DyadicHypSum := by
  intro X ξ γ ν fa x a b hxe hfa hTν ha hb
  have he1 : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0); linarith
  have hx1 : 1 < x := lt_of_lt_of_le he1 hxe
  have hxpos : 0 < x := by linarith
  have hfa0 : 0 < fa := hfa
  have hfa' : (1:ℝ) ≤ fa := by exact_mod_cast hfa
  have hfapos : (0:ℝ) < fa := by linarith
  have hU : 0 < x ^ (1/5:ℝ) := Real.rpow_pos_of_pos hxpos _
  obtain ⟨_, _, hGF3⟩ := hGF x fa hxe hfa
  -- the LHS as a sigma sum
  have hL : (∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (∑ m ∈ (fa * n).divisors, a (m : ℤ) * b ((fa * n / m : ℕ) : ℤ)) *
          TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)) =
      ∑ p ∈ (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).sigma (fun n => (fa * n).divisors),
        a (p.2 : ℤ) * b ((fa * p.1 / p.2 : ℕ) : ℤ) * G X ξ γ ((fa : ℤ) * (p.1 : ℤ) + ν) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_Ioc] at hn
    have hn1 : x < (n:ℝ) := (Nat.floor_lt hxpos.le).mp hn.1
    have hposR : (0:ℝ) < (fa:ℝ) * n + ν := by nlinarith
    have hpos : (0:ℤ) < (fa:ℤ) * n + ν := by exact_mod_cast hposR
    rw [fb_eq_G X ξ γ _ hpos, Finset.sum_mul]
  have hR : (∑ ij ∈ gR x fa, CofPlan.HypSum X ν (gM x ij.1) (gM x ij.2) ((fa : ℝ) * x) (Gam γ) ξ
        (dmask (gM x ij.1) a) (dmask (gM x ij.2) b)) =
      ∑ q ∈ (gR x fa).sigma
          (fun ij => Icc (1:ℤ) ⌊2 * gM x ij.1⌋ ×ˢ Icc (1:ℤ) ⌊2 * gM x ij.2⌋),
        (if (fa:ℝ) * x < ((q.2.1 * q.2.2 : ℤ) : ℝ) ∧ ((q.2.1 * q.2.2 : ℤ) : ℝ) ≤ 2 * ((fa:ℝ) * x) then
          dmask (gM x q.1.1) a q.2.1 * dmask (gM x q.1.2) b q.2.2 *
            G X ξ γ (q.2.1 * q.2.2 + ν) else 0) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    rw [hyp_eq, Finset.sum_product]
  rw [hL, hR]
  symm
  -- common arithmetic
  have arith : ∀ m k : ℤ, x ^ (1/5:ℝ) < (m:ℝ) → x ^ (1/5:ℝ) < (k:ℝ) → fa ∣ m.toNat →
      0 < m ∧ 0 < k ∧ fa * ((m.toNat / fa) * k.toNat) = m.toNat * k.toNat ∧
      ((fa:ℤ) * (((m.toNat / fa) * k.toNat : ℕ) : ℤ)) = m * k := by
    intro m k hm hk hd
    have hm0 : (0:ℝ) < m := hU.trans hm
    have hk0 : (0:ℝ) < k := hU.trans hk
    have hm0' : 0 < m := by exact_mod_cast hm0
    have hk0' : 0 < k := by exact_mod_cast hk0
    have e : fa * ((m.toNat / fa) * k.toNat) = m.toNat * k.toNat := by
      rw [← mul_assoc, Nat.mul_div_cancel' hd]
    refine ⟨hm0', hk0', e, ?_⟩
    have := congrArg (fun z : ℕ => (z : ℤ)) e
    simp only [Nat.cast_mul] at this
    rw [Nat.cast_mul (m.toNat / fa) k.toNat, this, Int.toNat_of_nonneg hm0'.le,
      Int.toNat_of_nonneg hk0'.le]
  apply Finset.sum_bij_ne_zero
    (fun q _ _ => (⟨(q.2.1.toNat / fa) * q.2.2.toNat, q.2.1.toNat⟩ : (_ : ℕ) × ℕ))
  · -- membership
    rintro ⟨ij, m, k⟩ h₁ h₂
    obtain ⟨hW, hmM, hkN, ham, hbk, _⟩ := rhs_ne_zero h₂
    obtain ⟨hmU, hd⟩ := ha m ham
    have hkU := hb k hbk
    obtain ⟨hm0, hk0, e, eZ⟩ := arith m k hmU hkU hd
    have eR : (fa:ℝ) * (((m.toNat / fa) * k.toNat : ℕ) : ℝ) = ((m * k : ℤ) : ℝ) := by
      rw [← eZ, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    simp only at hW ⊢
    rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
    refine ⟨⟨(Nat.floor_lt hxpos.le).mpr ?_, Nat.le_floor ?_⟩, ⟨Dvd.intro _ e.symm, ?_⟩⟩
    · rw [← eR] at hW
      by_contra hc; push Not at hc; nlinarith [hW.1]
    · rw [← eR] at hW
      by_contra hc; push Not at hc; nlinarith [hW.2]
    · rw [e]; exact Nat.mul_ne_zero (by omega) (by omega)
  · -- injectivity
    rintro ⟨ij₁, m₁, k₁⟩ h₁₁ h₁₂ ⟨ij₂, m₂, k₂⟩ h₂₁ h₂₂ heq
    obtain ⟨hW1, hmM1, hkN1, ham1, hbk1, _⟩ := rhs_ne_zero h₁₂
    obtain ⟨hW2, hmM2, hkN2, ham2, hbk2, _⟩ := rhs_ne_zero h₂₂
    obtain ⟨hmU1, hd1⟩ := ha m₁ ham1
    obtain ⟨hmU2, hd2⟩ := ha m₂ ham2
    have hkU1 := hb k₁ hbk1
    have hkU2 := hb k₂ hbk2
    obtain ⟨hm01, hk01, e1, _⟩ := arith m₁ k₁ hmU1 hkU1 hd1
    obtain ⟨hm02, hk02, e2, _⟩ := arith m₂ k₂ hmU2 hkU2 hd2
    have hfst := congrArg Sigma.fst heq
    have hsnd := congrArg Sigma.snd heq
    simp only at hfst hsnd
    have em : m₁ = m₂ := by
      rw [← Int.toNat_of_nonneg hm01.le, ← Int.toNat_of_nonneg hm02.le, hsnd]
    subst em
    have hr : 0 < m₁.toNat / fa := by
      have : 0 < m₁.toNat := by omega
      exact Nat.div_pos (Nat.le_of_dvd this hd1) hfa0
    have ek' : k₁.toNat = k₂.toNat := Nat.eq_of_mul_eq_mul_left hr hfst
    have ek : k₁ = k₂ := by
      rw [← Int.toNat_of_nonneg hk01.le, ← Int.toNat_of_nonneg hk02.le, ek']
    subst ek
    rw [Finset.mem_sigma] at h₁₁ h₂₁
    have hcast : ((m₁ * k₁ : ℤ) : ℝ) = (m₁:ℝ) * (k₁:ℝ) := by push_cast; ring
    rw [hcast] at hW1
    have hu := hGF3 (m₁:ℝ) (k₁:ℝ) hmU1 hkU1 hW1.1 hW1.2
    have eij : ij₁ = ij₂ := hu.unique ⟨h₁₁.1, hmM1.1, hmM1.2, hkN1.1, hkN1.2⟩
      ⟨h₂₁.1, hmM2.1, hmM2.2, hkN2.1, hkN2.2⟩
    subst eij
    rfl
  · -- surjectivity
    rintro ⟨n, mn⟩ hp hne
    rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp
    obtain ⟨⟨hn1, hn2⟩, hdvd, hne0⟩ := hp
    simp only at hdvd hne0 hne hn1 hn2
    have ham : a (mn : ℤ) ≠ 0 := by intro h0; apply hne; rw [h0]; ring
    have hbk : b ((fa * n / mn : ℕ) : ℤ) ≠ 0 := by intro h0; apply hne; rw [h0]; ring
    obtain ⟨hmU, hd⟩ := ha _ ham
    have hkU := hb _ hbk
    simp only [Int.toNat_natCast] at hd
    have hx' : x < (n:ℝ) := (Nat.floor_lt hxpos.le).mp hn1
    have hx'' : (n:ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).mp hn2
    have emk : mn * (fa * n / mn) = fa * n := Nat.mul_div_cancel' hdvd
    have eZ : ((mn : ℤ) * ((fa * n / mn : ℕ) : ℤ)) = (fa : ℤ) * (n : ℤ) := by
      have := congrArg (fun z : ℕ => (z : ℤ)) emk
      simpa only [Nat.cast_mul] using this
    have eR : (((mn : ℤ) * ((fa * n / mn : ℕ) : ℤ) : ℤ) : ℝ) = (fa:ℝ) * (n:ℝ) := by
      rw [eZ]; push_cast; ring
    have hW1 : (fa:ℝ) * x < (((mn : ℤ) * ((fa * n / mn : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [eR]; nlinarith
    have hW2 : (((mn : ℤ) * ((fa * n / mn : ℕ) : ℤ) : ℤ) : ℝ) ≤ 2 * ((fa:ℝ) * x) := by
      rw [eR]; nlinarith
    have hcast : (((mn : ℤ) * ((fa * n / mn : ℕ) : ℤ) : ℤ) : ℝ) =
        ((mn : ℤ) : ℝ) * (((fa * n / mn : ℕ) : ℤ) : ℝ) := by push_cast; ring
    obtain ⟨ij, ⟨hij, hm1, hm2, hk1, hk2⟩, _⟩ :=
      hGF3 _ _ hmU hkU (hcast ▸ hW1) (hcast ▸ hW2)
    have hMi : 0 < gM x ij.1 := by unfold gM; positivity
    have hMj : 0 < gM x ij.2 := by unfold gM; positivity
    refine ⟨⟨ij, (mn : ℤ), ((fa * n / mn : ℕ) : ℤ)⟩, ?_, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      refine ⟨hij, ⟨?_, Int.le_floor.mpr ?_⟩, ⟨?_, Int.le_floor.mpr ?_⟩⟩
      · have : (0:ℝ) < ((mn:ℤ):ℝ) := hMi.trans hm1
        have : (0:ℤ) < (mn:ℤ) := by exact_mod_cast this
        omega
      · push_cast at hm2 ⊢; linarith
      · have : (0:ℝ) < (((fa * n / mn : ℕ) : ℤ) : ℝ) := hMj.trans hk1
        have : (0:ℤ) < ((fa * n / mn : ℕ) : ℤ) := by exact_mod_cast this
        omega
      · push_cast at hk2 ⊢; linarith
    · simp only
      unfold dmask
      rw [if_pos ⟨hW1, hW2⟩, if_pos ⟨hm1, hm2⟩, if_pos ⟨hk1, hk2⟩, eZ]
      exact hne
    · simp only [Int.toNat_natCast]
      have hr : mn / fa * (fa * n / mn) = n := by
        obtain ⟨r, hr⟩ := hd
        have hmn0 : 0 < mn := Nat.pos_of_ne_zero (by rintro rfl; simp at hdvd; omega)
        rw [hr] at emk ⊢
        rw [Nat.mul_div_cancel_left r hfa0]
        have : fa * (r * (fa * n / (fa * r))) = fa * n := by rw [← mul_assoc]; exact emk
        exact Nat.eq_of_mul_eq_mul_left hfa0 this
      rw [hr]
  · -- values
    rintro ⟨ij, m, k⟩ h₁ h₂
    obtain ⟨hW, hmM, hkN, ham, hbk, hval⟩ := rhs_ne_zero h₂
    obtain ⟨hmU, hd⟩ := ha m ham
    have hkU := hb k hbk
    obtain ⟨hm0, hk0, e, eZ⟩ := arith m k hmU hkU hd
    simp only
    rw [hval]
    have hmpos : 0 < m.toNat := by omega
    have hq : fa * ((m.toNat / fa) * k.toNat) / m.toNat = k.toNat := by
      rw [e, Nat.mul_div_cancel_left _ hmpos]
    rw [hq, Int.toNat_of_nonneg hm0.le, Int.toNat_of_nonneg hk0.le]
    have : ((fa:ℤ) * (((m.toNat / fa) * k.toNat : ℕ) : ℤ)) + ν = m * k + ν := by rw [eZ]
    rw [this]


end Hyp991

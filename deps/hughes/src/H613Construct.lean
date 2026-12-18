import H613Bands
import H613Supports
namespace HeadV613
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead Finset
set_option maxHeartbeats 800000

lemma instance_for (t : ℕ) (ht : 10^30 ≤ t) :
    ∃ (X : Data) (hX : X.K = 21) (k : Kern) (M N : ℝ) (α β : ℤ → ℂ),
      RootHyp 21 (by norm_num) 2 (1/10) (3/10) 2 600 1 1 1
        (Real.log (Real.exp (vl t))) psi X hX k ∧
      X.J = ⌊Real.log (Real.exp (vl t)) ^ (1/10 : ℝ)⌋₊ ∧
      (∀ i : Fin X.K, (1 : ℝ)/32 ≤ Vb X i) ∧
      Real.exp (vl t)^(1/6 : ℝ) ≤ M ∧ Real.exp (vl t)^(1/6 : ℝ) ≤ N ∧
      M*N ≤ Real.exp (vl t)^(2 : ℝ) ∧
      (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M) ∧
      (∀ m : ℤ, ‖α m‖ ≤ 1) ∧
      (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2*N ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log (Real.exp (vl t)) ^ (1-(1/10 : ℝ))) →
          ¬ (p : ℤ) ∣ s) ∧
      (∀ s : ℤ, ‖β s‖ ≤ 1) ∧
      (∀ i : Fin X.K, ∃ p : ℕ, p ∈ P X i) ∧ k.η = nonvacHEta ∧
      ContDiff ℝ (⊤ : ℕ∞) k.η ∧ (k.η 1 = 0 ∧ k.η 2 = 1 ∧ k.η 4 = 0) ∧
      (∃ y : ℕ, k.Y = 2^y) ∧
      ∃ a b : Tup X, Nat.Coprime (aval a) (aval b) ∧
        0 < k.η ((aval a : ℝ)/k.Y) ∧ 0 < k.η ((aval b : ℝ)/k.Y) ∧
        ∃ m kk r s : ℤ,
          m ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ kk ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ ∧
          r ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ s ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ ∧
          α m = 1 ∧ α r = 1 ∧ β kk = 1 ∧ β s = 1 ∧ rawQ 1 (aval a) (aval b) m kk r s := by
  classical
  let X := data t
  have hX : X.K = 21 := rfl
  let L := vl t
  let x := Real.exp L
  obtain ⟨hL2,htL,hwlo,hwup,hsum,hstart,hsize⟩ := scale_bounds t ht
  obtain ⟨F,hba,hab,hbase⟩ := data_packet t
  have hb0 : 2 < (F.b (0 : Fin 21)).val := lt_of_le_of_lt (vn_two t 0) (hbase (0 : Fin 21)).2
  let Y : ℝ := 2^(Nat.log 2 F.bp)
  have hargs := dyadic_args F.ap F.bp hba hab F.bp_pos (F.bp_not_two_pow (0 : Fin 21) hb0 _)
  change 1 ≤ Y ∧ 1 < (F.bp : ℝ)/Y ∧ (F.bp : ℝ)/Y < 2 ∧
    1 < (F.ap : ℝ)/Y ∧ (F.ap : ℝ)/Y < 4 ∧ |((F.bp : ℝ)-F.ap)/Y| ≤ 4 at hargs
  have hY : 0 < Y := by linarith only [hargs.1]
  have hYbp : Y ≤ (F.bp : ℝ) := by
    dsimp [Y]
    exact_mod_cast (dyadic_window F.bp F.bp_pos).1
  have hbpY : (F.bp : ℝ) < 2*Y := (div_lt_iff₀ hY).mp hargs.2.2.1
  have hstartY : Real.exp (vw t 0) ≤ Y := by
    have htwice := F.bp_ge_twice (0 : Fin 21) (1 : Fin 21) (by change (1 : Fin 21) ≠ 0; decide)
    have htwicer : 2*((F.b (0 : Fin 21)).val : ℝ) ≤ F.bp := by exact_mod_cast htwice
    have hn : (vn t 0 : ℝ) < (F.b (0 : Fin 21)).val := by exact_mod_cast (hbase (0 : Fin 21)).2
    rw [exp_vw]
    linarith only [htwicer,hn,hbpY]
  have hlogY : Real.log Y ≤ (vl t)^(3/10 : ℝ) := by
    have hu : (F.bp : ℝ) ≤ Real.exp (2*∑ i, (data t).w i) := F.bp_upper (data_band_upper t)
    have hylog := (Real.log_le_iff_le_exp hY).mpr (hYbp.trans hu)
    exact hylog.trans hsum
  let k : Kern := ⟨Y,1,eta,psi,cmpM1 L 2 Y⟩
  have hroot : RootHyp 21 (by norm_num) 2 (1/10) (3/10) 2 600 1 1 1 L psi X hX k := by
    refine ⟨?_, hwup, ?_, rfl, eta_bound, eta_zero, rfl⟩
    · refine ⟨?_, ?_, hwlo, ?_, hargs.1, ?_⟩
      · intro i; rfl
      · exact vw_spacing t
      · change ((t^2 : ℕ) : ℝ) ≤ vl t^(1/10 : ℝ)
        rw [vl_root]
      · change Real.exp (vw t 0) ≤ 1*Y
        simpa only [one_mul] using hstartY
    · simpa only [one_mul] using hlogY
  have habstrict : F.ap < 2*F.bp := odd_ratio F.ap F.bp
    (F.ap_odd (fun i => lt_of_le_of_lt (vn_two t i) (hbase i).1)) hab
  have hb2 : 2 ≤ F.bp := by
    have hbdiv := F.bp_ge_twice (0 : Fin 21) (1 : Fin 21) (by change (1 : Fin 21) ≠ 0; decide)
    have hp := (Finset.mem_filter.mp (F.b (0 : Fin 21)).property).2.two_le
    omega
  let u : ℝ := Real.exp (L/2)
  let Z : ℝ := Real.exp (L^(1-(1/10 : ℝ)))
  obtain ⟨_,hZ,hhalf,hcap⟩ := large_scalar t ht
  have hu : 1 ≤ u := Real.one_le_exp_iff.mpr (by dsimp [L]; linarith only [hL2])
  have hau0 : (F.ap : ℝ) ≤ Real.exp (vl t^(3/10 : ℝ)) :=
    (F.ap_upper (data_band_upper t)).trans (Real.exp_le_exp.mpr hsum)
  have hau : (F.ap : ℝ) ≤ u := hau0.trans (Real.exp_le_exp.mpr hhalf)
  have hZu : Z ≤ u := Real.exp_le_exp.mpr hZ
  have hsmall : x^(1/6 : ℝ) ≤ u := by
    change Real.exp L ^ (1/6 : ℝ) ≤ Real.exp (L/2)
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    dsimp [L]
    linarith only [hL2]
  have h32a : 32*(F.ap : ℝ) ≤ Real.exp L := by
    have h32 : (32 : ℝ) = Real.exp (5*Real.log 2) := by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
      norm_num
    calc
      32*(F.ap : ℝ) ≤ 32*Real.exp (vl t^(3/10 : ℝ)) := mul_le_mul_of_nonneg_left hau0 (by norm_num)
      _ = Real.exp (5*Real.log 2+vl t^(3/10 : ℝ)) := by rw [h32,Real.exp_add]
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hcap
  have hubudget : 32*(F.ap : ℝ)*u^2 ≤ x^(2 : ℝ) := by
    have hu2 : u^2 = Real.exp L := by
      dsimp [u]
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [hu2]
    calc
      _ ≤ Real.exp L*Real.exp L := mul_le_mul_of_nonneg_right h32a (Real.exp_pos L).le
      _ = x^(2 : ℝ) := by rw [Real.rpow_two,pow_two]
  obtain ⟨M,N,α,β,hM,hN,hMN,hαs,hαb,hβs,hβb,hraw⟩ :=
    support_instance F.ap F.bp u Z hb2 hba habstrict hu hau hZu
  refine ⟨X,hX,k,M,N,α,β,?_,?_,data_vb t ht,hsmall.trans hM,hsmall.trans hN,
    hMN.trans hubudget,hαs,hαb,?_,hβb,?_,rfl,eta_smooth,eta_pins,
    ⟨Nat.log 2 F.bp,rfl⟩,F.a,F.b,pair_coprime t F,?_,?_,hraw⟩
  · simpa only [Real.log_exp] using hroot
  · simp only [Real.log_exp,vl_root]
    exact (Nat.floor_natCast (t^2)).symm
  · simpa only [Real.log_exp] using hβs
  · intro i
    exact ⟨(F.a i).val,(F.a i).property⟩
  · exact eta_pos _ hargs.2.2.2.1 hargs.2.2.2.2.1
  · change 0 < eta ((F.bp : ℝ)/Y)
    exact eta_pos _ hargs.2.1 (by linarith only [hargs.2.2.1])
end HeadV613

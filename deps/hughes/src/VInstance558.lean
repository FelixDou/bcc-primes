import VPacket558
import VScale558
import VEnvelope558
namespace V558
open Reg Count Dirty Engine EngineRoot Finset
set_option maxHeartbeats 800000
noncomputable def data (t : ℕ) : Data := bandData 21 (t^2) 2 (vw t)
lemma data_band_upper (t : ℕ) (i : Fin (data t).K) (p : ℕ) (hp : p ∈ P (data t) i) :
    (p : ℝ) ≤ Real.exp (2*(data t).w i) := by
  have hb := (Finset.mem_filter.mp hp).1
  change p ∈ exactBand 2 (vw t i) at hb
  have hr := (Finset.mem_filter.mp hb).1
  have hn : p ≤ ⌊Real.exp (2*vw t i)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hn
lemma data_packet (t : ℕ) :
    ∃ F : ListPair (data t), F.bp < F.ap ∧ F.ap ≤ 2*F.bp ∧
      (∀ i, vn t i < (F.a i).val ∧ vn t i < (F.b i).val) := by
  apply packet (data t) rfl (vn t)
  · intro i
    exact lt_of_lt_of_le (by decide : 0 < 2) (vn_two t i)
  · intro i p hp hlo hhi
    change Fin 21 at i
    apply Finset.mem_filter.mpr
    refine ⟨in_exactBand 2 (vw t i) p hp ?_ ?_, hp⟩
    · rw [exp_vw]
      exact_mod_cast hlo
    · have hn : p ≤ (vn t i)^2 := hhi.trans (chain_room t i)
      have he : Real.exp (2*vw t i) = (vn t i : ℝ)^2 := by
        rw [two_mul, Real.exp_add, exp_vw,pow_two]
      rw [he]
      exact_mod_cast hn
lemma instance_for (t : ℕ) (ht : 10^30 ≤ t) :
    ∃ (X : Data) (hX : X.K = 21) (k : Kern) (A B : ℝ),
      RootHyp 21 (by norm_num) 2 (1/10) (3/10) 2 600 1 1 1
        (Real.log (Real.exp (vl t))) psi X hX k ∧
      X.J = ⌊Real.log (Real.exp (vl t)) ^ (1/10 : ℝ)⌋₊ ∧
      Real.exp (vl t)^(1/6 : ℝ) ≤ A ∧ Real.exp (vl t)^(1/6 : ℝ) ≤ B ∧
      A ≤ Real.exp (vl t)^(2 : ℝ) ∧
      ¬ NoOmissionWindow461 X k ∧ Nonempty (AState X A B) ∧
      (∃ s u : AState X A B, kNuRaw X k 1 A B s u ≠ 0 ∧
        ∃ Dd : ℕ, IsOmission X (grpA s) Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2*k.d0) ∧
      ContDiff ℝ (⊤ : ℕ∞) k.η ∧ (∃ j : ℕ, k.Y = 2^j) ∧
      (∃ j : ℕ, k.d0 = 2^j) ∧
      BFirst 21 (by norm_num) X hX ≤ Real.exp (Real.log (Real.exp (vl t))^(1/10 : ℝ)) ∧
      0 < C (setup X) := by
  classical
  let X := data t
  have hX : X.K = 21 := rfl
  let L := vl t
  let x := Real.exp L
  obtain ⟨hL2,htL,hwlo,hwup,hsum,hstart,hsize⟩ := scale_bounds t ht
  obtain ⟨F,hba,hab,hbase⟩ := data_packet t
  have hb0 : 2 < (F.b (0 : Fin 21)).val := lt_of_le_of_lt (vn_two t 0) (hbase (0 : Fin 21)).2
  let Y : ℝ := 2^(Nat.log 2 F.bp)
  let d0 : ℝ := 2^(Nat.log 2 F.d)
  have hargs := dyadic_args F.ap F.bp hba hab F.bp_pos (F.bp_not_two_pow (0 : Fin 21) hb0 _)
  change 1 ≤ Y ∧ 1 < (F.bp : ℝ)/Y ∧ (F.bp : ℝ)/Y < 2 ∧
    1 < (F.ap : ℝ)/Y ∧ (F.ap : ℝ)/Y < 4 ∧ |((F.bp : ℝ)-F.ap)/Y| ≤ 4 at hargs
  have hY : 0 < Y := by linarith [hargs.1]
  have hd0 : 0 < d0 := by dsimp [d0]; positivity
  have hdwin : d0 ≤ (F.d : ℝ) ∧ (F.d : ℝ) < 2*d0 := by
    obtain ⟨h1,h2⟩ := dyadic_window F.d F.d_pos
    dsimp [d0]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hYbp : Y ≤ (F.bp : ℝ) := by
    dsimp [Y]
    exact_mod_cast (dyadic_window F.bp F.bp_pos).1
  have hbpY : (F.bp : ℝ) < 2*Y := (div_lt_iff₀ hY).mp hargs.2.2.1
  have hstartY : Real.exp (vw t 0) ≤ Y := by
    have htwice := F.bp_ge_twice (0 : Fin 21) (1 : Fin 21) (by change (1 : Fin 21) ≠ 0; decide)
    have htwicer : 2*((F.b (0 : Fin 21)).val : ℝ) ≤ F.bp := by exact_mod_cast htwice
    have hn : (vn t 0 : ℝ) < (F.b (0 : Fin 21)).val := by exact_mod_cast (hbase (0 : Fin 21)).2
    rw [exp_vw]
    linarith
  have hlogY : Real.log Y ≤ (vl t)^(3/10 : ℝ) := by
    have hu : (F.bp : ℝ) ≤ Real.exp (2*∑ i, (data t).w i) := F.bp_upper (data_band_upper t)
    have hYexp := hYbp.trans hu
    have hylog := (Real.log_le_iff_le_exp hY).mpr hYexp
    exact hylog.trans hsum
  have hprod : (F.d*F.ap*F.bp : ℝ) ≤ x/2 := by
    have hu := F.total_upper (data_band_upper t)
    have hs : 2*((X.J : ℝ)+2)*(∑ i, X.w i)+Real.log 2 ≤ L := hsize
    have hexp := Real.exp_le_exp.mpr hs
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    change (F.d*F.ap*F.bp : ℝ) ≤ Real.exp L/2
    have hm := mul_le_mul_of_nonneg_right hu (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hx2 : 2 ≤ x := by
    have he := Real.add_one_le_exp L
    change 2 ≤ Real.exp L
    linarith
  let k : Kern := ⟨Y,d0,eta,psi,cmpM1 L 2 Y⟩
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
  have hh : (2 : ℤ) ≤ ⌈x⌉ := by
    exact_mod_cast (hx2.trans (Int.le_ceil x))
  obtain ⟨A,B,s,u,hsg,hug,hsp,hup,hA,hB⟩ := F.states ⌈x⌉ hh hba
  have hposbounds := coordinate_real_bounds F.d F.ap F.bp ⌈x⌉ x F.d_pos F.bp_pos hba hx2
    (Int.le_ceil x) (Int.ceil_lt_add_one x).le hprod
  have hxA : x^(1/6 : ℝ) ≤ A := hA.symm ▸ hposbounds.1
  have hAx : A ≤ x^(2 : ℝ) := hA.symm ▸ hposbounds.2
  have hxB : x^(1/6 : ℝ) ≤ B := by rw [hB]; linarith
  have hraw : kNuRaw X k 1 A B s u ≠ 0 := by
    apply F.raw_ne k s u hsg hug
    · rw [hsp,hup]
      exact determinant_recipe _ _ _ _
    · exact hd0
    · exact hdwin
    · exact (eta_pos _ hargs.2.2.2.1 hargs.2.2.2.2.1).ne'
    · exact (eta_pos _ hargs.2.1 (by linarith [hargs.2.2.1])).ne'
    · change psi (((F.bp : ℝ)-F.ap)/Y) ≠ 0
      rw [psi_one _ hargs.2.2.2.2.2]
      norm_num
  have hNo : ¬ NoOmissionWindow461 X k := by
    intro he
    have hh := he F.left F.left_valid F.d F.omission
    exact hh hdwin
  refine ⟨X,hX,k,A,B,?_,?_,hxA,hxB,hAx,hNo,⟨s⟩,?_,eta_smooth,
    ⟨Nat.log 2 F.bp,rfl⟩,⟨Nat.log 2 F.d,rfl⟩,?_,F.C_pos⟩
  · simpa only [Real.log_exp] using hroot
  · simp only [Real.log_exp,vl_root]
    exact (Nat.floor_natCast (t^2)).symm
  · exact ⟨s,u,hraw,F.d,by rw [hsg]; exact F.omission,hdwin.1,hdwin.2⟩
  · change Real.exp (vw t 0) ≤ Real.exp (Real.log (Real.exp (vl t))^(1/10 : ℝ))
    rw [Real.log_exp]
    exact Real.exp_le_exp.mpr hstart
end V558

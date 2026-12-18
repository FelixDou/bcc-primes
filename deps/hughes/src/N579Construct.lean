import N579Setup
import N579DataOmit
import N579Functions
import N579Budget
namespace EndV579
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd Finset
set_option maxHeartbeats 800000
lemma instance_for (t : ℕ) (ht : 10^30 ≤ t) :
    ∃ (X : Data) (hX : X.K = 21) (k : Kern) (M N : ℝ)
      (α β : ℤ → ℂ) (n : ℕ),
      RootHyp 21 (by norm_num) 2 (1/10) (3/10) 2 600 1 1 1
        (Real.log (Real.exp (vl t))) psi X hX k ∧
      X.J = ⌊Real.log (Real.exp (vl t)) ^ (1/10 : ℝ)⌋₊ ∧
      0 < M ∧ Real.exp (vl t)^(1/6 : ℝ) ≤ k.Y*M ∧ Real.exp (vl t)^(1/6 : ℝ) ≤ N ∧
      2^n*k.Y*M ≤ Real.exp (vl t)^(2 : ℝ) ∧
      (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*M) ∧
      (∀ m : ℤ, ‖α m‖ ≤ 1) ∧
      (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2*N ∧ ∀ q : Site X, ¬ (val q : ℤ) ∣ s) ∧
      (∀ s : ℤ, ‖β s‖ ≤ 1) ∧
      (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2^n) ∧
      ContDiff ℝ (⊤ : ℕ∞) k.η ∧ (∃ y : ℕ, k.Y = 2^y) ∧ 0 < C (setup X) ∧
      ∃ j : ℕ, j < n ∧ ∃ s u : AState X (2^j*k.Y*M) N,
        fSig X (2^j*k.Y*M) N (fun _ => 1) α β s = 1 ∧
        fSig X (2^j*k.Y*M) N (fun _ => 1) α β u = 1 ∧
        kNuRaw X (kAt k j) 1 (2^j*k.Y*M) N s u ≠ 0 := by
  classical
  let X := data t
  have hX : X.K = 21 := rfl
  let L := vl t
  let x := Real.exp L
  obtain ⟨hL2,htL,hwlo,hwup,hsum,hstart,hsize⟩ := scale_bounds t ht
  obtain ⟨F,hba,hab,hbase⟩ := data_packet t
  have hb0 : 2 < (F.b (0 : Fin 21)).val := lt_of_le_of_lt (vn_two t 0) (hbase (0 : Fin 21)).2
  let Y : ℝ := 2^(Nat.log 2 F.bp)
  let j : ℕ := Nat.log 2 F.d
  let d0 : ℝ := 2^j
  let E : ℕ := ∑ i : Fin 21, ve t i
  let n : ℕ := 2*(t^2+1)*E+1
  have homit (G : Finset (Site X)) (hG : IsG (setup X) G) (Dd : ℕ) (hD : IsOmission X G Dd) : Dd < 2^n :=
    data_omit t G hG Dd hD
  have hdn : F.d < 2^n := homit F.left F.left_valid F.d F.omission
  have hjn : j < n := by
    have hjd := (dyadic_window F.d F.d_pos).1
    have : (2 : ℕ)^j < 2^n := hjd.trans_lt hdn
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
  have hargs := dyadic_args F.ap F.bp hba hab F.bp_pos (F.bp_not_two_pow (0 : Fin 21) hb0 _)
  change 1 ≤ Y ∧ 1 < (F.bp : ℝ)/Y ∧ (F.bp : ℝ)/Y < 2 ∧
    1 < (F.ap : ℝ)/Y ∧ (F.ap : ℝ)/Y < 4 ∧ |((F.bp : ℝ)-F.ap)/Y| ≤ 4 at hargs
  have hY : 0 < Y := by linarith only [hargs.1]
  have hd0 : 0 < d0 := by dsimp [d0]; positivity
  have hdwin : d0 ≤ (F.d : ℝ) ∧ (F.d : ℝ) < 2*d0 := by
    obtain ⟨h1,h2⟩ := dyadic_window F.d F.d_pos
    dsimp only [d0,j]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hYbp : Y ≤ (F.bp : ℝ) := by
    dsimp [Y]
    exact_mod_cast (dyadic_window F.bp F.bp_pos).1
  have hbpY : (F.bp : ℝ) < 2*Y := (div_lt_iff₀ hY).mp hargs.2.2.1
  have hYa : Y ≤ (F.ap : ℝ) := by
    have : (F.bp : ℝ) < F.ap := by exact_mod_cast hba
    linarith only [hYbp,this]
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
  have hx2 : 2 ≤ x := by
    have he := Real.add_one_le_exp L
    change 2 ≤ Real.exp L
    linarith only [he,hL2]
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
  let h : ℤ := ⌈x⌉
  have hh : (2 : ℤ) ≤ h := by exact_mod_cast (hx2.trans (Int.le_ceil x))
  let m : ℤ := F.ap*h-1
  let r : ℤ := F.bp*h-1
  let p : ℤ := (F.d : ℤ)*F.bp*m
  let q : ℤ := (F.d : ℤ)*F.ap*r
  let R : ℤ := allProd X
  let M : ℝ := r
  let N : ℝ := (R*q+1 : ℤ)
  have habstrict : F.ap < 2*F.bp := odd_ratio F.ap F.bp
    (F.ap_odd (fun i => lt_of_le_of_lt (vn_two t i) (hbase i).1)) hab
  have hmm : m ≤ 2*r := by
    have habz : (F.ap : ℤ) ≤ 2*(F.bp : ℤ)-1 := by
      have hz : (F.ap : ℤ)+1 ≤ 2*(F.bp : ℤ) := by exact_mod_cast Nat.succ_le_of_lt habstrict
      linarith only [hz]
    dsimp [m,r]
    nlinarith only [mul_le_mul_of_nonneg_right habz (le_trans (by norm_num : (0 : ℤ) ≤ 2) hh),hh]
  have hmr : r ≤ m := by
    have hbap : (F.bp : ℤ) < F.ap := by exact_mod_cast hba
    dsimp [r,m]
    nlinarith only [mul_le_mul_of_nonneg_right hbap.le (le_trans (by norm_num : (0 : ℤ) ≤ 2) hh)]
  have hb2 : (2 : ℤ) ≤ F.bp := by
    have hbdiv := F.bp_ge_twice (0 : Fin 21) (1 : Fin 21) (by change (1 : Fin 21) ≠ 0; decide)
    have hp := (Finset.mem_filter.mp (F.b (0 : Fin 21)).property).2.one_lt.le
    have htwo : 2 ≤ F.bp := (Nat.mul_le_mul_left 2 hp).trans hbdiv
    exact_mod_cast htwo
  have hxM : x ≤ M := by
    have hxceil := Int.le_ceil x
    have hrh : h ≤ r := by
      dsimp [r]
      nlinarith only [mul_le_mul_of_nonneg_right hb2 (le_trans (by norm_num : (0 : ℤ) ≤ 2) hh),hh]
    have : (h : ℝ) ≤ M := by
      change (h : ℝ) ≤ (r : ℝ)
      exact_mod_cast hrh
    exact hxceil.trans this
  have hM : 0 < M := by linarith only [hxM,hx2]
  have hrpow : x^(1/6 : ℝ) ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith only [hx2]) (show (1/6 : ℝ) ≤ 1 by norm_num)
  have hxYM : x^(1/6 : ℝ) ≤ Y*M := by
    have : M ≤ Y*M := by nlinarith only [mul_le_mul_of_nonneg_right hargs.1 hM.le]
    exact hrpow.trans (hxM.trans this)
  have hR1 : (1 : ℤ) ≤ R := allProd_pos X
  have hqa : (1 : ℤ) ≤ (F.d : ℤ)*F.ap := by
    have hd : (1 : ℤ) ≤ F.d := by exact_mod_cast F.d_pos
    have ha : (1 : ℤ) ≤ F.ap := by exact_mod_cast F.ap_pos
    nlinarith only [hd,ha,mul_le_mul_of_nonneg_right hd (le_trans (by norm_num : (0 : ℤ) ≤ 1) ha)]
  have hr0 : (0 : ℤ) < r := by
    have hMr : (0 : ℝ) < (r : ℝ) := hM
    exact_mod_cast hMr
  have hrN : r ≤ R*q+1 := by
    have hq : r ≤ q := by
      dsimp [q]
      nlinarith only [mul_le_mul_of_nonneg_right hqa hr0.le]
    have hq0 : 0 ≤ q := le_trans hr0.le hq
    nlinarith only [hq,mul_le_mul_of_nonneg_right hR1 hq0]
  have hxN : x^(1/6 : ℝ) ≤ N := by
    have : M ≤ N := by
      change (r : ℝ) ≤ ((R*q+1 : ℤ) : ℝ)
      exact_mod_cast hrN
    exact hrpow.trans (hxM.trans this)
  have hbudget : 2^n*Y*M ≤ x^(2 : ℝ) := by
    apply endpoint_budget (t^2) E F.bp x Y h hx2 hY.le hYbp
    · exact data_bp_upper t F
    · exact (Int.ceil_lt_add_one x).le
    · exact scale_cap t ht
  obtain ⟨s,u,hsg,hug,hsp,hup⟩ := F.endpoint_states h hh hba Y d0 hY hd0 hYa hbpY hdwin hmm
  change AState X (d0*Y*M) N at s u
  let α : ℤ → ℂ := twoInd m r
  let β : ℤ → ℂ := twoInd (R*p+1) (R*q+1)
  have hαsupp (z : ℤ) (hz : α z ≠ 0) : M ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*M := by
    rcases twoInd_support m r z hz with rfl | rfl
    · constructor
      · change (r : ℝ) ≤ (m : ℝ)
        exact_mod_cast hmr
      · change (m : ℝ) ≤ 2*(r : ℝ)
        exact_mod_cast hmm
    · exact ⟨le_rfl,by linarith only [hM]⟩
  have hβsupp (z : ℤ) (hz : β z ≠ 0) :
      N ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2*N ∧ ∀ a : Site X, ¬ (val a : ℤ) ∣ z := by
    rcases twoInd_support (R*p+1) (R*q+1) z hz with rfl | rfl
    · obtain ⟨_,_,hqp,hpq⟩ := coordinate_bounds F.d F.ap F.bp h
        (by exact_mod_cast F.d_pos) (by exact_mod_cast F.bp_pos) (by exact_mod_cast hba) hh
      have hlo : R*q+1 ≤ R*p+1 := by
        have hz : q ≤ p := hqp
        nlinarith only [mul_le_mul_of_nonneg_left hz (le_trans (by norm_num : (0 : ℤ) ≤ 1) hR1)]
      have hup : R*p+1 ≤ 2*(R*q+1) := by
        have hz : p ≤ 2*q := hpq
        nlinarith only [mul_le_mul_of_nonneg_left hz (le_trans (by norm_num : (0 : ℤ) ≤ 1) hR1)]
      refine ⟨?_,?_,fun a => slope_free p a⟩
      · change (((R*q+1 : ℤ) : ℝ)) ≤ (((R*p+1 : ℤ) : ℝ))
        exact_mod_cast hlo
      · change (((R*p+1 : ℤ) : ℝ)) ≤ 2*(((R*q+1 : ℤ) : ℝ))
        exact_mod_cast hup
    · refine ⟨le_rfl,?_,fun a => slope_free q a⟩
      have hMN : M ≤ N := by
        change (r : ℝ) ≤ ((R*q+1 : ℤ) : ℝ)
        exact_mod_cast hrN
      linarith only [hM,hMN]
  have hfs : fSig X (d0*Y*M) N (fun _ => 1) α β s = 1 := by
    apply fSig_one s m α β
    · rw [hsp]
      change p = (prodG X (grpA s) : ℤ)*m
      rw [hsg]
      change p = ((∏ z ∈ F.left, val z : ℕ) : ℤ)*m
      rw [F.left_prod]
      push_cast
      rfl
    · rw [hsg]
      change (∏ z ∈ F.left, val z) ≠ 0
      rw [F.left_prod]
      exact Nat.ne_of_gt (Nat.mul_pos F.d_pos F.bp_pos)
    · exact twoInd_one_left m r
    · rw [hsp]
      exact twoInd_one_left _ _
  have hfu : fSig X (d0*Y*M) N (fun _ => 1) α β u = 1 := by
    apply fSig_one u r α β
    · rw [hup]
      change q = (prodG X (grpA u) : ℤ)*r
      rw [hug]
      change q = ((∏ z ∈ F.right, val z : ℕ) : ℤ)*r
      rw [F.right_prod]
      push_cast
      rfl
    · rw [hug]
      change (∏ z ∈ F.right, val z) ≠ 0
      rw [F.right_prod]
      exact Nat.ne_of_gt (Nat.mul_pos F.d_pos F.ap_pos)
    · exact twoInd_one_right m r
    · rw [hup]
      exact twoInd_one_right _ _
  have hraw : kNuRaw X (kAt k j) 1 (d0*Y*M) N s u ≠ 0 := by
    apply F.raw_ne (kAt k j) s u hsg hug
    · rw [hsp,hup]
      exact slope_det _ _ _ _ _
    · exact hd0
    · exact hdwin
    · exact (eta_pos _ hargs.2.2.2.1 hargs.2.2.2.2.1).ne'
    · exact (eta_pos _ hargs.2.1 (by linarith only [hargs.2.2.1])).ne'
    · change psi (((F.bp : ℝ)-F.ap)/Y) ≠ 0
      rw [psi_one _ hargs.2.2.2.2.2]
      norm_num
  refine ⟨X,hX,k,M,N,α,β,n,?_,?_,hM,hxYM,hxN,hbudget,hαsupp,
    twoInd_norm m r,hβsupp,twoInd_norm _ _,homit,eta_smooth,⟨Nat.log 2 F.bp,rfl⟩,F.C_pos,
    j,hjn,s,u,hfs,hfu,hraw⟩
  · simpa only [Real.log_exp] using hroot
  · simp only [Real.log_exp,vl_root]
    exact (Nat.floor_natCast (t^2)).symm
end EndV579

import ModuliPlan
import ModuliScaleCertificates

/-! Local helpers and explicit-function CoverBody. No gate submission; no proof of OneScale or Covering. -/
namespace ModuliAuxScale
open Filter Asymptotics Finset ModuliPlan

lemma k_pos {κ : ℝ} (hκ : 0 < κ) : 0 < k κ := by
  exact lt_min (by positivity) (by norm_num)
lemma k_le_tenth (κ : ℝ) : k κ ≤ 1 / 10 := min_le_right _ _
lemma k_le_half (κ : ℝ) : k κ ≤ κ / 2 := min_le_left _ _
lemma k_lt_quarter (κ : ℝ) : k κ < 1 / 4 := lt_of_le_of_lt (k_le_tenth κ) (by norm_num)
lemma k_lt_one (κ : ℝ) : k κ < 1 := lt_of_le_of_lt (k_le_tenth κ) (by norm_num)
lemma k_lt_self {κ : ℝ} (hκ : 0 < κ) : k κ < κ := lt_of_le_of_lt (k_le_half κ) (by linarith)

lemma witness (N : ℕ) (κ x : ℝ) :
    ∃ t : Fin (N+1) → ℕ, StrictMono t ∧
      ∀ i, w N κ x i = Real.log x ^ k κ * (8 * (2 : ℝ)) ^ t i := by
  exact ⟨Fin.val, fun _ _ h => h, fun i => by norm_num [w]⟩

noncomputable def coeff (N : ℕ) : ℝ := (3/2 : ℝ) * ∑ i : Fin (N+1), (16 : ℝ)^i.val
lemma coeff_nonneg (N : ℕ) : 0 ≤ coeff N := by unfold coeff; positivity
lemma log_Y0 (N : ℕ) (κ x : ℝ) :
    Real.log (Y0 N κ x) = coeff N * Real.log x ^ k κ := by
  simp only [Y0, Real.log_exp, sigma, w, ← Finset.mul_sum, coeff]
  ring
lemma Y0_pos (N : ℕ) (κ x : ℝ) : 0 < Y0 N κ x := Real.exp_pos _
lemma Y0_eq (N : ℕ) (κ x : ℝ) :
    Y0 N κ x = Real.exp (coeff N * Real.log x ^ k κ) := by
  rw [← log_Y0, Real.exp_log (Y0_pos N κ x)]
lemma log_Y0_bigO (N : ℕ) (κ : ℝ) :
    (fun x => Real.log (Y0 N κ x)) =O[atTop] (fun x => Real.log x ^ k κ) := by
  simpa only [log_Y0] using
    (Asymptotics.isBigO_refl (fun x : ℝ => Real.log x ^ k κ) atTop).const_mul_left (coeff N)

lemma Y0_mono (N : ℕ) {κ x y : ℝ} (hκ : 0 ≤ κ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    Y0 N κ x ≤ Y0 N κ y := by
  rw [Y0_eq, Y0_eq]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (coeff_nonneg N)
  exact Real.rpow_le_rpow (Real.log_nonneg hx)
    (Real.log_le_log (by linarith) hxy) (le_min (by positivity) (by norm_num))

lemma phi_doubling (N : ℕ) {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 1 ≤ x) :
    phi N κ (2*x) ≤ 2 * phi N κ x := by
  unfold phi
  calc
    2*x / Y0 N κ (2*x) ≤ 2*x / Y0 N κ x :=
      div_le_div_of_nonneg_left (by linarith) (Y0_pos N κ x)
        (Y0_mono N hκ hx (by linarith))
    _ = 2 * (x / Y0 N κ x) := by ring

/-- A uniform elementary domination lemma with an arbitrary real multiplier. -/
lemma eventually_mul_rpow_le {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * t^a ≤ t^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop C), eventually_gt_atTop (0 : ℝ)] with t hC ht
  calc
    C * t^a ≤ t^(b-a) * t^a := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht.le _)
    _ = t^b := by rw [← Real.rpow_add ht]; congr 1; ring

lemma eventually_logY0_le (N : ℕ) (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log (Y0 N κ x) ≤ ε * Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_mul_rpow_le (k_lt_one κ) (coeff N / ε))] with x hx
  rw [Real.rpow_one] at hx
  rw [log_Y0]
  have h := mul_le_mul_of_nonneg_left hx hε.le
  have he : ε * (coeff N / ε * Real.log x ^ k κ) = coeff N * Real.log x ^ k κ := by field_simp
  rwa [he] at h

lemma phi_eq_exp (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    phi N κ x = Real.exp (Real.log x - Real.log (Y0 N κ x)) := by
  rw [Real.exp_sub, Real.exp_log hx, Real.exp_log (Y0_pos N κ x), phi]

lemma phi_tendsto (N : ℕ) (κ : ℝ) : Tendsto (phi N κ) atTop atTop := by
  have h : Tendsto (fun x => Real.log x - Real.log (Y0 N κ x)) atTop atTop := by
    apply tendsto_atTop_mono' _ _
      ((Real.tendsto_log_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
    filter_upwards [eventually_logY0_le N κ (by norm_num : (0 : ℝ) < 1/2)] with x hx
    linarith
  apply (Real.tendsto_exp_atTop.comp h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (phi_eq_exp N κ hx).symm

lemma eventually_band_bound (N : ℕ) (κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ i : Fin (N+1), 2 * w N κ x i ≤ Real.log x ^ (1/4 : ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_mul_rpow_le (k_lt_quarter κ) (2 * (16 : ℝ)^N)), eventually_ge_atTop (1 : ℝ)] with x hx hx1 i
  have hi : (16 : ℝ)^i.val ≤ 16^N := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)
  have hL := Real.rpow_nonneg (Real.log_nonneg hx1) (k κ)
  calc
    2 * w N κ x i ≤ (2 * (16 : ℝ)^N) * Real.log x ^ k κ := by
      dsimp [w]; nlinarith [mul_le_mul_of_nonneg_left hi hL]
    _ ≤ _ := hx

lemma W_lower (B : ℝ) {x : ℝ} (hx : 1 ≤ Real.log x) :
    Real.log x ^ B ≤ W B x := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)

lemma eventually_mul_log_le_rpow {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * Real.log t ≤ t^a := by
  have h := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg ht0 a)] using
    le_trans (le_abs_self (C * Real.log t)) ht

lemma eventually_W_upper (B κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, W B x ≤ Real.exp (Real.log x ^ (1-k κ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_mul_log_le_rpow (sub_pos.mpr (k_lt_one κ)) (max B 1)), Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with x hx hL
  rw [W, Real.rpow_def_of_pos hL]
  exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hx)


lemma band_bounds {c w0 : ℝ} {p : ℕ} (hp : p ∈ Moduli.band c w0) :
    Real.exp w0 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c*w0) := by
  obtain ⟨hpR, hpP, hpL⟩ := Finset.mem_filter.mp hp
  refine ⟨hpL, ?_⟩
  have hpF : p ≤ ⌊Real.exp (c*w0)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hpR)
  exact le_trans (by exact_mod_cast hpF) (Nat.floor_le (Real.exp_pos _).le)

lemma w_separated (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x)
    {i j : Fin (N+1)} (hij : i < j) : 2 * w N κ x i ≤ w N κ x j := by
  have hpow : (16 : ℝ)^(i.val+1) ≤ 16^j.val :=
    pow_le_pow_right₀ (by norm_num) hij
  rw [pow_succ] at hpow
  have hpow0 : 0 ≤ (16 : ℝ)^i.val := by positivity
  have hL := Real.rpow_nonneg (Real.log_nonneg hx) (k κ)
  have h2 : 2 * (16 : ℝ)^i.val ≤ 16^j.val := by linarith
  have hm := mul_le_mul_of_nonneg_left h2 hL
  dsimp [w]
  nlinarith

lemma bands_pairwise_disjoint (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Pairwise (fun i j : Fin (N+1) => Disjoint (Moduli.band 2 (w N κ x i))
      (Moduli.band 2 (w N κ x j))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨hli, hui⟩ := band_bounds hpi
  obtain ⟨hlj, huj⟩ := band_bounds hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := Real.exp_le_exp.mpr (w_separated N κ hx hlt)
    linarith
  · have h := Real.exp_le_exp.mpr (w_separated N κ hx hgt)
    linarith

/-- Parity repair, retaining natural moduli and the original integer shift. -/
def repair (ν : ℤ) (h : ℕ) : ℕ := if Odd ((h : ℤ)+ν) then h else 2*h

lemma repair_eq_or (ν : ℤ) (h : ℕ) : repair ν h = h ∨ repair ν h = 2*h := by
  unfold repair; split_ifs <;> simp

lemma odd_shift_of_bad {ν : ℤ} {h : ℕ} (hc : h.Coprime ν.natAbs)
    (hbad : ¬ Odd ((h : ℤ)+ν)) : Odd ν := by
  by_contra hn
  have heν : Even ν := Int.not_odd_iff_even.mp hn
  have hhZ : Even (h : ℤ) := by
    apply Int.not_odd_iff_even.mp
    intro hh
    exact hbad (hh.add_even heν)
  have hh : Even h := by exact_mod_cast hhZ
  have heabs : Even ν.natAbs := heν.natAbs
  have hf := Nat.eq_one_of_dvd_coprimes hc (even_iff_two_dvd.mp hh) (even_iff_two_dvd.mp heabs)
  norm_num at hf

lemma repair_coprime {ν : ℤ} {h : ℕ} (hc : h.Coprime ν.natAbs) :
    (repair ν h).Coprime ν.natAbs := by
  unfold repair
  split_ifs with ho
  · exact hc
  · exact (Nat.coprime_two_left.mpr (odd_shift_of_bad hc ho).natAbs).mul_left hc

lemma repair_odd {ν : ℤ} {h : ℕ} (hc : h.Coprime ν.natAbs) :
    Odd ((repair ν h : ℕ) + ν : ℤ) := by
  unfold repair
  split_ifs with ho
  · exact ho
  · push_cast
    exact (even_two_mul (h : ℤ)).add_odd (odd_shift_of_bad hc ho)

lemma repair_bounds (ν : ℤ) (h : ℕ) : h ≤ repair ν h ∧ repair ν h ≤ 2*h := by
  rcases repair_eq_or ν h with he | he <;> rw [he] <;> omega

lemma dvd_repair (ν : ℤ) (h : ℕ) : h ∣ repair ν h := by
  rcases repair_eq_or ν h with he | he <;> simp [he]

lemma repair_residue {ν p : ℤ} {h : ℕ}
    (hp : p ≡ -ν [ZMOD (repair ν h : ℤ)]) : p ≡ -ν [ZMOD (h : ℤ)] := by
  exact hp.of_dvd (by exact_mod_cast dvd_repair ν h)

lemma repair_fiber {ν : ℤ} {h m : ℕ} (he : repair ν h = m) : h = m ∨ h = m/2 := by
  rcases repair_eq_or ν h with hh | hh
  · exact Or.inl (hh.symm.trans he)
  · right; omega

lemma repair_fiber_card (ν : ℤ) (s : Finset ℕ) (m : ℕ) :
    (s.filter (fun h => repair ν h = m)).card ≤ 2 := by
  have hs : s.filter (fun h => repair ν h = m) ⊆ {m, m/2} := by
    intro h hh
    simpa only [Finset.mem_insert, Finset.mem_singleton] using repair_fiber (Finset.mem_filter.mp hh).2
  exact (Finset.card_le_card hs).trans (by simpa using (Finset.card_insert_le m ({m/2} : Finset ℕ)))


lemma eventually_two_rpow_lt_exp {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∀ᶠ t : ℝ in atTop, 2 * t^a < Real.exp (t^r) := by
  filter_upwards [eventually_mul_log_le_rpow hr (2*a),
    (tendsto_rpow_atTop hr).eventually (eventually_gt_atTop (2*Real.log 2)),
    eventually_gt_atTop (0 : ℝ)] with t ht hlog ht0
  have hh : Real.log 2 + a * Real.log t < t^r := by linarith
  have he := Real.exp_lt_exp.mpr hh
  simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ)<2),
    Real.rpow_def_of_pos ht0, mul_comm a (Real.log t)] using he

lemma eventually_primes_large (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ν : ℤ) :
    ∀ᶠ x : ℝ in atTop, ∀ (i : Fin (N+1)) (p : ℕ),
      p ∈ Moduli.band 2 (w N κ x i) → (z B x : ℝ) < p ∧ 2 + (ν.natAbs : ℝ) < p := by
  have hbase : Tendsto (fun x : ℝ => Real.exp (Real.log x ^ k κ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (k_pos hκ)).comp Real.tendsto_log_atTop)
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_two_rpow_lt_exp (k_pos hκ) (max B 1)),
    hbase.eventually (eventually_gt_atTop (2 + (ν.natAbs : ℝ))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hz hν hL i p hp
  have hw0 := Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) (k κ)
  have hpow : (1 : ℝ) ≤ 16^i.val := one_le_pow₀ (by norm_num)
  have hw : Real.log x ^ k κ ≤ w N κ x i := by
    dsimp [w]; nlinarith
  have hp0 := (Real.exp_le_exp.mpr hw).trans_lt (band_bounds hp).1
  have hW : 1 ≤ W B x := Real.one_le_rpow hL (by exact le_trans (by norm_num) (le_max_right B 1))
  have hzW : (z B x : ℝ) ≤ W B x + 1 := by
    dsimp [z]; push_cast
    have hf := Nat.floor_le (by linarith : 0 ≤ W B x)
    linarith
  constructor
  · exact (le_trans hzW (by linarith : W B x+1 ≤ 2*W B x)).trans_lt (hz.trans hp0)
  · exact hν.trans hp0

/-- All cofactor parameter inequalities at one common eventual threshold. -/
lemma eventually_parameters (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (B : ℝ) (ν : ℤ) :
    ∀ᶠ x : ℝ in atTop,
      (∀ i : Fin (N+1), 2 * w N κ x i ≤ Real.log x ^ (1/4 : ℝ)) ∧
      Real.log x ^ B ≤ W B x ∧ W B x ≤ Real.exp (Real.log x ^ (1-k κ)) ∧
      (∀ (i : Fin (N+1)) (p : ℕ), p ∈ Moduli.band 2 (w N κ x i) →
        (z B x : ℝ) < p ∧ 2 + (ν.natAbs : ℝ) < p) ∧
      Pairwise (fun i j : Fin (N+1) => Disjoint (Moduli.band 2 (w N κ x i))
        (Moduli.band 2 (w N κ x j))) := by
  filter_upwards [eventually_band_bound N κ, eventually_W_upper B κ,
    eventually_primes_large N hκ B ν, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with x hb hW hp hL hx
  exact ⟨hb, W_lower B hL, hW, hp, bands_pairwise_disjoint N κ hx⟩

lemma eventually_mul_rpow_le_mul {a b : ℝ} (hab : a < b) (C : ℝ)
    {D : ℝ} (hD : 0 < D) : ∀ᶠ t : ℝ in atTop, C*t^a ≤ D*t^b := by
  filter_upwards [eventually_mul_rpow_le hab (C/D)] with t ht
  calc
    C*t^a = D*((C/D)*t^a) := by field_simp
    _ ≤ D*t^b := mul_le_mul_of_nonneg_left ht hD.le

lemma eventually_add_mul_rpow_le {a b : ℝ} (hab : a < b) (hb : 0 < b) (C E : ℝ)
    {D : ℝ} (hD : 0 < D) : ∀ᶠ t : ℝ in atTop, E+C*t^a ≤ D*t^b := by
  filter_upwards [eventually_mul_rpow_le_mul hab C (half_pos hD),
    eventually_mul_rpow_le_mul hb E (half_pos hD)] with t hc he
  rw [Real.rpow_zero, mul_one] at he
  linarith

lemma phi_le_self (N : ℕ) (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) : phi N κ x ≤ x := by
  have hY : 1 ≤ Y0 N κ x := by
    rw [Y0_eq]
    apply Real.one_le_exp
    exact mul_nonneg (coeff_nonneg N) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  exact div_le_self (by linarith) hY

lemma eventually_sqrt_le_phi (N : ℕ) (κ : ℝ) :
    ∀ᶠ x : ℝ in atTop, x ^ (1/2 : ℝ) ≤ phi N κ x := by
  filter_upwards [eventually_logY0_le N κ (by norm_num : (0 : ℝ)<1/2),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [phi_eq_exp N κ hx0, Real.rpow_def_of_pos hx0]
  exact Real.exp_le_exp.mpr (by linarith)

lemma dyadic_cover {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hd : ∀ j, f (j+1) ≤ 2*f j) {u : ℝ} (hu : f 0 < u) :
    ∃ j : ℕ, f j / 2 < u ∧ u ≤ f j := by
  classical
  have hex : ∃ j, u ≤ f j := (hf.eventually (eventually_ge_atTop u)).exists
  let j := Nat.find hex
  have hj : u ≤ f j := Nat.find_spec hex
  have hjpos : 0 < j := by
    by_contra h
    have he : j = 0 := by omega
    rw [he] at hj
    linarith
  have hm : ¬ u ≤ f (j-1) := Nat.find_min hex (by omega)
  have hh := hd (j-1)
  have he : j-1+1 = j := by omega
  rw [he] at hh
  exact ⟨j, by linarith [lt_of_not_ge hm], hj⟩

lemma eventually_transfer (N : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ u : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → x ≤ u^3 →
      8 * Y0 N κ x ≤ Real.exp (Real.log (u/2) ^ κ) := by
  have hd : (0 : ℝ) < (1/2 : ℝ)^κ := Real.rpow_pos_of_pos (by norm_num) _
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_add_mul_rpow_le (k_lt_self hκ) hκ
      (coeff N * (3 : ℝ)^k κ) (Real.log 8) hd),
    eventually_ge_atTop (4 : ℝ)] with u hu hu4 x hx1 hxu
  have hu0 : 0 < u := by linarith
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog2 : 2*Real.log 2 ≤ Real.log u := by
    calc
      2*Real.log 2 = Real.log ((2 : ℝ)^2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log u := Real.log_le_log (by norm_num) (by norm_num; exact hu4)
  have hhalf : (1/2 : ℝ)*Real.log u ≤ Real.log (u/2) := by
    rw [Real.log_div hu0.ne' (by norm_num)]
    linarith
  have hLx : Real.log x ≤ 3*Real.log u := by
    have hh := Real.log_le_log (by linarith : 0 < x) hxu
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hY : Real.log (Y0 N κ x) ≤ coeff N * (3 : ℝ)^k κ * Real.log u ^ k κ := by
    rw [log_Y0]
    have hh := Real.rpow_le_rpow (Real.log_nonneg hx1) hLx (k_pos hκ).le
    rw [Real.mul_rpow (by norm_num) hL] at hh
    exact le_trans (mul_le_mul_of_nonneg_left hh (coeff_nonneg N)) (by ring_nf; rfl)
  have hu' : Real.log 8 + Real.log (Y0 N κ x) ≤ Real.log (u/2)^κ := by
    calc
      Real.log 8 + Real.log (Y0 N κ x) ≤ Real.log 8 +
        (coeff N * (3 : ℝ)^k κ)*Real.log u^k κ := by linarith
      _ ≤ (1/2 : ℝ)^κ * Real.log u^κ := hu
      _ = ((1/2 : ℝ)*Real.log u)^κ := (Real.mul_rpow (by norm_num) hL).symm
      _ ≤ Real.log (u/2)^κ := Real.rpow_le_rpow (by positivity) hhalf hκ.le
  have hE := Real.exp_le_exp.mpr hu'
  simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ)<8),
    Real.exp_log (Y0_pos N κ x)] using hE

/-- Local explicit-function covering only; not the frozen Covering implication. -/
theorem coverBody_local : CoverBody := by
  intro N κ hκ x0
  obtain ⟨xs, hxs⟩ := eventually_atTop.mp (eventually_sqrt_le_phi N κ)
  obtain ⟨us, hus⟩ := eventually_atTop.mp (eventually_transfer N hκ)
  refine ⟨max 4 (max x0 (max xs us)), le_max_left _ _, ?_⟩
  intro u hu
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
  have hux0 : x0 ≤ u := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hu
  have huxs : xs ≤ u := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hu
  have huus : us ≤ u := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hu
  have hp : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hf := (phi_tendsto N κ).comp hp
  have hd : ∀ j : ℕ, phi N κ ((2 : ℝ)^(j+1)) ≤ 2*phi N κ ((2 : ℝ)^j) := by
    intro j
    rw [pow_succ, mul_comm ((2 : ℝ)^j)]
    exact phi_doubling N hκ.le (one_le_pow₀ (by norm_num))
  have hzero : phi N κ ((2 : ℝ)^0) < u := by
    have hh := phi_le_self N κ (by norm_num : (1 : ℝ) ≤ 1)
    norm_num only [pow_zero]
    linarith
  obtain ⟨j, hjlo, hjhi⟩ := dyadic_cover hf hd hzero
  simp only [Function.comp_apply] at hjlo hjhi
  have hx1 : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hux : u ≤ (2 : ℝ)^j := hjhi.trans (phi_le_self N κ hx1)
  have hs := hxs _ (huxs.trans hux)
  have hroot : ((2 : ℝ)^j) ^ (1/2 : ℝ) < 2*u := by linarith
  have hroot0 : 0 ≤ ((2 : ℝ)^j) ^ (1/2 : ℝ) := by positivity
  have hsq := pow_le_pow_left₀ hroot0 hroot.le 2
  have hsqeq : (((2 : ℝ)^j) ^ (1/2 : ℝ))^2 = (2 : ℝ)^j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsqeq] at hsq
  have hcube : (2 : ℝ)^j ≤ u^3 :=
    hsq.trans (ModuliAuxScaleCertificates.cube_above_square hu4)
  exact ⟨j, hux0.trans hux, hjlo, hjhi, hcube, hus u huus _ hx1 hcube⟩

/-- The exponent after the O(log H) scale count is no worse than -A. -/
lemma saving_exponent (A κ : ℝ) : k κ - A - 1 ≤ -A :=
  ModuliAuxScaleCertificates.saving (k_le_tenth κ)

/-- A fixed cutoff u0=4 cannot serve every x0: x0=65 is a control. -/
lemma small_cutoff_control : ¬ ∃ j : ℕ, (65 : ℝ) ≤ (2 : ℝ)^j ∧ (2 : ℝ)^j ≤ (4 : ℝ)^3 := by
  rintro ⟨j, hj, hj'⟩
  norm_num at hj'
  linarith

end ModuliAuxScale

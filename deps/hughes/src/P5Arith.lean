import CleanDefs

/-!
# Arithmetic facts for P5 (`Clean.BlockRed`, node n28)

* `tau_bounds` : `1/16 ≤ τ(z) ≤ 16` on the position set (`e_1 ∈ Zz`, `τ(e_1) = 1`);
* `phi_sub`, `phi_det_bounds` : `φ(z') - φ(z) = det(z,z')/(τ(z)τ(z'))`, `φ(z) = z_2/τ(z)`, so
 `|φ(z')-φ(z)| ≤ 256 |det|` and `|det| ≤ 256 |φ(z')-φ(z)|`;
* `floor_close`, `close_of_floor` : floors of reals at distance `< 1` differ by at most `1`, and reals
 whose floors differ by at most `1` are at distance `< 2`;
* `lineP_eq_of_dvd`, `dvd_of_lineP_eq` : for a prime `p`, `p ∣ det(z,z') ↔ [z]_p = [z']_p` (primitive
 vectors for `→`);
* `val_prime`, `val_injective`, `prodS_dvd` : sites carry distinct primes under `BandHyp`, so
 `∏_H val ∣ n` as soon as every `val q`, `q ∈ H`, divides `n`.
-/

namespace P5

open Reg Count

theorem tau_e1 (ρ : ℝ) : tau ρ e1 = 1 := by simp [tau, e1]

theorem tau_bounds {ρ : ℝ} (P : PositionSet ρ) (z : Vec) (hz : z ∈ P.points) :
    1 / 16 ≤ tau ρ z ∧ tau ρ z ≤ 16 := by
  have h := P.ratio_bounds e1 P.root_mem z hz
  rw [tau_e1, div_one] at h
  exact h

/-- `φ(z) = z_2 / τ(z)`. -/
noncomputable def phi (ρ : ℝ) (z : Vec) : ℝ := (z.2 : ℝ) / tau ρ z

theorem det_cast (z z' : Vec) : ((det z z' : ℤ) : ℝ) = (z.1 : ℝ) * z'.2 - (z.2 : ℝ) * z'.1 := by
  simp [det]

theorem phi_sub (ρ : ℝ) (z z' : Vec) (h : tau ρ z ≠ 0) (h' : tau ρ z' ≠ 0) :
    phi ρ z' - phi ρ z = (det z z' : ℝ) / (tau ρ z * tau ρ z') := by
  rw [det_cast, phi, phi, div_sub_div _ _ h' h, mul_comm (tau ρ z') (tau ρ z)]
  congr 1
  simp only [tau]
  ring

theorem phi_det_bounds {ρ : ℝ} (P : PositionSet ρ) {z z' : Vec} (hz : z ∈ P.points)
    (hz' : z' ∈ P.points) :
    |phi ρ z' - phi ρ z| ≤ 256 * |(det z z' : ℝ)| ∧
      |(det z z' : ℝ)| ≤ 256 * |phi ρ z' - phi ρ z| := by
  obtain ⟨a1, a2⟩ := tau_bounds P z hz
  obtain ⟨b1, b2⟩ := tau_bounds P z' hz'
  have ht : 0 < tau ρ z := by linarith
  have ht' : 0 < tau ρ z' := by linarith
  have hpos : 0 < tau ρ z * tau ρ z' := mul_pos ht ht'
  have hp1 : 1 / 256 ≤ tau ρ z * tau ρ z' := by nlinarith
  have hp2 : tau ρ z * tau ρ z' ≤ 256 := by nlinarith
  rw [phi_sub ρ z z' ht.ne' ht'.ne', abs_div, abs_of_pos hpos]
  have hd := abs_nonneg ((det z z' : ℤ) : ℝ)
  constructor
  · rw [div_le_iff₀ hpos]
    nlinarith
  · rw [← mul_div_assoc, le_div_iff₀ hpos]
    nlinarith

theorem floor_close {x y : ℝ} (h : |x - y| < 1) : ⌊x⌋ ≤ ⌊y⌋ + 1 ∧ ⌊y⌋ ≤ ⌊x⌋ + 1 := by
  have h1 := abs_lt.1 h
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have b1 := Int.floor_le y
  have b2 := Int.lt_floor_add_one y
  constructor
  · have : ⌊x⌋ < ⌊y⌋ + 2 := by
      have : ((⌊x⌋ : ℤ) : ℝ) < ((⌊y⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have : ⌊y⌋ < ⌊x⌋ + 2 := by
      have : ((⌊y⌋ : ℤ) : ℝ) < ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

theorem close_of_floor {x y : ℝ} (h1 : ⌊x⌋ ≤ ⌊y⌋ + 1) (h2 : ⌊y⌋ ≤ ⌊x⌋ + 1) : |x - y| < 2 := by
  have a1 := Int.floor_le x
  have a2 := Int.lt_floor_add_one x
  have b1 := Int.floor_le y
  have b2 := Int.lt_floor_add_one y
  have c1 : ((⌊x⌋ : ℤ) : ℝ) ≤ ((⌊y⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast h1
  have c2 : ((⌊y⌋ : ℤ) : ℝ) ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at c1 c2
  rw [abs_lt]
  constructor <;> linarith

theorem zmod_eq_zero_iff (p : ℕ) [NeZero p] (a : ℤ) : ((a : ZMod p) = 0) ↔ (p : ℤ) ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a p

theorem det_zmod (p : ℕ) (z z' : Vec) :
    (((det z z' : ℤ) : ZMod p)) = (z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p) := by
  simp [det]

/-- Same line at `p` gives `p ∣ det` (no primitivity needed). -/
theorem dvd_of_lineP_eq {p : ℕ} (hp : p.Prime) {z z' : Vec}
    (h : Dirty.lineP p z = Dirty.lineP p z') : (p : ℤ) ∣ det z z' := by
  have := Fact.mk hp
  rw [← zmod_eq_zero_iff, det_zmod]
  unfold Dirty.lineP at h
  by_cases hb : ((z.2 : ℤ) : ZMod p) = 0 <;> by_cases hb' : ((z'.2 : ℤ) : ZMod p) = 0
  · rw [hb, hb']
    ring
  · rw [if_pos hb, if_neg hb'] at h
    exact absurd h (by simp)
  · rw [if_neg hb, if_pos hb'] at h
    exact absurd h (by simp)
  · rw [if_neg hb, if_neg hb'] at h
    have h2 := Option.some.inj h
    field_simp at h2
    linear_combination h2

theorem not_both_zero {p : ℕ} (hp : p.Prime) {z : Vec} (hz : Primitive z)
    (h1 : ((z.1 : ℤ) : ZMod p) = 0) (h2 : ((z.2 : ℤ) : ZMod p) = 0) : False := by
  have := Fact.mk hp
  rw [zmod_eq_zero_iff] at h1 h2
  have h3 : (p : ℤ) ∣ ((Int.gcd z.1 z.2 : ℕ) : ℤ) := Int.dvd_coe_gcd h1 h2
  rw [hz] at h3
  have h4 : p ∣ 1 := by exact_mod_cast h3
  exact hp.ne_one (Nat.dvd_one.1 h4)

/-- `p ∣ det` gives the same line at `p`, for primitive vectors. -/
theorem lineP_eq_of_dvd {p : ℕ} (hp : p.Prime) {z z' : Vec} (hz : Primitive z) (hz' : Primitive z')
    (h : (p : ℤ) ∣ det z z') : Dirty.lineP p z = Dirty.lineP p z' := by
  have := Fact.mk hp
  rw [← zmod_eq_zero_iff, det_zmod] at h
  unfold Dirty.lineP
  by_cases hb : ((z.2 : ℤ) : ZMod p) = 0 <;> by_cases hb' : ((z'.2 : ℤ) : ZMod p) = 0
  · rw [if_pos hb, if_pos hb']
  · exfalso
    rw [hb] at h
    have : ((z.1 : ℤ) : ZMod p) = 0 := by
      have h' : ((z.1 : ℤ) : ZMod p) * ((z'.2 : ℤ) : ZMod p) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' hb'
    exact not_both_zero hp hz this hb
  · exfalso
    rw [hb'] at h
    have : ((z'.1 : ℤ) : ZMod p) = 0 := by
      have h' : ((z.2 : ℤ) : ZMod p) * ((z'.1 : ℤ) : ZMod p) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hb
      · exact h''
    exact not_both_zero hp hz' this hb'
  · rw [if_neg hb, if_neg hb']
    congr 1
    field_simp
    linear_combination h

theorem val_prime {X : Dirty.Data} (q : (Dirty.setup X).S) : (Dirty.val (X := X) q).Prime := by
  have h := q.2.2
  simp only [Dirty.P, Finset.mem_filter] at h
  exact h.2

theorem val_injective (X : Dirty.Data) (hB : Dirty.BandHyp X) :
    Function.Injective (fun q : (Dirty.setup X).S => Dirty.val (X := X) q) := by
  intro q q' h
  obtain ⟨i, p, hp⟩ := q
  obtain ⟨i', p', hp'⟩ := q'
  simp only [Dirty.val] at h
  subst h
  have hi : i = i' := by
    by_contra hne
    simp only [Dirty.P, Finset.mem_filter] at hp hp'
    exact Finset.disjoint_left.1 (hB.2 i i' hne) hp.1 hp'.1
  subst hi
  rfl

theorem prodS_pos (X : Dirty.Data) (A : Finset (Dirty.setup X).S) : 0 < Clean.prodS X A := by
  unfold Clean.prodS
  exact Finset.prod_pos (fun q _ => (val_prime q).pos)

/-- Squarefree divisibility: distinct primes. -/
theorem prodS_dvd (X : Dirty.Data) (hB : Dirty.BandHyp X) (H : Finset (Dirty.setup X).S) (n : ℤ)
    (h : ∀ q ∈ H, ((Dirty.val (X := X) q : ℕ) : ℤ) ∣ n) : ((Clean.prodS X H : ℕ) : ℤ) ∣ n := by
  have e : ((Clean.prodS X H : ℕ) : ℤ) = ∏ q ∈ H, ((Dirty.val (X := X) q : ℕ) : ℤ) :=
    Nat.cast_prod (fun q => Dirty.val (X := X) q) H
  rw [e]
  apply Finset.prod_dvd_of_coprime
  · intro q _ q' _ hne
    have hp := val_prime q
    have hp' := val_prime q'
    have hne' : Dirty.val (X := X) q ≠ Dirty.val (X := X) q' := fun h => hne (val_injective X hB h)
    show IsCoprime ((Dirty.val (X := X) q : ℕ) : ℤ) ((Dirty.val (X := X) q' : ℕ) : ℤ)
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes hp hp').2 hne'
  · exact h

end P5

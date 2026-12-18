import Mathlib
import HeadPlan602

/-!
# Tau1 (the paper line 887) through the gate: `EngineHeadPlan.Tau1`.

Route (fresh namespace `Tau1P630`; ideas of n73 and of the gated Tau2 proof n41):
* `pick_spec`/`key`/`sq_le`: for `n ≥ 1`, a pair `(d1, d2)` of divisors gives the four-factorization
 `n = g * (d1/g) * (d2/g) * (n / lcm d1 d2)`, `g = gcd d1 d2`; deleting a factor `u` with
 `n ≤ u^4` (one exists: else the product of the first three is `< n^3`) leaves a triple whose
 product `d` divides `n` and has `d^4 ≤ n^3`. With the deleted position this is injective, so
 `τ(n)^2 ≤ 4 #{triples in [1,D]^3, product ≤ D, product ∣ n}` when `t^4 ≤ n^3 → t ≤ D`.
* `count_le`: `#{h ∈ [1,H] : d ∣ l h - ν} ≤ H / d + 1` when `gcd(l, ν) = 1` (all solutions are
 congruent mod `d`, since a solution forces `gcd(d, l) = 1`).
* `main_sum`: swap the sums; `small_sum`, `cube_eq`: `∑ (H/d + 1) ≤ (H + D) H_D^3`.
* `main`: `D = ⌊X^{3/4}⌋₊`, `X = lH + |ν|`, `H_D ≤ 1 + log D ≤ 1 + log X`.
-/

open Finset

namespace Tau1P630

/-- Product of a triple. -/
def tp (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2

/-- Triples in `[1,D]^3` with product at most `D`. -/
def small (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D)).filter (fun t => tp t ≤ D)

/-- Delete one of the four factors `g, a, b, c` of `n`: the first one whose fourth power is
at least `n`, recording its position. -/
def pick (n g a b c : ℕ) : ℕ × (ℕ × ℕ × ℕ) :=
  if n ≤ g ^ 4 then (0, (a, b, c))
  else if n ≤ a ^ 4 then (1, (g, b, c))
  else if n ≤ b ^ 4 then (2, (g, a, c))
  else (3, (g, a, b))

/-- The deletion map on a pair of divisors of `n`. -/
def delMap (n : ℕ) (p : ℕ × ℕ) : ℕ × (ℕ × ℕ × ℕ) :=
  pick n (Nat.gcd p.1 p.2) (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) (n / Nat.lcm p.1 p.2)

/-- A left inverse of `delMap n` on pairs of divisors of `n`. -/
def delInv (n : ℕ) (q : ℕ × (ℕ × ℕ × ℕ)) : ℕ × ℕ :=
  if q.1 = 0 then (n / tp q.2 * q.2.1, n / tp q.2 * q.2.2.1)
  else if q.1 = 1 then (q.2.1 * (n / tp q.2), q.2.1 * q.2.2.1)
  else if q.1 = 2 then (q.2.1 * q.2.2.1, q.2.1 * (n / tp q.2))
  else (q.2.1 * q.2.2.1, q.2.1 * q.2.2.2)

/-- If `t * u = n > 0` and `n ≤ u^4`, then `t^4 ≤ n^3`. -/
theorem pow4_of_big {n t u : ℕ} (hn : 0 < n) (htu : t * u = n) (hu : n ≤ u ^ 4) :
    t ^ 4 ≤ n ^ 3 := by
  have h1 : t ^ 4 * n ≤ t ^ 4 * u ^ 4 := Nat.mul_le_mul_left _ hu
  have h2 : t ^ 4 * u ^ 4 = n ^ 3 * n := by
    rw [← mul_pow, htu]; ring
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 hn

/-- The deletion on four positive factors of `n`. -/
theorem pick_spec (n g a b c : ℕ) (hn : 0 < n) (hprod : g * a * b * c = n) :
    delInv n (pick n g a b c) = (g * a, g * b) ∧ (pick n g a b c).1 < 4 ∧
      0 < (pick n g a b c).2.1 ∧ 0 < (pick n g a b c).2.2.1 ∧ 0 < (pick n g a b c).2.2.2 ∧
      tp (pick n g a b c).2 ∣ n ∧ tp (pick n g a b c).2 ^ 4 ≤ n ^ 3 := by
  have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  unfold pick
  split_ifs with H0 H1 H2
  · -- delete `g`
    have hdiv : n / (a * b * c) = g :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_, by norm_num, ha, hb, hc, ?_, ?_⟩
    · simp [delInv, tp, hdiv]
    · exact Dvd.intro_left g (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H0
  · -- delete `a`
    have hdiv : n / (g * b * c) = a :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_, by norm_num, hg, hb, hc, ?_, ?_⟩
    · simp [delInv, tp, hdiv]
    · exact Dvd.intro_left a (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H1
  · -- delete `b`
    have hdiv : n / (g * a * c) = b :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_, by norm_num, hg, ha, hc, ?_, ?_⟩
    · simp [delInv, tp, hdiv]
    · exact Dvd.intro_left b (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H2
  · -- delete `c`: here `g^4, a^4, b^4 < n`
    refine ⟨?_, by norm_num, hg, ha, hb, ?_, ?_⟩
    · simp [delInv]
    · exact Dvd.intro c (by simp only [tp]; exact hprod)
    · simp only [tp]
      have H0' : g ^ 4 < n := not_le.mp H0
      have H1' : a ^ 4 < n := not_le.mp H1
      have H2' : b ^ 4 < n := not_le.mp H2
      calc (g * a * b) ^ 4 = g ^ 4 * a ^ 4 * b ^ 4 := by ring
        _ ≤ n * n * n := Nat.mul_le_mul (Nat.mul_le_mul H0'.le H1'.le) H2'.le
        _ = n ^ 3 := by ring

/-- The four factors attached to a pair of divisors. -/
theorem key (n : ℕ) (hn : 0 < n) (d1 d2 : ℕ) (h1 : d1 ∣ n) (h2 : d2 ∣ n) :
    ∃ g a b c : ℕ, delMap n (d1, d2) = pick n g a b c ∧ g * a = d1 ∧ g * b = d2 ∧
      g * a * b * c = n := by
  have hd1 : 0 < d1 := Nat.pos_of_dvd_of_pos h1 hn
  have hgpos : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1
  have hga : Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2) = d1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 d2)
  have hgb : Nat.gcd d1 d2 * (d2 / Nat.gcd d1 d2) = d2 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d1 d2)
  have hlcm : Nat.lcm d1 d2 =
      Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2) * (d2 / Nat.gcd d1 d2) := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    rw [Nat.gcd_mul_lcm]
    calc d1 * d2 = (Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2)) *
          (Nat.gcd d1 d2 * (d2 / Nat.gcd d1 d2)) := by rw [hga, hgb]
      _ = Nat.gcd d1 d2 * (Nat.gcd d1 d2 * (d1 / Nat.gcd d1 d2) * (d2 / Nat.gcd d1 d2)) := by
          ring
  refine ⟨Nat.gcd d1 d2, d1 / Nat.gcd d1 d2, d2 / Nat.gcd d1 d2, n / Nat.lcm d1 d2, rfl, hga,
    hgb, ?_⟩
  rw [← hlcm]
  exact Nat.mul_div_cancel' (Nat.lcm_dvd h1 h2)

/-- Each factor of a product of three positive naturals is at most the product. -/
theorem comp_le {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ≤ x * y * z ∧ y ≤ x * y * z ∧ z ≤ x * y * z := by
  refine ⟨?_, ?_, ?_⟩
  · calc x = x * 1 * 1 := by ring
      _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hy) hz
  · calc y = 1 * y * 1 := by ring
      _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hx le_rfl) hz
  · calc z = 1 * 1 * z := by ring
      _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul hx hy) le_rfl

/-- `τ(n)^2 ≤ 4 #{t ∈ small D : tp t ∣ n}` for `n ≥ 1`, when every `t` with `t^4 ≤ n^3` is `≤ D`. -/
theorem sq_le (n D : ℕ) (hn : 0 < n) (hD : ∀ t : ℕ, t ^ 4 ≤ n ^ 3 → t ≤ D) :
    (n.divisors.card) ^ 2 ≤ 4 * ((small D).filter (fun t => tp t ∣ n)).card := by
  have hspec : ∀ p ∈ n.divisors ×ˢ n.divisors, delInv n (delMap n p) = p ∧
      delMap n p ∈ range 4 ×ˢ (small D).filter (fun t => tp t ∣ n) := by
    rintro ⟨d1, d2⟩ hp
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    obtain ⟨g, a, b, c, hdm, hga, hgb, hprod⟩ := key n hn d1 d2 hp.1.1 hp.2.1
    obtain ⟨hinv, hlt, hp1, hp2, hp3, hdvd, hpow⟩ := pick_spec n g a b c hn hprod
    rw [hdm]
    refine ⟨by rw [hinv, hga, hgb], ?_⟩
    have htpD : tp (pick n g a b c).2 ≤ D := hD _ hpow
    have hcl := comp_le hp1 hp2 hp3
    simp only [tp] at htpD
    rw [mem_product, mem_range, mem_filter]
    refine ⟨hlt, ?_, hdvd⟩
    unfold small
    rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc]
    exact ⟨⟨⟨hp1, hcl.1.trans htpD⟩, ⟨hp2, hcl.2.1.trans htpD⟩, ⟨hp3, hcl.2.2.trans htpD⟩⟩,
      htpD⟩
  have hinj : Set.InjOn (delMap n) ↑(n.divisors ×ˢ n.divisors) := by
    intro p hp q hq hpq
    rw [← (hspec p hp).1, ← (hspec q hq).1, hpq]
  have hmaps : Set.MapsTo (delMap n) ↑(n.divisors ×ˢ n.divisors)
      ↑(range 4 ×ˢ (small D).filter (fun t => tp t ∣ n)) :=
    fun p hp => (hspec p hp).2
  calc (n.divisors.card) ^ 2 = (n.divisors ×ˢ n.divisors).card := by rw [card_product, sq]
    _ ≤ (range 4 ×ˢ (small D).filter (fun t => tp t ∣ n)).card :=
        card_le_card_of_injOn _ hmaps hinj
    _ = 4 * ((small D).filter (fun t => tp t ∣ n)).card := by rw [card_product, card_range]

/-- `#{h ∈ [1,H] : d ∣ l h - ν} ≤ H / d + 1` when `gcd(l, ν) = 1`. -/
theorem count_le (l : ℕ) (ν : ℤ) (hcop : Int.gcd (l : ℤ) ν = 1) (H d : ℕ) :
    ((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card ≤ H / d + 1 := by
  have hc : IsCoprime (l : ℤ) ν := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hmod : ∀ h ∈ (Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν),
      ∀ h' ∈ (Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν), h % d = h' % d := by
    intro h hh h' hh'
    rw [mem_filter] at hh hh'
    obtain ⟨k, hk⟩ := hh.2
    obtain ⟨u, v, huv⟩ := hc
    have hdl : IsCoprime (d : ℤ) (l : ℤ) := ⟨-v * k, u + v * h, by linear_combination huv + v * hk⟩
    have h3 : (d : ℤ) ∣ (l : ℤ) * ((h' : ℤ) - (h : ℤ)) := by
      have := dvd_sub hh'.2 hh.2
      convert this using 1
      ring
    exact Nat.modEq_iff_dvd.mpr (hdl.dvd_of_dvd_mul_left h3)
  have hinj : Set.InjOn (fun h : ℕ => h / d)
      ↑((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)) := by
    intro h hh h' hh' heq
    have hm := hmod h hh h' hh'
    have heq' : h / d = h' / d := heq
    rw [← Nat.div_add_mod h d, ← Nat.div_add_mod h' d, heq', hm]
  have hmaps : Set.MapsTo (fun h : ℕ => h / d)
      ↑((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)) ↑(range (H / d + 1)) := by
    intro h hh
    have hh' : h ∈ (Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν) := hh
    rw [mem_filter, mem_Icc] at hh'
    show h / d ∈ range (H / d + 1)
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hh'.1.2)
  calc ((Icc 1 H).filter (fun h : ℕ => (d : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card
      ≤ (range (H / d + 1)).card := card_le_card_of_injOn _ hmaps hinj
    _ = H / d + 1 := card_range _

/-- The sum of `τ(lh - ν)^2` over `h ≤ H` against the sum over small triples. -/
theorem main_sum (l H : ℕ) (ν : ℤ) (hcop : Int.gcd (l : ℤ) ν = 1) (D : ℕ)
    (hD : ∀ h ∈ Icc 1 H, ∀ t : ℕ, t ^ 4 ≤ ((l : ℤ) * (h : ℤ) - ν).toNat ^ 3 → t ≤ D) :
    ∑ h ∈ Icc 1 H, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2 ≤
      4 * ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1) := by
  have step1 : ∀ h ∈ Icc 1 H,
      ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2 ≤
        4 * (((small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
    intro h hh
    by_cases hz : 0 < (l : ℤ) * (h : ℤ) - ν
    · have hn : 0 < ((l : ℤ) * (h : ℤ) - ν).toNat := by omega
      have h1 := sq_le _ D hn (hD h hh)
      have hfilt : (small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν) =
          (small D).filter (fun t => tp t ∣ ((l : ℤ) * (h : ℤ) - ν).toNat) := by
        apply filter_congr
        intro t _
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hz.le]
        exact ⟨fun h2 => h2.2, fun h2 => ⟨hz, h2⟩⟩
      rw [hfilt]
      exact_mod_cast h1
    · have h0 : ((l : ℤ) * (h : ℤ) - ν).toNat = 0 := by omega
      rw [h0, Nat.divisors_zero, card_empty]
      simp
  have step2 : ∑ h ∈ Icc 1 H, (((small D).filter (fun t =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) =
      ∑ t ∈ small D, (((Icc 1 H).filter (fun h : ℕ =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
    simp only [card_filter]
    push_cast
    exact Finset.sum_comm
  have step3 : ∀ t ∈ small D, (((Icc 1 H).filter (fun h : ℕ =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) ≤
      (H : ℝ) / (tp t : ℝ) + 1 := by
    intro t _
    have h1 : ((Icc 1 H).filter (fun h : ℕ =>
        0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card ≤
        ((Icc 1 H).filter (fun h : ℕ => (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card := by
      apply card_le_card
      intro h
      rw [mem_filter, mem_filter]
      exact fun hh => ⟨hh.1, hh.2.2⟩
    have h2 := count_le l ν hcop H (tp t)
    calc (((Icc 1 H).filter (fun h : ℕ =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ)
        ≤ ((H / tp t + 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      _ = ((H / tp t : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (H : ℝ) / (tp t : ℝ) + 1 := by gcongr; exact Nat.cast_div_le
  calc ∑ h ∈ Icc 1 H, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2
      ≤ ∑ h ∈ Icc 1 H, 4 * (((small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) :=
        sum_le_sum step1
    _ = 4 * ∑ h ∈ Icc 1 H, (((small D).filter (fun t =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
        rw [mul_sum]
    _ = 4 * ∑ t ∈ small D, (((Icc 1 H).filter (fun h : ℕ =>
          0 < (l : ℤ) * (h : ℤ) - ν ∧ (tp t : ℤ) ∣ (l : ℤ) * (h : ℤ) - ν)).card : ℝ) := by
        rw [step2]
    _ ≤ 4 * ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum step3) (by norm_num)

/-- `∑_{t ∈ [1,D]^3} 1/(t1 t2 t3) = H_D^3`. -/
theorem cube_eq (D : ℕ) :
    ((harmonic D : ℚ) : ℝ) ^ 3 =
      ∑ t ∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D), (1 : ℝ) / (tp t : ℝ) := by
  have hH : ((harmonic D : ℚ) : ℝ) = ∑ i ∈ Icc 1 D, (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hH, Finset.sum_product, pow_three, Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [tp]
  push_cast
  ring

/-- `∑_{t ∈ small D} (H / tp t + 1) ≤ (H + D) H_D^3`. -/
theorem small_sum (H D : ℕ) :
    ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1) ≤ ((H : ℝ) + D) * ((harmonic D : ℚ) : ℝ) ^ 3 := by
  have h1 : ∀ t ∈ small D,
      (H : ℝ) / (tp t : ℝ) + 1 ≤ ((H : ℝ) + D) * ((1 : ℝ) / (tp t : ℝ)) := by
    intro t ht
    have hmem := ht
    unfold small at hmem
    rw [mem_filter, mem_product, mem_product, mem_Icc, mem_Icc, mem_Icc] at hmem
    have htp : 0 < tp t := by
      unfold tp
      have := hmem.1.1.1; have := hmem.1.2.1.1; have := hmem.1.2.2.1
      positivity
    have hpos : (0 : ℝ) < (tp t : ℝ) := by exact_mod_cast htp
    have hle : (tp t : ℝ) ≤ D := by exact_mod_cast hmem.2
    have h1D : (1 : ℝ) ≤ (D : ℝ) / (tp t : ℝ) := by rw [le_div_iff₀ hpos]; linarith
    calc (H : ℝ) / (tp t : ℝ) + 1 ≤ (H : ℝ) / (tp t : ℝ) + (D : ℝ) / (tp t : ℝ) := by linarith
      _ = ((H : ℝ) + D) * ((1 : ℝ) / (tp t : ℝ)) := by rw [mul_one_div, add_div]
  calc ∑ t ∈ small D, ((H : ℝ) / (tp t : ℝ) + 1)
      ≤ ∑ t ∈ small D, ((H : ℝ) + D) * ((1 : ℝ) / (tp t : ℝ)) := sum_le_sum h1
    _ = ((H : ℝ) + D) * ∑ t ∈ small D, (1 : ℝ) / (tp t : ℝ) := by rw [mul_sum]
    _ ≤ ((H : ℝ) + D) * ∑ t ∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D), (1 : ℝ) / (tp t : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => by positivity))
          (by positivity)
    _ = ((H : ℝ) + D) * ((harmonic D : ℚ) : ℝ) ^ 3 := by rw [cube_eq]

/-- The frozen statement `EngineHeadPlan.Tau1`. -/
theorem main : EngineHeadPlan.Tau1 := by
  intro l Hh ν _hl hcop
  have hX : (l : ℝ) * (Hh : ℝ) + |(ν : ℝ)| = ((l * Hh + ν.natAbs : ℕ) : ℝ) := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hX]
  set Xn : ℕ := l * Hh + ν.natAbs with hXn
  set D : ℕ := ⌊(Xn : ℝ) ^ (3 / 4 : ℝ)⌋₊ with hDdef
  have hXnn : (0 : ℝ) ≤ (Xn : ℝ) := Nat.cast_nonneg _
  have hpow : ((Xn : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (Xn : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXnn, ← Real.rpow_natCast]
    norm_num
  have hDprop : ∀ t : ℕ, t ^ 4 ≤ Xn ^ 3 → t ≤ D := by
    intro t ht
    apply Nat.le_floor
    by_contra hlt
    have h1 : ((Xn : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (t : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ (not_le.mp hlt) (Real.rpow_nonneg hXnn _) (by norm_num)
    rw [hpow] at h1
    have h2 : ((Xn ^ 3 : ℕ) : ℝ) < ((t ^ 4 : ℕ) : ℝ) := by push_cast; exact h1
    have h3 := Nat.cast_lt.mp h2
    omega
  have hnX : ∀ h ∈ Icc 1 Hh, ((l : ℤ) * (h : ℤ) - ν).toNat ≤ Xn := by
    intro h hh
    rw [mem_Icc] at hh
    have : (l : ℤ) * h ≤ (l : ℤ) * Hh := by exact_mod_cast Nat.mul_le_mul_left l hh.2
    omega
  have hD : ∀ h ∈ Icc 1 Hh, ∀ t : ℕ, t ^ 4 ≤ ((l : ℤ) * (h : ℤ) - ν).toNat ^ 3 → t ≤ D :=
    fun h hh t ht => hDprop t (ht.trans (Nat.pow_le_pow_left (hnX h hh) 3))
  have hDX : (D : ℝ) ≤ (Xn : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hXnn _)
  have hharm0 : (0 : ℝ) ≤ ((harmonic D : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hlogX : 0 ≤ Real.log (Xn : ℝ) := Real.log_natCast_nonneg _
  have hharm : ((harmonic D : ℚ) : ℝ) ≤ 1 + Real.log (Xn : ℝ) := by
    calc ((harmonic D : ℚ) : ℝ) ≤ 1 + Real.log D := harmonic_le_one_add_log D
      _ ≤ 1 + Real.log (Xn : ℝ) := by
        rcases Nat.eq_zero_or_pos D with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
        · have hXn1 : 1 ≤ Xn := by
            by_contra h0
            have hX0 : Xn = 0 := by omega
            rw [hX0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hDX
            have : (1 : ℝ) ≤ D := by exact_mod_cast hpos
            linarith
          have hle : (Xn : ℝ) ^ (3 / 4 : ℝ) ≤ (Xn : ℝ) := by
            calc (Xn : ℝ) ^ (3 / 4 : ℝ) ≤ (Xn : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hXn1) (by norm_num)
              _ = Xn := Real.rpow_one _
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos
          have := Real.log_le_log hDpos (hDX.trans hle)
          linarith
  have hlogX1 : (0 : ℝ) ≤ 1 + Real.log (Xn : ℝ) := by linarith
  calc ∑ h ∈ Icc 1 Hh, ((Nat.divisors ((l : ℤ) * (h : ℤ) - ν).toNat).card : ℝ) ^ 2
      ≤ 4 * ∑ t ∈ small D, ((Hh : ℝ) / (tp t : ℝ) + 1) := main_sum l Hh ν hcop D hD
    _ ≤ 4 * (((Hh : ℝ) + D) * ((harmonic D : ℚ) : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (small_sum Hh D) (by norm_num)
    _ ≤ 4 * (((Hh : ℝ) + (Xn : ℝ) ^ (3 / 4 : ℝ)) * (1 + Real.log (Xn : ℝ)) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul (by linarith) (pow_le_pow_left₀ hharm0 hharm 3) (by positivity)
        have := Real.rpow_nonneg hXnn (3 / 4 : ℝ)
        positivity
    _ = 4 * ((Hh : ℝ) + (Xn : ℝ) ^ (3 / 4 : ℝ)) * (1 + Real.log (Xn : ℝ)) ^ 3 := by ring

end Tau1P630

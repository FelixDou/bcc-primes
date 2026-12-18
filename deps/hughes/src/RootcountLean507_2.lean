import RootcountLean507_1
import RootcountK
import RCTotientRatio
import RCPointwiseK
import RCCRTReduction
import RCGcdBounds
import RootcountDefs
import RCFullRuBounds
import RCDFTBoxIdentity
import RCIntervalDFTBound
import RCHarmonicGCD
open scoped BigOperators

section CopiedTmCount425
namespace Rootcount
open Finset
noncomputable def mults425 (m d : ℕ) [NeZero m] : Finset (ZMod m) := by
  classical
  exact univ.filter (fun a => d ∣ a.val)

theorem card_mults425 (m d : ℕ) [NeZero m] (hd : d ∣ m) :
    (mults425 m d).card ≤ m / d := by
  classical
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne m))
  let f : {a : ZMod m // a ∈ mults425 m d} → Fin (m/d) := fun a =>
    ⟨a.1.val/d, (Nat.div_lt_iff_lt_mul hp).2 (by
      rw [Nat.div_mul_cancel hd]
      exact ZMod.val_lt a.1)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply ZMod.val_injective m
    have ha : d ∣ a.1.val := (mem_filter.mp a.2).2
    have hb : d ∣ b.1.val := (mem_filter.mp b.2).2
    have h := congrArg Fin.val hab
    dsimp [f] at h
    calc
      a.1.val = a.1.val/d*d := (Nat.div_mul_cancel ha).symm
      _ = b.1.val/d*d := by rw [h]
      _ = b.1.val := Nat.div_mul_cancel hb
  simpa using Fintype.card_le_of_injective f hf

theorem quotient_prod425 (a b c m : ℕ) (hm : 0 < m) (he : a*b*c=m) :
    (m/a)*(m/b)*(m/c) = m^2 := by
  have hp : 0 < a*b*c := by omega
  have hab : 0 < a*b := pos_of_mul_pos_left hp (Nat.zero_le _)
  have hc : 0 < c := pos_of_mul_pos_right hp (Nat.zero_le _)
  have ha : 0 < a := pos_of_mul_pos_left hab (Nat.zero_le _)
  have hb : 0 < b := pos_of_mul_pos_right hab (Nat.zero_le _)
  have h1 : m/a = b*c := by rw [← he, mul_assoc, Nat.mul_div_cancel_left _ ha]
  have h2 : m/b = a*c := by rw [← he, mul_right_comm, Nat.mul_div_cancel _ hb]
  have h3 : m/c = a*b := by rw [← he, Nat.mul_div_cancel _ hc]
  rw [h1, h2, h3, ← he]
  ring

theorem zero_triple_bound425 (m : ℕ) [NeZero m] :
    Nat.card (Ztriple m) ≤ m^2 * tau3 m := by
  classical
  let s : Finset (ZMod m × ZMod m × ZMod m) := univ.filter (fun q => q.1*q.2.1*q.2.2=0)
  let ds := m.divisors.sigma (fun d => (m/d).divisors)
  let box : (Σ _ : ℕ, ℕ) → Finset (ZMod m × ZMod m × ZMod m) := fun d =>
    (mults425 m d.1) ×ˢ ((mults425 m d.2) ×ˢ (mults425 m ((m/d.1)/d.2)))
  have hcover : s ⊆ ds.biUnion box := by
    intro q hq
    have hz : q.1*q.2.1*q.2.2=0 := (mem_filter.mp hq).2
    have hdiv : m ∣ q.1.val*q.2.1.val*q.2.2.val := by
      apply (ZMod.natCast_eq_zero_iff _ m).mp
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hz
    obtain ⟨ab,c,hab,hc,he⟩ := Nat.dvd_mul.mp hdiv
    obtain ⟨a,b,ha,hb,heab⟩ := Nat.dvd_mul.mp hab
    have he' : a*b*c=m := by rw [heab,he]
    have hp : 0 < a*b*c := he'.symm ▸ Nat.pos_of_ne_zero (NeZero.ne m)
    have hab0 : 0 < a*b := pos_of_mul_pos_left hp (Nat.zero_le _)
    have hc0 : 0 < c := pos_of_mul_pos_right hp (Nat.zero_le _)
    have ha0 : 0 < a := pos_of_mul_pos_left hab0 (Nat.zero_le _)
    have hb0 : 0 < b := pos_of_mul_pos_right hab0 (Nat.zero_le _)
    have hma : m/a=b*c := by rw [← he', mul_assoc, Nat.mul_div_cancel_left _ ha0]
    have hmab : (m/a)/b=c := by rw [hma, Nat.mul_div_cancel_left _ hb0]
    apply mem_biUnion.mpr
    refine ⟨⟨a,b⟩, ?_, ?_⟩
    · apply mem_sigma.mpr
      constructor
      · apply Nat.mem_divisors.mpr
        exact ⟨⟨b*c, by simpa only [mul_assoc] using he'.symm⟩, NeZero.ne m⟩
      · apply Nat.mem_divisors.mpr
        rw [hma]
        exact ⟨dvd_mul_right b c, by positivity⟩
    · simp only [box, mem_product, mults425, mem_filter, mem_univ, true_and]
      exact ⟨ha, hb, hmab.symm ▸ hc⟩
  have hbox : ∀ d ∈ ds, (box d).card ≤ m^2 := by
    intro d hd
    have hd1 : d.1 ∣ m := (Nat.mem_divisors.mp (mem_sigma.mp hd).1).1
    have hd2 : d.2 ∣ m/d.1 := (Nat.mem_divisors.mp (mem_sigma.mp hd).2).1
    have he : d.1*d.2*((m/d.1)/d.2) = m := by
      rw [mul_assoc, Nat.mul_div_cancel' hd2, Nat.mul_div_cancel' hd1]
    have hd2m : d.2 ∣ m := dvd_trans hd2 (Nat.div_dvd_of_dvd hd1)
    have hd3m : ((m/d.1)/d.2) ∣ m := by
      exact ⟨d.1*d.2, by simpa only [mul_comm] using he.symm⟩
    calc
      (box d).card = (mults425 m d.1).card *
          ((mults425 m d.2).card * (mults425 m ((m/d.1)/d.2)).card) := by
        simp only [box, card_product]
      _ ≤ (m/d.1)*((m/d.2)*(m/((m/d.1)/d.2))) :=
        Nat.mul_le_mul (card_mults425 m d.1 hd1)
          (Nat.mul_le_mul (card_mults425 m d.2 hd2m) (card_mults425 m _ hd3m))
      _ = m^2 := by
        rw [← mul_assoc]
        exact quotient_prod425 _ _ _ m (Nat.pos_of_ne_zero (NeZero.ne m)) he
  have hcard : Nat.card (Ztriple m) = s.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  calc
    Nat.card (Ztriple m) = s.card := hcard
    _ ≤ (ds.biUnion box).card := card_le_card hcover
    _ ≤ ∑ d ∈ ds, (box d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ ds, m^2 := sum_le_sum hbox
    _ = m^2 * tau3 m := by simp [ds, card_sigma, tau3, Nat.mul_comm]
end Rootcount

end CopiedTmCount425

section CopiedTmProof425
namespace Rootcount
theorem tmBound425 : TmBound := by
  intro m hm
  let : NeZero m := ⟨by omega⟩
  calc
    Tm m ≤ 2 * Nat.card (Ztriple m) := tm_le_twice425 m
    _ ≤ 2 * (m^2 * tau3 m) := Nat.mul_le_mul_left 2 (zero_triple_bound425 m)
    _ = 2 * m^2 * tau3 m := by ring
end Rootcount

end CopiedTmProof425

section CopiedKRoot428

/-!
Target K (node n14) from the frozen statements of n15 (Orthogonality),
n16 (UnitInvariance) and n17 (TmBound), in that order.

Put G = Int.gcd h k, g = Nat.gcd G m, m' = m / g (so g * m' = m, m' ≥ 1).
Lift every unit t of ZMod m' to a unit L t of ZMod m (ZMod.unitsMap_surjective).
The orbit map t ↦ (h·L t, k·(L t)⁻¹) into ZMod m × ZMod m is injective
(`orbit_dvd428`: equal images force m' ∣ (L t' - L t)), and Kl is constant on it
(n16 plus `kl_congr428`). Summing the nonnegative function ‖Kl‖⁴ over the
image and over all pairs gives φ(m')‖Kl m h k‖⁴ ≤ m² Tm m (n15) ≤ 2 m⁴ τ₃(m) (n17).
-/

namespace Rootcount

/-- `Kl m a b` depends on `a`, `b` only through their residues mod `m`. -/
lemma kl_congr428 (m : ℕ) [NeZero m] {a a' b b' : ℤ}
    (ha : (a : ZMod m) = (a' : ZMod m)) (hb : (b : ZMod m) = (b' : ZMod m)) :
    Kl m a b = Kl m a' b' := by
  unfold Kl
  rw [ha, hb]

/-- Casting the canonical representative back to `ZMod m` gives the residue. -/
lemma cast_val428 (m : ℕ) [NeZero m] (x : ZMod m) :
    (((x.val : ℕ) : ℤ) : ZMod m) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Orbit injectivity: if `h s = h s'` and `k s⁻¹ = k s'⁻¹` in `ZMod m`, then
`m / gcd(gcd(h,k), m)` divides the difference of the canonical representatives. -/
lemma orbit_dvd428 (m : ℕ) [NeZero m] (h k : ℤ) (s s' : (ZMod m)ˣ)
    (h1 : (h : ZMod m) * (s : ZMod m) = (h : ZMod m) * (s' : ZMod m))
    (h2 : (k : ZMod m) * ((s⁻¹ : (ZMod m)ˣ) : ZMod m) =
      (k : ZMod m) * ((s'⁻¹ : (ZMod m)ˣ) : ZMod m)) :
    ((m / Nat.gcd (Int.gcd h k) m : ℕ) : ℤ) ∣
      (((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ) := by
  have hs : ((s⁻¹ : (ZMod m)ˣ) : ZMod m) * (s : ZMod m) = 1 := Units.inv_mul s
  have hs' : ((s'⁻¹ : (ZMod m)ˣ) : ZMod m) * (s' : ZMod m) = 1 := Units.inv_mul s'
  have hk0 : (k : ZMod m) * ((s' : ZMod m) - (s : ZMod m)) = 0 := by
    linear_combination ((s : ZMod m) * (s' : ZMod m)) * h2 - ((k : ZMod m) * (s' : ZMod m)) * hs
      + ((k : ZMod m) * (s : ZMod m)) * hs'
  have hh0 : (h : ZMod m) * ((s' : ZMod m) - (s : ZMod m)) = 0 := by
    rw [mul_sub, h1, sub_self]
  have hDcast : (((((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ) : ℤ) : ZMod m) =
      (s' : ZMod m) - (s : ZMod m) := by
    rw [Int.cast_sub, cast_val428, cast_val428]
  have dh : (m : ℤ) ∣ h * ((((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, hDcast, hh0]
  have dk : (m : ℤ) ∣ k * ((((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, hDcast, hk0]
  generalize (((s' : ZMod m).val : ℕ) : ℤ) - (((s : ZMod m).val : ℕ) : ℤ) = D at dh dk ⊢
  -- m ∣ gcd(h,k) * D, by Bezout for Int.gcd
  have dG : (m : ℤ) ∣ ((Int.gcd h k : ℕ) : ℤ) * D := by
    rw [Int.gcd_eq_gcd_ab]
    have e : (h * Int.gcdA h k + k * Int.gcdB h k) * D =
        (h * D) * Int.gcdA h k + (k * D) * Int.gcdB h k := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left dh _) (dvd_mul_of_dvd_left dk _)
  generalize Int.gcd h k = G at dG ⊢
  -- m ∣ gcd(G, m) * D, by Bezout for Nat.gcd
  have dg : (m : ℤ) ∣ ((Nat.gcd G m : ℕ) : ℤ) * D := by
    rw [Nat.gcd_eq_gcd_ab]
    have e : ((G : ℤ) * Nat.gcdA G m + (m : ℤ) * Nat.gcdB G m) * D =
        ((G : ℤ) * D) * Nat.gcdA G m + (m : ℤ) * (D * Nat.gcdB G m) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left dG _) (dvd_mul_right _ _)
  have gpos : 0 < Nat.gcd G m := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hmg : ((m : ℕ) : ℤ) = ((Nat.gcd G m : ℕ) : ℤ) * ((m / Nat.gcd G m : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right G m)]
  rw [hmg] at dg
  exact (mul_dvd_mul_iff_left (by exact_mod_cast gpos.ne')).mp dg

/-- Target K from n15, n16, n17. -/
theorem K_of_uses428 (hOrth : Orthogonality) (hUI : UnitInvariance) (hT : TmBound) : K := by
  intro m _ hm h k
  have mpos : 0 < m := hm
  have gpos : 0 < Nat.gcd (Int.gcd h k) m := Nat.gcd_pos_of_pos_right _ mpos
  have gdvd : Nat.gcd (Int.gcd h k) m ∣ m := Nat.gcd_dvd_right _ m
  have m'pos : 0 < m / Nat.gcd (Int.gcd h k) m := Nat.div_pos (Nat.le_of_dvd mpos gdvd) gpos
  have : NeZero (m / Nat.gcd (Int.gcd h k) m) := ⟨m'pos.ne'⟩
  have m'dvd : m / Nat.gcd (Int.gcd h k) m ∣ m := Nat.div_dvd_of_dvd gdvd
  have hsurj := ZMod.unitsMap_surjective (m := m) m'dvd
  -- a lift of each unit mod m' to a unit mod m
  set L : (ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ → (ZMod m)ˣ := Function.surjInv hsurj with hLdef
  have hL : ∀ t, ZMod.unitsMap m'dvd (L t) = t := Function.surjInv_eq hsurj
  -- the orbit map and the summand
  set φ : (ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ → ZMod m × ZMod m := fun t =>
    ((h : ZMod m) * ((L t : (ZMod m)ˣ) : ZMod m),
      (k : ZMod m) * (((L t)⁻¹ : (ZMod m)ˣ) : ZMod m)) with hφdef
  set F : ZMod m × ZMod m → ℝ := fun p => ‖Kl m (p.1.val : ℤ) (p.2.val : ℤ)‖ ^ 4 with hFdef
  -- Kl is constant on the orbit (n16 and dependence on residues only)
  have hF : ∀ t, F (φ t) = ‖Kl m h k‖ ^ 4 := by
    intro t
    have e : Kl m ((((h : ZMod m) * ((L t : (ZMod m)ˣ) : ZMod m)).val : ℕ) : ℤ)
        ((((k : ZMod m) * (((L t)⁻¹ : (ZMod m)ˣ) : ZMod m)).val : ℕ) : ℤ) = Kl m h k := by
      rw [← hUI m hm h k (L t)]
      apply kl_congr428
      · rw [cast_val428, Int.cast_mul, cast_val428]
      · rw [cast_val428, Int.cast_mul, cast_val428]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 4) e
  -- the orbit map is injective
  have hinj : Function.Injective φ := by
    intro t t' htt
    have hd := orbit_dvd428 m h k (L t) (L t') (congrArg Prod.fst htt) (congrArg Prod.snd htt)
    have key : (((((L t : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℤ) : ZMod (m / Nat.gcd (Int.gcd h k) m)) =
        (((((L t' : (ZMod m)ˣ) : ZMod m).val : ℕ) : ℤ) : ZMod (m / Nat.gcd (Int.gcd h k) m)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd
    rw [← hL t, ← hL t']
    apply Units.ext
    simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.cast_eq_val]
    simpa only [Int.cast_natCast] using key
  -- sum over the orbit ≤ sum over all pairs = m² Tm m
  have hsum : (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) * ‖Kl m h k‖ ^ 4 ≤
      (m : ℝ) ^ 2 * (Tm m : ℝ) := by
    calc (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) * ‖Kl m h k‖ ^ 4
          = ∑ t : (ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ, F (φ t) := by
            simp only [hF, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
              nsmul_eq_mul]
      _ = ∑ p ∈ Finset.univ.image φ, F p :=
            (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
      _ ≤ ∑ p, F p := Finset.sum_le_univ_sum_of_nonneg (fun p => pow_nonneg (norm_nonneg _) 4)
      _ = ∑ a : ZMod m, ∑ b : ZMod m, F (a, b) := Fintype.sum_prod_type _
      _ = (m : ℝ) ^ 2 * (Tm m : ℝ) := hOrth m hm
  have hTm : (Tm m : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (tau3 m : ℝ) := by
    exact_mod_cast hT m hm
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  calc ‖Kl m h k‖ ^ 4 * (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ)
        = (Nat.totient (m / Nat.gcd (Int.gcd h k) m) : ℝ) * ‖Kl m h k‖ ^ 4 := mul_comm _ _
    _ ≤ (m : ℝ) ^ 2 * (Tm m : ℝ) := hsum
    _ ≤ (m : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2 * (tau3 m : ℝ)) := mul_le_mul_of_nonneg_left hTm hm2
    _ = 2 * (m : ℝ) ^ 4 * (tau3 m : ℝ) := by ring

end Rootcount

end CopiedKRoot428

section CopiedTotientRatioProof446

namespace RootcountCPlan

/-- `n = ∑_{d ∣ n} φ(d) ≤ τ(n) φ(n)`, because `φ(d) ∣ φ(n)` for `d ∣ n`. -/
theorem le_totient_mul_card_divisors446 (n : ℕ) (hn : 1 ≤ n) :
    n ≤ Nat.totient n * n.divisors.card := by
  calc n = ∑ d ∈ n.divisors, Nat.totient d := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, Nat.totient n := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = Nat.totient n * n.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- `τ(m) ≤ τ₃(m)`: the `d = 1` term of `tau3 m` is `τ(m)`. -/
theorem card_divisors_le_tau3_446 (m : ℕ) (hm : m ≠ 0) : m.divisors.card ≤ tau3 m := by
  unfold tau3
  have h1 : (1 : ℕ) ∈ m.divisors := Nat.one_mem_divisors.mpr hm
  have h := Finset.single_le_sum (f := fun d => (m / d).divisors.card)
    (fun _ _ => Nat.zero_le _) h1
  simpa using h

theorem totientRatio_proof : TotientRatio := by
  intro m n hm hn hnm
  have hm0 : m ≠ 0 := by omega
  have h1 : n ≤ Nat.totient n * n.divisors.card := le_totient_mul_card_divisors446 n hn
  have h2 : n.divisors.card ≤ m.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hnm)
  have h3 : m.divisors.card ≤ tau3 m := card_divisors_le_tau3_446 m hm0
  have h4 : n ≤ Nat.totient n * tau3 m := h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  exact_mod_cast h4

end RootcountCPlan

end CopiedTotientRatioProof446

section CopiedN66Proof450

namespace RootcountJoins450
open RootcountCPlan

theorem pointwiseFromK : (Rootcount.K → RootcountCPlan.TotientRatio → RootcountCPlan.PointwiseK) := by
  intro hK hT m _ hm h k
  let d := Nat.gcd (Int.gcd h k) m
  let n := m / d
  have hm0 : 0 < m := hm
  have hdvd : d ∣ m := Nat.gcd_dvd_right _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hm0
  have hnd : n * d = m := Nat.div_mul_cancel hdvd
  have hn0 : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hnz
    have he := hnd
    rw [hnz, zero_mul] at he
    exact (Nat.ne_of_gt hm0) he.symm
  have hnm : n ∣ m := ⟨d, hnd.symm⟩
  have hratio := hT m n hm hn0 hnm
  have hmoment := hK m hm h k
  have hndR : (n : ℝ) * (d : ℝ) = (m : ℝ) := by exact_mod_cast hnd
  have h1 : ‖Kl m h k‖^4 * (n : ℝ) ≤
      2 * (m : ℝ)^4 * (tau3 m : ℝ)^2 := by
    calc
      _ ≤ ‖Kl m h k‖^4 * ((Nat.totient n : ℝ) * (tau3 m : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (‖Kl m h k‖^4 * (Nat.totient n : ℝ)) * (tau3 m : ℝ) := by ring
      _ ≤ (2 * (m : ℝ)^4 * (tau3 m : ℝ)) * (tau3 m : ℝ) :=
        mul_le_mul_of_nonneg_right hmoment (by positivity)
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ d by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  apply (mul_le_mul_iff_left₀ hmR).mp
  calc
    _ = (‖Kl m h k‖^4 * (n : ℝ)) * (d : ℝ) := by rw [mul_assoc, hndR]
    _ ≤ (2 * (m : ℝ)^4 * (tau3 m : ℝ)^2) * (d : ℝ) := h2
    _ = _ := by dsimp [d]; ring

end RootcountJoins450

end CopiedN66Proof450

section CopiedRCAssemblePointwiseK
namespace RootcountCAssembly
open RootcountCPlan
theorem pointwise_of (h1 : Rootcount.K) (h2 : TotientRatio)
    (h3 : (Rootcount.K → RootcountCPlan.TotientRatio → RootcountCPlan.PointwiseK)) : PointwiseK := h3 h1 h2
end RootcountCAssembly

end CopiedRCAssemblePointwiseK

section CopiedCRTReductionProof440

-- CRTArithmetic440
open scoped BigOperators
namespace CRT440
lemma split_coprime (u S : ℕ) (hu : 1 ≤ u) (hS : Squarefree S) :
    Nat.Coprime (S / Nat.gcd u S) (u * Nat.gcd u S) := by
  have h : Nat.Coprime (S / Nat.gcd u S) u := by
    simpa [Nat.gcd_comm] using Nat.coprime_div_gcd_of_squarefree hS (by omega : u ≠ 0)
  exact h.mul_right (h.of_dvd_right (Nat.gcd_dvd_left u S))

lemma inverse_exists (u S : ℕ) (hu : 1 ≤ u) (hS : Squarefree S) :
    ∃ γ : ℤ, Int.ModEq (u * Nat.gcd u S) (γ * (S / Nat.gcd u S : ℕ)) 1 := by
  obtain ⟨γ, hγ⟩ := Int.mod_coprime (split_coprime u S hu hS)
  exact ⟨γ, by simpa [mul_comm] using hγ⟩

lemma q_isUnit (u s : ℕ) (hs : s ∣ u) (d : ℤ) :
    IsUnit ((u : ZMod (u*s)) * (d : ZMod (u*s)) - 1) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-1 - (u : ZMod (u*s)) * (d : ZMod (u*s)), ?_⟩
  have hz : (u : ZMod (u*s)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    simpa [pow_two] using Nat.mul_dvd_mul_left u hs
  calc
    _ = 1 - (u : ZMod (u*s))^2 * (d : ZMod (u*s))^2 := by ring
    _ = 1 := by rw [hz]; ring
end CRT440

-- CRTOrthogonality440
open scoped BigOperators
namespace CRT440

noncomputable def restrictedKl (u s : ℕ) [NeZero (u*s)]
    (c0 q a b : ℤ) : ℂ :=
  ∑ y : (ZMod (u*s))ˣ,
    if Int.ModEq s ((y : ZMod (u*s)).val : ℤ) c0 then
      ZMod.stdAddChar ((a : ZMod (u*s)) * (y : ZMod (u*s)) +
        (b*q : ZMod (u*s)) * ((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) else 0

lemma sum_range_zmod (n : ℕ) [NeZero n] (f : ZMod n → ℂ) :
    ∑ j ∈ Finset.range n, f j = ∑ j : ZMod n, f j := by
  classical
  apply Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod n)) (by simp)
  · intro a ha b hb hab
    have := congrArg ZMod.val hab
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using this
  · intro b _
    exact ⟨b.val, Finset.mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩
  · simp

lemma char_scale (u s : ℕ) (hu : 1 ≤ u) [NeZero s] [NeZero (u*s)] (x : ℤ) :
    ZMod.stdAddChar ((↑u*x : ℤ) : ZMod (u*s)) =
      ZMod.stdAddChar (x : ZMod s) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
  field_simp

lemma char_mask (u s : ℕ) (hu : 1 ≤ u) [NeZero s] [NeZero (u*s)]
    (c0 : ℤ) (y : ZMod (u*s)) :
    (∑ j ∈ Finset.range s,
      ZMod.stdAddChar ((j : ZMod (u*s)) * (u : ZMod (u*s)) * (y-(c0 : ZMod (u*s))))) =
      if Int.ModEq s (y.val : ℤ) c0 then (s : ℂ) else 0 := by
  classical
  have hc (j : ℕ) :
      ZMod.stdAddChar ((j : ZMod (u*s)) * (u : ZMod (u*s)) * (y-(c0 : ZMod (u*s)))) =
      ZMod.stdAddChar ((j : ZMod s) * ((y.val : ZMod s)-(c0 : ZMod s))) := by
    convert char_scale u s hu ((j : ℤ) * ((y.val : ℤ)-c0)) using 1 <;>
      push_cast <;> try rw [ZMod.natCast_zmod_val]
    all_goals congr 1 <;> ring
  simp_rw [hc]
  rw [sum_range_zmod s (fun j => ZMod.stdAddChar (j * ((y.val : ZMod s)-(c0 : ZMod s))))]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar s)]
  simp only [ZMod.card, sub_eq_zero, ← Int.cast_natCast (R := ZMod s),
    ZMod.intCast_eq_intCast_iff, Nat.cast_ite, Nat.cast_zero]

lemma restricted_identity (u s : ℕ) (hu : 1 ≤ u) (hs : 1 ≤ s)
    [NeZero (u*s)] (c0 q a b : ℤ) :
    (s : ℂ) * restrictedKl u s c0 q a b =
      ∑ j ∈ Finset.range s,
        ZMod.stdAddChar (-(j : ZMod (u*s))*(u : ZMod (u*s))*(c0 : ZMod (u*s))) *
          Kl (u*s) (a+(j : ℤ)*u) (b*q) := by
  classical
  letI : NeZero s := ⟨by omega⟩
  unfold restrictedKl
  rw [Finset.mul_sum]
  calc
    _ = ∑ y : (ZMod (u*s))ˣ,
        (∑ j ∈ Finset.range s,
          ZMod.stdAddChar ((j : ZMod (u*s))*(u : ZMod (u*s))*((y : ZMod (u*s))-(c0 : ZMod (u*s))))) *
          ZMod.stdAddChar ((a : ZMod (u*s))*(y : ZMod (u*s))+
            (b*q : ZMod (u*s))*((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [char_mask u s hu]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold Kl
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring

lemma orthogonality_bound (u s : ℕ) (hu : 1 ≤ u) (hs : 1 ≤ s)
    [NeZero (u*s)] (c0 q a b : ℤ) :
    ‖restrictedKl u s c0 q a b‖ ≤
      (s : ℝ)⁻¹ * ∑ j ∈ Finset.range s, ‖Kl (u*s) (a+(j : ℤ)*u) (b*q)‖ := by
  classical
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have he := restricted_identity u s hu hs c0 q a b
  have hx : restrictedKl u s c0 q a b = (s : ℂ)⁻¹ *
      ∑ j ∈ Finset.range s,
        ZMod.stdAddChar (-(j : ZMod (u*s))*(u : ZMod (u*s))*(c0 : ZMod (u*s))) *
          Kl (u*s) (a+(j : ℤ)*u) (b*q) := by
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  rw [hx, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg s))
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
end CRT440

-- CRTBridge440
open scoped BigOperators
namespace CRT440

lemma integer_crt (m t : ℕ) [NeZero m] [NeZero t] (hmt : Nat.Coprime m t)
    (a b : ℤ) : ∃ c : ℤ, 0 ≤ c ∧ c < (m*t : ℕ) ∧
      Int.ModEq m c a ∧ Int.ModEq t c b := by
  letI : NeZero (m*t) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne t)⟩
  let e := ZMod.chineseRemainder hmt
  let x := e.symm ((a : ZMod m), (b : ZMod t))
  have hx : e x = ((a : ZMod m), (b : ZMod t)) := e.apply_symm_apply _
  refine ⟨x.val, by positivity, by exact_mod_cast x.val_lt, ?_, ?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff]
    have := congrArg Prod.fst hx
    change (ZMod.cast x : ZMod m × ZMod t).1 = _ at this
    rw [Prod.fst_zmod_cast, ZMod.cast_eq_val] at this
    simpa only [Int.cast_natCast] using this
  · rw [← ZMod.intCast_eq_intCast_iff]
    have := congrArg Prod.snd hx
    change (ZMod.cast x : ZMod m × ZMod t).2 = _ at this
    rw [Prod.snd_zmod_cast, ZMod.cast_eq_val] at this
    simpa only [Int.cast_natCast] using this

lemma modEq_mul (m t : ℕ) (hmt : Nat.Coprime m t) (a b : ℤ) :
    Int.ModEq (m*t) a b ↔ Int.ModEq m a b ∧ Int.ModEq t a b := by
  simpa using (Int.modEq_and_modEq_iff_modEq_mul
    (m := (m : ℤ)) (n := (t : ℤ)) (a := a) (b := b) (by simpa using hmt)).symm

lemma repr_unique (n : ℕ) (a b : ℤ) (ha0 : 0 ≤ a) (han : a < n)
    (hb0 : 0 ≤ b) (hbn : b < n) (hab : Int.ModEq n a b) : a = b := by
  simpa [Int.ModEq, Int.emod_eq_of_lt ha0 han, Int.emod_eq_of_lt hb0 hbn] using hab

lemma mem_ruPairs (u S : ℕ) (c0 v0 d0 : ℤ) (q : ℤ × ℤ) :
    q ∈ RootcountCPlan.ruPairs u S c0 v0 d0 ↔ q ∈ Rootcount.Ru u S c0 v0 d0 := by
  classical
  simp only [RootcountCPlan.ruPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨⟨h.1, by simpa using h.2.1⟩, ⟨h.2.2.1, by simpa using h.2.2.2.1⟩⟩, h⟩

lemma exp_char (u S : ℕ) [NeZero (u*S)] (c v h k : ℤ) :
    Complex.exp (2*(Real.pi : ℂ)*Complex.I*
      (((h : ℝ)*c+(k : ℝ)*v)/((u*S : ℕ) : ℝ) : ℂ)) =
    ZMod.stdAddChar (((h*c+k*v : ℤ) : ZMod (u*S))) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring
end CRT440

-- CRTParam440
open scoped BigOperators
namespace CRT440

lemma pair_product (u s t : ℕ) (c0 v0 d0 : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    (p.1 : ZMod (u*s)) * (p.2 : ZMod (u*s)) = (u : ZMod (u*s))*(d0 : ZMod (u*s))-1 := by
  have h := (mem_ruPairs _ _ _ _ _ _).mp hp
  have hm : (u*s : ℕ) ∣ u*(s*t) := ⟨t, by ring⟩
  have he := Int.ModEq.of_dvd (show ((u*s : ℕ) : ℤ) ∣ ((u*(s*t) : ℕ) : ℤ) by exact_mod_cast hm)
    h.2.2.2.2.2.2
  have he' := (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mpr he
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one] using he'

lemma pair_unit (u s t : ℕ) (hs : s ∣ u) (c0 v0 d0 : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    IsUnit (p.1 : ZMod (u*s)) := by
  have h : IsUnit ((p.1 : ZMod (u*s)) * (p.2 : ZMod (u*s))) := by
    rw [pair_product u s t c0 v0 d0 p hp]
    exact q_isUnit u s hs d0
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv.mpr ⟨(p.2 : ZMod (u*s))*r, by simpa [mul_assoc] using hr⟩

lemma pair_v (u s t : ℕ) (c0 v0 d0 : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (y : (ZMod (u*s))ˣ) (hy : (y : ZMod (u*s)) = (p.1 : ZMod (u*s))) :
    (p.2 : ZMod (u*s)) = ((u : ZMod (u*s))*(d0 : ZMod (u*s))-1) *
      ((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s)) := by
  rw [← pair_product u s t c0 v0 d0 p hp, ← hy]
  calc
    _ = (p.2 : ZMod (u*s))*((y : ZMod (u*s))*((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) := by simp
    _ = _ := by ring

lemma pair_injective (u s t : ℕ) [NeZero (u*s)] (hmt : Nat.Coprime (u*s) t)
    (c0 v0 d0 : ℤ) (p r : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (hr : r ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (y : (ZMod (u*s))ˣ)
    (hy : (y : ZMod (u*s)) = (p.1 : ZMod (u*s)))
    (hyr : (y : ZMod (u*s)) = (r.1 : ZMod (u*s))) : p = r := by
  have hp' := (mem_ruPairs _ _ _ _ _ _).mp hp
  have hr' := (mem_ruPairs _ _ _ _ _ _).mp hr
  have hc : Int.ModEq (u*s) p.1 r.1 :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (hy.symm.trans hyr)
  have hv : Int.ModEq (u*s) p.2 r.2 :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp
      ((pair_v u s t c0 v0 d0 p hp y hy).trans (pair_v u s t c0 v0 d0 r hr y hyr).symm)
  have hst : (t : ℤ) ∣ (s*t : ℕ) := by exact_mod_cast dvd_mul_left t s
  have hct := (hp'.2.2.2.2.1.of_dvd hst).trans (hr'.2.2.2.2.1.of_dvd hst).symm
  have hvt := (hp'.2.2.2.2.2.1.of_dvd hst).trans (hr'.2.2.2.2.2.1.of_dvd hst).symm
  apply Prod.ext
  · apply repr_unique (u*(s*t)) p.1 r.1 hp'.1 hp'.2.1 hr'.1 hr'.2.1
    simpa only [Nat.mul_assoc, Nat.cast_mul, mul_assoc] using (modEq_mul (u*s) t hmt p.1 r.1).mpr ⟨hc,hct⟩
  · apply repr_unique (u*(s*t)) p.2 r.2 hp'.2.2.1 hp'.2.2.2.1 hr'.2.2.1 hr'.2.2.2.1
    simpa only [Nat.mul_assoc, Nat.cast_mul, mul_assoc] using (modEq_mul (u*s) t hmt p.2 r.2).mpr ⟨hv,hvt⟩

lemma pair_exists (u s t : ℕ) [NeZero (u*s)] [NeZero t]
    (hmt : Nat.Coprime (u*s) t) (c0 v0 d0 : ℤ)
    (hdet : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1)
    (y : (ZMod (u*s))ˣ) (hy : Int.ModEq s ((y : ZMod (u*s)).val : ℤ) c0) :
    ∃ p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      (y : ZMod (u*s)) = (p.1 : ZMod (u*s)) := by
  let z : ZMod (u*s) := ((u : ZMod (u*s))*(d0 : ZMod (u*s))-1) *
      ((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))
  obtain ⟨c,hc0,hcN,hcm,hct⟩ := integer_crt (u*s) t hmt ((y : ZMod (u*s)).val) c0
  obtain ⟨v,hv0,hvN,hvm,hvt⟩ := integer_crt (u*s) t hmt z.val v0
  have hcm' : (c : ZMod (u*s)) = (y : ZMod (u*s)) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcm
  have hvm' : (v : ZMod (u*s)) = z := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hvm
  have hsm : (s : ℤ) ∣ (u*s : ℕ) := by exact_mod_cast dvd_mul_left s u
  have hst : Nat.Coprime s t := hmt.of_dvd_left (dvd_mul_left s u)
  have hcs : Int.ModEq s c c0 := (hcm.of_dvd hsm).trans hy
  have hcv : Int.ModEq (u*s) (c*v) ((u : ℤ)*d0-1) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mp
    push_cast
    rw [hcm', hvm']
    dsimp [z]
    calc
      _ = ((u : ZMod (u*s))*(d0 : ZMod (u*s))-1) *
        ((y : ZMod (u*s))*((y⁻¹ : (ZMod (u*s))ˣ) : ZMod (u*s))) := by ring
      _ = _ := by simp
  have hcvs : Int.ModEq s (c*v) ((u : ℤ)*d0-1) := hcv.of_dvd hsm
  have hdets : Int.ModEq s ((u : ℤ)*d0-c0*v0) 1 :=
    hdet.of_dvd (by exact_mod_cast dvd_mul_right s t)
  have hcUnit : IsUnit (c0 : ZMod s) := by
    have hcast := (ZMod.castHom (dvd_mul_left s u) (ZMod s)).isUnit_map y.isUnit
    have hyy : (ZMod.castHom (dvd_mul_left s u) (ZMod s)) (y : ZMod (u*s)) = (c0 : ZMod s) := by
      rw [← hcm', map_intCast]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcs
    rwa [hyy] at hcast
  have hvs : Int.ModEq s v v0 := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    apply hcUnit.mul_left_cancel
    have H := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcvs
    have D := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hdets
    have C := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcs
    push_cast at H D
    rw [C] at H
    linear_combination H + D
  refine ⟨(c,v), (mem_ruPairs _ _ _ _ _ _).mpr ?_, hcm'.symm⟩
  refine ⟨hc0, by simpa [Nat.mul_assoc] using hcN, hv0, by simpa [Nat.mul_assoc] using hvN,
    (modEq_mul s t hst c c0).mpr ⟨hcs,hct⟩,
    (modEq_mul s t hst v v0).mpr ⟨hvs,hvt⟩, ?_⟩
  have hdett : Int.ModEq t ((u : ℤ)*d0-c0*v0) 1 :=
    hdet.of_dvd (by exact_mod_cast dvd_mul_left t s)
  have hcvt : Int.ModEq t (c*v) ((u : ℤ)*d0-1) := by
    have H := hct.mul hvt
    rw [Int.modEq_iff_dvd] at H hdett ⊢
    convert dvd_sub H hdett using 1 <;> ring
  simpa only [Nat.mul_assoc, Nat.cast_mul, mul_assoc] using
    (modEq_mul (u*s) t hmt (c*v) ((u : ℤ)*d0-1)).mpr ⟨hcv,hcvt⟩
end CRT440

-- CRTPhase440
open scoped BigOperators
namespace CRT440
lemma char_scale_right (m t : ℕ) (ht : 1 ≤ t) [NeZero m] [NeZero (m*t)] (x : ℤ) :
    ZMod.stdAddChar ((t*x : ℤ) : ZMod (m*t)) = ZMod.stdAddChar (x : ZMod m) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  field_simp

lemma char_crt_phase (m t : ℕ) (ht : 1 ≤ t) [NeZero m] [NeZero (m*t)]
    (γ x x0 : ℤ) (hγ : Int.ModEq m (γ*t) 1) (hx : Int.ModEq t x x0) :
    ZMod.stdAddChar (x : ZMod (m*t)) =
      ZMod.stdAddChar (((1-γ*t)*x0 : ℤ) : ZMod (m*t)) *
        ZMod.stdAddChar ((γ*x : ℤ) : ZMod m) := by
  rw [← char_scale_right m t ht (γ*x), ← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  norm_cast
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [Int.modEq_iff_dvd] at hγ hx ⊢
  convert mul_dvd_mul hγ hx using 1 <;> push_cast <;> ring

lemma char_crt_phase_transport (N m t : ℕ) (ht : 1 ≤ t) [NeZero m] [NeZero N]
    (hN : m*t=N) (γ x x0 : ℤ) (hγ : Int.ModEq m (γ*t) 1) (hx : Int.ModEq t x x0) :
    ZMod.stdAddChar (x : ZMod N) =
      ZMod.stdAddChar (((1-γ*t)*x0 : ℤ) : ZMod N) *
        ZMod.stdAddChar ((γ*x : ℤ) : ZMod m) := by
  subst N
  exact char_crt_phase m t ht γ x x0 hγ hx

lemma ru_phase (u s t : ℕ) [NeZero (u*s)] [NeZero (u*(s*t))]
    (ht : 1 ≤ t) (c0 v0 d0 γ : ℤ)
    (hγ : Int.ModEq (u*s) (γ*t) 1) (h k : ℤ) (p : ℤ × ℤ)
    (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    ZMod.stdAddChar (((h*p.1+k*p.2 : ℤ) : ZMod (u*(s*t)))) =
      ZMod.stdAddChar (((1-γ*t)*(h*c0+k*v0) : ℤ) : ZMod (u*(s*t))) *
      ZMod.stdAddChar (((γ*(h*p.1+k*p.2) : ℤ) : ZMod (u*s))) := by
  have hp' := (mem_ruPairs _ _ _ _ _ _).mp hp
  have hd : (t : ℤ) ∣ (s*t : ℕ) := by exact_mod_cast dvd_mul_left t s
  have hx := ((hp'.2.2.2.2.1.of_dvd hd).mul_left h).add
    ((hp'.2.2.2.2.2.1.of_dvd hd).mul_left k)
  exact char_crt_phase_transport (u*(s*t)) (u*s) t ht (Nat.mul_assoc u s t) γ
    (h*p.1+k*p.2) (h*c0+k*v0) hγ hx
end CRT440

-- CRTSum440
open scoped BigOperators
namespace CRT440

lemma restricted_reindex (u s t : ℕ) [NeZero (u*s)] [NeZero t]
    (hs : s ∣ u) (hmt : Nat.Coprime (u*s) t) (c0 v0 d0 : ℤ)
    (hdet : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1) (γ h k : ℤ) :
    (∑ p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      ZMod.stdAddChar (((γ*(h*p.1+k*p.2) : ℤ) : ZMod (u*s)))) =
      restrictedKl u s c0 ((u : ℤ)*d0-1) (γ*h) (γ*k) := by
  classical
  unfold restrictedKl
  rw [← Finset.sum_filter]
  let U (p : ℤ × ℤ) (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :=
    (pair_unit u s t hs c0 v0 d0 p hp).unit
  have hU (p : ℤ × ℤ) (hp : p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
      (U p hp : ZMod (u*s)) = (p.1 : ZMod (u*s)) := IsUnit.unit_spec _
  apply Finset.sum_bij U
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hm : Int.ModEq (u*s) ((U p hp : ZMod (u*s)).val : ℤ) p.1 := by
      apply (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mp
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hU p hp
    have hp' := (mem_ruPairs _ _ _ _ _ _).mp hp
    exact (hm.of_dvd (by exact_mod_cast dvd_mul_left s u)).trans
      (hp'.2.2.2.2.1.of_dvd (by exact_mod_cast dvd_mul_right s t))
  · intro p hp r hr he
    apply pair_injective u s t hmt c0 v0 d0 p r hp hr (U p hp) (hU p hp)
    rw [he]
    exact hU r hr
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨p,hp,hyp⟩ := pair_exists u s t hmt c0 v0 d0 hdet y hy'
    refine ⟨p,hp,?_⟩
    exact Units.ext ((hU p hp).trans hyp.symm)
  · intro p hp
    have hv := pair_v u s t c0 v0 d0 p hp (U p hp) (hU p hp)
    push_cast
    rw [← hU p hp, hv]
    congr 1
    ring

lemma crt_reindex_general (u s t : ℕ) [NeZero (u*s)] [NeZero t]
    [NeZero (u*(s*t))] (ht : 1 ≤ t) (hs : s ∣ u)
    (hmt : Nat.Coprime (u*s) t) (c0 v0 d0 γ : ℤ)
    (hdet : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1)
    (hγ : Int.ModEq (u*s) (γ*t) 1) (h k : ℤ) :
    ‖RootcountCPlan.ruExp u (s*t) c0 v0 d0 h k‖ =
      ‖restrictedKl u s c0 ((u : ℤ)*d0-1) (γ*h) (γ*k)‖ := by
  unfold RootcountCPlan.ruExp
  have he : (∑ p ∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*
        (((h : ℝ)*p.1+(k : ℝ)*p.2)/((u*(s*t) : ℕ) : ℝ) : ℂ))) =
      ZMod.stdAddChar (((1-γ*t)*(h*c0+k*v0) : ℤ) : ZMod (u*(s*t))) *
      restrictedKl u s c0 ((u : ℤ)*d0-1) (γ*h) (γ*k) := by
    rw [← restricted_reindex u s t hs hmt c0 v0 d0 hdet γ h k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [exp_char u (s*t)]
    exact ru_phase u s t ht c0 v0 d0 γ hγ h k p hp
  rw [he, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]

 theorem main : RootcountCPlan.CRTReduction := by
  intro u S hu hS inst c0 v0 d0 hdet
  let s := Nat.gcd u S
  let t := S / s
  have hs : 1 ≤ s := Nat.gcd_pos_of_pos_left S hu
  have hsS : s ∣ S := Nat.gcd_dvd_right u S
  have hst : s*t = S := Nat.mul_div_cancel' hsS
  have ht : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hS.ne_zero) hsS) hs
  haveI : NeZero t := ⟨by omega⟩
  haveI : NeZero (u*(s*t)) := ⟨mul_ne_zero (by omega) (by rw [hst]; exact hS.ne_zero)⟩
  obtain ⟨γ,hγ⟩ := inverse_exists u S hu hS
  refine ⟨γ,hγ,?_⟩
  intro h k
  have hd : Int.ModEq (s*t) ((u : ℤ)*d0-c0*v0) 1 := by
    rw [← Nat.cast_mul, hst]
    exact hdet
  have hcop : Nat.Coprime (u*s) t := (split_coprime u S hu hS).symm
  have H := crt_reindex_general u s t ht (Nat.gcd_dvd_left u S) hcop c0 v0 d0 γ hd hγ h k
  rw [hst] at H
  rw [H]
  exact orthogonality_bound u s hu hs c0 ((u : ℤ)*d0-1) (γ*h) (γ*k)
end CRT440

end CopiedCRTReductionProof440

section CopiedGcdBoundsProof

namespace RootcountCPlan

theorem gcdBounds_proof : GcdBounds := by
  intro u s hu hs γ q h k j hγ hq
  have cγ : Nat.Coprime γ.natAbs (u * s) := hγ
  have cq : Nat.Coprime q.natAbs (u * s) := hq
  have hNpos : 0 < u * s := Nat.mul_pos hu hs
  -- G divides u*s and both integer arguments
  have hGN : Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ∣ u * s := Nat.gcd_dvd_right _ _
  have hGA : Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ∣ (γ*h+j*(u : ℤ)).natAbs :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hGB : Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) ∣ (γ*k*q).natAbs :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  generalize Nat.gcd (Int.gcd (γ*h+j*(u : ℤ)) (γ*k*q)) (u*s) = G at hGN hGA hGB ⊢
  split_ifs with hk
  · -- k = 0: G | gcd(G,u) * gcd(G,s), gcd(G,u) | gcd(|h|,u), gcd(G,s) | s
    have h1 : G ∣ Nat.gcd G u * Nat.gcd G s := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hGN
    have h2 : Nat.gcd G u ∣ Nat.gcd h.natAbs u := by
      refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have heA : ((Nat.gcd G u : ℕ) : ℤ) ∣ γ*h+j*(u : ℤ) :=
        Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans hGA)
      have heu : ((Nat.gcd G u : ℕ) : ℤ) ∣ (u : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have heγh : ((Nat.gcd G u : ℕ) : ℤ) ∣ γ*h := by
        have e : γ*h = (γ*h+j*(u : ℤ)) - j*(u : ℤ) := by ring
        rw [e]
        exact dvd_sub heA (Dvd.dvd.mul_left heu j)
      have hcop : Nat.Coprime (Nat.gcd G u) γ.natAbs :=
        (cγ.coprime_dvd_right ((Nat.gcd_dvd_right G u).trans (Nat.dvd_mul_right u s))).symm
      have hprod : Nat.gcd G u ∣ γ.natAbs * h.natAbs := by
        rw [← Int.natAbs_mul]
        exact Int.natCast_dvd.mp heγh
      exact hcop.dvd_of_dvd_mul_left hprod
    have h4 : G ∣ s * Nat.gcd h.natAbs u := by
      rw [mul_comm]
      exact h1.trans (Nat.mul_dvd_mul h2 (Nat.gcd_dvd_right _ _))
    exact Nat.le_of_dvd (Nat.mul_pos hs (Nat.gcd_pos_of_pos_right _ hu)) h4
  · -- k ≠ 0: G is coprime to γ and q, so G | |k|
    rw [Int.natAbs_mul, Int.natAbs_mul] at hGB
    have cGγ : Nat.Coprime G γ.natAbs := (cγ.coprime_dvd_right hGN).symm
    have cGq : Nat.Coprime G q.natAbs := (cq.coprime_dvd_right hGN).symm
    have hGk : G ∣ k.natAbs := cGγ.dvd_of_dvd_mul_left (cGq.dvd_of_dvd_mul_right hGB)
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hNpos) (Nat.dvd_gcd hGk hGN)

end RootcountCPlan

end CopiedGcdBoundsProof

section CopiedN68Proof450

namespace RootcountJoins450
open RootcountCPlan
open scoped BigOperators

private theorem quarter_four (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1/4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem gcd_one_of_inverse (m : ℕ) (a b : ℤ)
    (h : Int.ModEq m (a*b) 1) : Int.gcd a m = 1 := by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨b, z, by linear_combination hz⟩

private theorem gcd_ud_sub_one (u s : ℕ) (hs : s ∣ u) (d : ℤ) :
    Int.gcd ((u : ℤ)*d-1) (u*s : ℕ) = 1 := by
  obtain ⟨a, ha⟩ := hs
  have haZ : (u : ℤ) = (s : ℤ) * (a : ℤ) := by exact_mod_cast ha
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  refine ⟨-((u : ℤ)*d+1), (a : ℤ)*d^2, ?_⟩
  push_cast
  rw [haZ]
  ring

theorem allFromInputs : (RootcountCPlan.PointwiseK → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.CRTReduction → RootcountCPlan.GcdBounds → RootcountCPlan.FullRuBounds) := by
  intro hP hT hCRT hG
  let D : ℝ := ((16 : ℝ)^16)^(2^16 : ℕ)
  let C : ℝ := (2 * D^(1/4 : ℝ))^(1/4 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hC4 : C^4 = 2 * D^(1/4 : ℝ) := quarter_four _ (by positivity)
  have norm_bound : ∀ (m : ℕ) [NeZero m], 1 ≤ m → ∀ a b : ℤ, ∀ G : ℕ,
      Nat.gcd (Int.gcd a b) m ≤ G →
      ‖Kl m a b‖ ≤ C*(m : ℝ)^(13/16 : ℝ)*(G : ℝ)^(1/4 : ℝ) := by
    intro m _ hm a b G hgd
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have ht := hT 8 (by norm_num) m (by omega)
    change tau3 m ^ 8 ≤ ((16 : ℕ)^16)^(2^16 : ℕ)*m at ht
    have htR : (tau3 m : ℝ)^8 ≤ D * (m : ℝ) := by
      dsimp only [D]
      exact_mod_cast ht
    have ht2 : (tau3 m : ℝ)^2 ≤ D^(1/4 : ℝ) * (m : ℝ)^(1/4 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      rw [mul_pow, quarter_four D hD, quarter_four _ hm0.le]
      simpa only [← pow_mul] using htR
    have hpoint : ‖Kl m a b‖^4 ≤ 2*(tau3 m : ℝ)^2*(m : ℝ)^3*(G : ℝ) := by
      exact (hP m hm a b).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hgd) (by positivity))
    have hmpow : ((m : ℝ)^(13/16 : ℝ))^(4 : ℕ) =
        (m : ℝ)^(1/4 : ℝ) * (m : ℝ)^3 := by
      rw [← Real.rpow_mul_natCast hm0.le]
      have he : (13/16 : ℝ)*(4 : ℕ) = 1/4 + (3 : ℕ) := by norm_num
      rw [he, Real.rpow_add hm0, Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    calc
      _ ≤ 2*(tau3 m : ℝ)^2*(m : ℝ)^3*(G : ℝ) := hpoint
      _ ≤ 2*(D^(1/4 : ℝ)*(m : ℝ)^(1/4 : ℝ))*(m : ℝ)^3*(G : ℝ) := by
        gcongr
      _ = (C*(m : ℝ)^(13/16 : ℝ)*(G : ℝ)^(1/4 : ℝ))^4 := by
        rw [mul_pow, mul_pow, hC4, hmpow, quarter_four _ (by positivity)]
        ring
  refine ⟨C, hC, ?_⟩
  intro u S hu hS c0 v0 d0 hdet
  have hs : 0 < Nat.gcd u S := Nat.gcd_pos_of_pos_left S hu
  have hm : 0 < u * Nat.gcd u S := Nat.mul_pos hu hs
  letI : NeZero (u * Nat.gcd u S) := ⟨by omega⟩
  obtain ⟨γ, hγ, hcrt⟩ := hCRT u S hu hS c0 v0 d0 hdet
  have hγg : Int.gcd γ (u * Nat.gcd u S : ℕ) = 1 := gcd_one_of_inverse _ _ _ hγ
  have hqg : Int.gcd ((u : ℤ)*d0-1) (u * Nat.gcd u S : ℕ) = 1 :=
    gcd_ud_sub_one u (Nat.gcd u S) (Nat.gcd_dvd_left u S) d0
  have havg : ∀ h k : ℤ,
      ‖ruExp u S c0 v0 d0 h k‖ ≤
      C*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*
        ((if k = 0 then Nat.gcd u S * Nat.gcd h.natAbs u
          else Nat.gcd k.natAbs (u * Nat.gcd u S) : ℕ) : ℝ)^(1/4 : ℝ) := by
    intro h k
    let G := if k = 0 then Nat.gcd u S * Nat.gcd h.natAbs u
      else Nat.gcd k.natAbs (u * Nat.gcd u S)
    let B := C*((u * Nat.gcd u S : ℕ) : ℝ)^(13/16 : ℝ)*(G : ℝ)^(1/4 : ℝ)
    have hb : ∀ j : ℕ, ‖Kl (u * Nat.gcd u S) (γ*h+(j : ℤ)*u)
        (γ*k*((u : ℤ)*d0-1))‖ ≤ B := by
      intro j
      exact norm_bound _ hm _ _ G (hG u (Nat.gcd u S) hu hs γ _ h k j hγg hqg)
    calc
      _ ≤ (Nat.gcd u S : ℝ)⁻¹ * ∑ j ∈ Finset.range (Nat.gcd u S),
          ‖Kl (u * Nat.gcd u S) (γ*h+(j : ℤ)*u) (γ*k*((u : ℤ)*d0-1))‖ := hcrt h k
      _ ≤ (Nat.gcd u S : ℝ)⁻¹ * ∑ _j ∈ Finset.range (Nat.gcd u S), B := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun j _ => hb j)
      _ = B := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt hs)), one_mul]
  constructor
  · intro h k hk
    simpa only [if_neg hk] using havg h k
  · intro h _hh
    simpa using havg h 0

end RootcountJoins450

end CopiedN68Proof450

section CopiedRCAssembleFullRuBounds
namespace RootcountCAssembly
open RootcountCPlan
theorem fullRu_of (h1 : PointwiseK) (h2 : (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m)) (h3 : CRTReduction)
    (h4 : GcdBounds) (h5 : (RootcountCPlan.PointwiseK → (∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≠ 0 → _root_.tau3 m ^ k ≤ ((2*k)^(2*k))^(2^(2*k))*m) → RootcountCPlan.CRTReduction → RootcountCPlan.GcdBounds → RootcountCPlan.FullRuBounds)) : FullRuBounds := h5 h1 h2 h3 h4
end RootcountCAssembly

end CopiedRCAssembleFullRuBounds

section CopiedRCDFTBoxProof445
namespace RootcountCPlan
open scoped BigOperators

theorem normalized_inversion445 {m : ℕ} [NeZero m]
    (f : ZMod m → ℂ) (x : ZMod m) :
    f x = ∑ h : ZMod m, normalizedDFT f h * ZMod.stdAddChar (h*x) := by
  have hi := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at hi
  simp only [smul_eq_mul] at hi
  calc
    f x = (m : ℂ)⁻¹ * ∑ h : ZMod m, ZMod.stdAddChar (h*x) * ZMod.dft f h := hi.symm
    _ = ∑ h : ZMod m, normalizedDFT f h * ZMod.stdAddChar (h*x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _hh
      simp only [normalizedDFT]
      ring

theorem dftBoxIdentity445 : DFTBoxIdentity := by
  intro m _inst M p s t
  have hc : (cycCount p s t : ℂ) =
      ∑ i : Fin M, cycIndicator s (p i).1 * cycIndicator t (p i).2 := by
    classical
    calc
      (cycCount p s t : ℂ) =
          ∑ _i ∈ Finset.univ.filter (fun i => (p i).1 ∈ s ∧ (p i).2 ∈ t), (1 : ℂ) := by
        simp [cycCount]
      _ = ∑ i : Fin M, if (p i).1 ∈ s ∧ (p i).2 ∈ t then (1 : ℂ) else 0 := by
        rw [Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _hi
        simp only [cycIndicator]
        split_ifs <;> simp_all
  rw [hc]
  calc
    (∑ i : Fin M, cycIndicator s (p i).1 * cycIndicator t (p i).2) =
        ∑ i : Fin M, ∑ h : ZMod m, ∑ k : ZMod m,
          normalizedDFT (cycIndicator s) h * normalizedDFT (cycIndicator t) k *
            ZMod.stdAddChar (h*(p i).1+k*(p i).2) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [normalized_inversion445 (cycIndicator s) (p i).1,
        normalized_inversion445 (cycIndicator t) (p i).2, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _hk
      simp only [cycExp, Finset.mul_sum]

end RootcountCPlan

end CopiedRCDFTBoxProof445

section CopiedInterval443
namespace RootcountCPlan
open scoped BigOperators

-- This rewrite follows the independently audited ProbeB1 calculation (n56 audit evidence).
lemma interval_image {m : ℕ} [NeZero m] (a : ZMod m) (L : ℕ) :
    cycInterval a L = (Finset.range L).image (fun j : ℕ => a + (j : ZMod m)) := by
  classical
  ext x
  simp [cycInterval, eq_neg_add_iff_add_eq]

lemma interval_inj {m : ℕ} [NeZero m] (a : ZMod m) {L : ℕ} (hL : L ≤ m) :
    Set.InjOn (fun j : ℕ => a + (j : ZMod m)) (Finset.range L) := by
  intro i hi j hj hij
  have hc : (i : ZMod m) = (j : ZMod m) := add_left_cancel hij
  have he := (ZMod.natCast_eq_natCast_iff' i j m).mp hc
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hL),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hL)] at he

lemma interval_card {m : ℕ} [NeZero m] (a : ZMod m) {L : ℕ} (hL : L ≤ m) :
    (cycInterval a L).card = L := by
  classical
  rw [interval_image, Finset.card_image_of_injOn (interval_inj a hL), Finset.card_range]

lemma char_norm {m : ℕ} [NeZero m] (h : ZMod m) : ‖ZMod.stdAddChar h‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

lemma interval_dft {m : ℕ} [NeZero m] (a h : ZMod m) {L : ℕ} (hL : L ≤ m) :
    normalizedDFT (cycIndicator (cycInterval a L)) h =
      (m : ℂ)⁻¹ * ZMod.stdAddChar (-(a*h)) *
        ∑ j ∈ Finset.range L, ZMod.stdAddChar (-h) ^ j := by
  classical
  have hs : ZMod.dft (cycIndicator (cycInterval a L)) h =
      ∑ x ∈ cycInterval a L, ZMod.stdAddChar (-(x*h)) := by
    simp only [ZMod.dft_apply, cycIndicator, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [normalizedDFT, hs, interval_image, Finset.sum_image (interval_inj a hL)]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show -((a + (j : ZMod m))*h) = -(a*h) + j • (-h) by simp [add_mul, nsmul_eq_mul]; ring]
  rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]

lemma interval_zero {m : ℕ} [NeZero m] (a : ZMod m) {L : ℕ} (hL : L ≤ m) :
    normalizedDFT (cycIndicator (cycInterval a L)) 0 = (L : ℂ)/(m : ℂ) := by
  rw [interval_dft a 0 hL]
  simp [div_eq_mul_inv, mul_comm]

lemma interval_triangle {m : ℕ} [NeZero m] (a h : ZMod m) {L : ℕ} (hL : L ≤ m) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤ (L : ℝ)/m := by
  rw [interval_dft a h hL, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    char_norm, mul_one]
  calc
    (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range L, ZMod.stdAddChar (-h)^j‖ ≤
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range L, ‖ZMod.stdAddChar (-h)^j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (L : ℝ)/m := by simp [norm_pow, char_norm, div_eq_mul_inv, mul_comm]

lemma char_gap {m : ℕ} [NeZero m] (h : ZMod m) :
    4*(h.valMinAbs.natAbs : ℝ)/(m : ℝ) ≤ ‖ZMod.stdAddChar h - 1‖ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hmn : (m : ℝ) ≠ 0 := ne_of_gt hm
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  let x : ℝ := Real.pi * (h.valMinAbs : ℝ) / m
  have hab : |(h.valMinAbs : ℝ)| = (h.valMinAbs.natAbs : ℝ) := by
    simpa only [Int.cast_natCast, Int.cast_abs] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs h.valMinAbs).symm
  have hx : |x| ≤ Real.pi / 2 := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm, hab]
    rw [div_le_iff₀ hm]
    have hb : (h.valMinAbs.natAbs : ℝ) * 2 ≤ (m : ℝ) := by
      exact_mod_cast (le_trans (Nat.mul_le_mul_right 2 (ZMod.natAbs_valMinAbs_le h))
        (Nat.div_mul_le_self m 2))
    nlinarith [Real.pi_pos]
  have hj := Real.mul_abs_le_abs_sin hx
  have hc : ZMod.stdAddChar h = Complex.exp (Complex.I * (2*x : ℝ)) := by
    rw [← ZMod.coe_valMinAbs h, ZMod.stdAddChar_coe]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hc, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*x)/2 = x by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hax : |x| = Real.pi * (h.valMinAbs.natAbs : ℝ) / m := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm, hab]
  rw [hax] at hj
  have hi : 2/Real.pi*(Real.pi*(h.valMinAbs.natAbs : ℝ)/m) =
      2*(h.valMinAbs.natAbs : ℝ)/m := by field_simp
  rw [hi] at hj
  calc
    4*(h.valMinAbs.natAbs : ℝ)/m = 2*(2*(h.valMinAbs.natAbs : ℝ)/m) := by ring
    _ ≤ 2*|Real.sin x| := mul_le_mul_of_nonneg_left hj (by norm_num)

lemma interval_frequency {m : ℕ} [NeZero m] (a h : ZMod m) {L : ℕ}
    (hL : L ≤ m) (hh : h ≠ 0) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤
      1/(2*(h.valMinAbs.natAbs : ℝ)) := by
  classical
  let z : ℂ := ZMod.stdAddChar (-h)
  let G : ℂ := ∑ j ∈ Finset.range L, z^j
  have hz : ‖z‖ = 1 := char_norm (-h)
  have hA : (0 : ℝ) < h.valMinAbs.natAbs := by
    exact_mod_cast (Int.natAbs_pos.mpr ((ZMod.valMinAbs_eq_zero h).not.mpr hh))
  have hg : G*(z-1) = z^L-1 := geom_sum_mul z L
  have hn : ‖G‖*‖z-1‖ ≤ 2 := by
    calc
      ‖G‖*‖z-1‖ = ‖G*(z-1)‖ := (norm_mul _ _).symm
      _ = ‖z^L-1‖ := congrArg norm hg
      _ ≤ ‖z^L‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  have hb : ‖G‖*(4*(h.valMinAbs.natAbs : ℝ)/m) ≤ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (show
      4*(h.valMinAbs.natAbs : ℝ)/m ≤ ‖z-1‖ from by
        simpa only [z, ZMod.natAbs_valMinAbs_neg] using char_gap (-h)) (norm_nonneg G)) hn
  rw [interval_dft a h hL, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
    char_norm, mul_one]
  change (m : ℝ)⁻¹ * ‖G‖ ≤ 1/(2*(h.valMinAbs.natAbs : ℝ))
  apply (le_div_iff₀ (by positivity : 0 < 2*(h.valMinAbs.natAbs : ℝ))).mpr
  calc
    (m : ℝ)⁻¹*‖G‖*(2*(h.valMinAbs.natAbs : ℝ)) =
      (‖G‖*(4*(h.valMinAbs.natAbs : ℝ)/m))/2 := by ring
    _ ≤ 1 := by linarith

theorem intervalDFTBound443 : IntervalDFTBound := by
  intro m _inst a L hL
  refine ⟨interval_zero a hL, ?_⟩
  intro h hh
  exact le_min (interval_triangle a h hL) (interval_frequency a h hL hh)

end RootcountCPlan

end CopiedInterval443

section CopiedHarmonic443
namespace RootcountCPlan
open scoped BigOperators

lemma multiples_harmonic443 (d N : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.Icc 1 N, if d ∣ k then (d : ℝ)/(k : ℝ) else 0) ≤
      ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ) := by
  classical
  let K := (Finset.Icc 1 N).filter (fun k : ℕ => d ∣ k)
  have hk (k : ℕ) (h : k ∈ K) : 1 ≤ k ∧ k ≤ N ∧ d ∣ k := by
    rcases Finset.mem_filter.mp h with ⟨h1,h2⟩
    exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2, h2⟩
  have hi : Set.InjOn (fun k : ℕ => k/d) K := by
    intro k hk1 l hl1 he
    calc
      k = d*(k/d) := (Nat.mul_div_cancel' (hk k hk1).2.2).symm
      _ = d*(l/d) := congrArg (fun q : ℕ => d*q) he
      _ = l := Nat.mul_div_cancel' (hk l hl1).2.2
  have hs : K.image (fun k : ℕ => k/d) ⊆ Finset.Icc 1 N := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k,hk1,rfl⟩
    have hk1' := hk k hk1
    have hn : k/d ≠ 0 := by
      intro he
      have heq := Nat.mul_div_cancel' hk1'.2.2
      rw [he, mul_zero] at heq
      omega
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,
      le_trans (Nat.div_le_self k d) hk1'.2.1⟩
  calc
    (∑ k ∈ Finset.Icc 1 N, if d ∣ k then (d : ℝ)/(k : ℝ) else 0) =
        ∑ k ∈ K, (d : ℝ)/(k : ℝ) := (Finset.sum_filter _ _).symm
    _ = ∑ j ∈ K.image (fun k : ℕ => k/d), 1/(j : ℝ) := by
      rw [Finset.sum_image hi]
      apply Finset.sum_congr rfl
      intro k hk1
      have he : (k : ℝ) = (d : ℝ)*((k/d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hk k hk1).2.2).symm
      rw [he]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    _ ≤ ∑ j ∈ Finset.Icc 1 N, 1/(j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)

theorem harmonicGCD443 : HarmonicGCD := by
  classical
  intro m N hm
  have hm0 : m ≠ 0 := by omega
  calc
    (∑ k ∈ Finset.Icc 1 N, (Nat.gcd k m : ℝ)/(k : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors,
          if d ∣ k then (d : ℝ)/(k : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro k _hk
      have hg : Nat.gcd k m ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k m, hm0⟩
      have ht := Finset.single_le_sum
        (f := fun d : ℕ => if d ∣ k then (d : ℝ)/(k : ℝ) else 0)
        (by intro d _hd; split_ifs <;> positivity) hg
      simpa only [if_pos (Nat.gcd_dvd_left k m)] using ht
    _ = ∑ d ∈ m.divisors, ∑ k ∈ Finset.Icc 1 N,
          if d ∣ k then (d : ℝ)/(k : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ m.divisors, ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact multiples_harmonic443 d N (Nat.pos_of_mem_divisors hd)
    _ = (m.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 N, 1/(k : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]

end RootcountCPlan

end CopiedHarmonic443

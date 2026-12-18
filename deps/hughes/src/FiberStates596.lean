import EndBijRemaining577

/-! Proof of `EngineEndPlan.FiberStates` (paper lines 940-947), node n86. proof module, unit.
The states with list `G` are reindexed by `x ↦ (P₁ / prodG, P₂)`; `prodG` divides `P₁` because
the primes of `G` are distinct (injectivity of `val`), and primitivity of `(prodG·m, s)` is
`gcd(m,s) = 1` because no prime of `G` divides `s`. -/

namespace Fable596FS
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan

theorem val_prime {X : Data} (q : Site X) : Nat.Prime (val q) :=
  (Finset.mem_filter.mp q.2.2).2

theorem prodG_cast (X : Data) (G : Finset (Site X)) :
    ((prodG X G : ℕ) : ℤ) = ∏ q ∈ G, ((val q : ℕ) : ℤ) := by
  unfold prodG
  exact Nat.cast_prod _ _

theorem prodG_ne_zero (X : Data) (G : Finset (Site X)) : ((prodG X G : ℕ) : ℤ) ≠ 0 := by
  rw [prodG_cast]
  exact Finset.prod_ne_zero_iff.mpr (fun q _ => by exact_mod_cast (val_prime q).ne_zero)

theorem val_dvd_prodG {X : Data} {G : Finset (Site X)} {q : Site X} (hq : q ∈ G) :
    ((val q : ℕ) : ℤ) ∣ ((prodG X G : ℕ) : ℤ) := by
  rw [prodG_cast]
  exact Finset.dvd_prod_of_mem (fun q : Site X => ((val q : ℕ) : ℤ)) hq

theorem prodG_dvd {X : Data} {G : Finset (Site X)}
    (hinj : ∀ q q' : Site X, val q = val q' → q = q')
    {z : ℤ} (h : ∀ q ∈ G, ((val q : ℕ) : ℤ) ∣ z) : ((prodG X G : ℕ) : ℤ) ∣ z := by
  rw [prodG_cast]
  apply Finset.prod_dvd_of_coprime _ h
  intro q _ q' _ hne
  show IsCoprime ((val q : ℕ) : ℤ) ((val q' : ℕ) : ℤ)
  rw [Nat.isCoprime_iff_coprime]
  exact (Nat.coprime_primes (val_prime q) (val_prime q')).mpr (fun hv => hne (hinj q q' hv))

theorem prodG_coprime {X : Data} (G : Finset (Site X)) {s : ℤ}
    (h : ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) : IsCoprime ((prodG X G : ℕ) : ℤ) s := by
  rw [prodG_cast]
  apply IsCoprime.prod_left
  intro q _
  exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp (val_prime q))).mpr (h q)

open Classical in
theorem fiberStates : EngineEndPlan.FiberStates := by
  intro X A M N G F hG hinj hM hN hF
  have hd0 : ((prodG X G : ℕ) : ℤ) ≠ 0 := prodG_ne_zero X G
  rw [← Finset.sum_product' (f := fun m s => if Int.gcd m s = 1 then F m s else 0)]
  refine Finset.sum_bij_ne_zero
    (fun x _ _ => ((posA x).1 / ((prodG X G : ℕ) : ℤ), (posA x).2)) ?_ ?_ ?_ ?_
  · -- the image lies in the box `Icc 1 ⌊2M⌋ × Icc 1 ⌊2N⌋`
    intro x _ hx
    obtain ⟨hm1, hm2, hs1, hs2, -, -, -⟩ := hF _ _ hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hm0 : (0 : ℝ) < (((posA x).1 / ((prodG X G : ℕ) : ℤ) : ℤ) : ℝ) := lt_of_lt_of_le hM hm1
    have hs0 : (0 : ℝ) < (((posA x).2 : ℤ) : ℝ) := lt_of_lt_of_le hN hs1
    have hm0' : 0 < (posA x).1 / ((prodG X G : ℕ) : ℤ) := Int.cast_pos.mp hm0
    have hs0' : 0 < (posA x).2 := Int.cast_pos.mp hs0
    exact ⟨⟨by linarith, Int.le_floor.mpr hm2⟩, ⟨by linarith, Int.le_floor.mpr hs2⟩⟩
  · -- injectivity
    intro x hx _ y hy _ hxy
    have hxG : grpA x = G := (Finset.mem_filter.mp hx).2
    have hyG : grpA y = G := (Finset.mem_filter.mp hy).2
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have hdx : ((prodG X G : ℕ) : ℤ) ∣ (posA x).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hxG] at hq; exact x.2.2 q hq)
    have hdy : ((prodG X G : ℕ) : ℤ) ∣ (posA y).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hyG] at hq; exact y.2.2 q hq)
    have e1 : (posA x).1 = (posA y).1 := by
      rw [← Int.mul_ediv_cancel' hdx, ← Int.mul_ediv_cancel' hdy, h1]
    have epos : posA x = posA y := Prod.ext e1 h2
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext epos
    · exact hxG.trans hyG.symm
  · -- surjectivity onto the support of the right side
    rintro ⟨m, s⟩ _ hg
    have hgcd : Int.gcd m s = 1 := by
      by_contra hc
      exact hg (by simp [hc])
    have hFms : F m s ≠ 0 := by
      intro h0
      exact hg (by simp [h0])
    obtain ⟨-, -, hs1, hs2, hrough, hA1, hA2⟩ := hF m s hFms
    have hcop : IsCoprime ((prodG X G : ℕ) : ℤ) s := prodG_coprime G hrough
    have hprim : Int.gcd (((prodG X G : ℕ) : ℤ) * m) s = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp
        (IsCoprime.mul_left hcop (Int.isCoprime_iff_gcd_eq_one.mpr hgcd))
    have hbox : ((((prodG X G : ℕ) : ℤ) * m, s) : Vec) ∈ boxPts A N := by
      unfold boxPts
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨Int.ceil_le.mpr hA1, Int.le_floor.mpr hA2⟩,
        ⟨Int.ceil_le.mpr hs1, Int.le_floor.mpr hs2⟩⟩, hprim⟩
    let x : AState X A N := ⟨(⟨(((prodG X G : ℕ) : ℤ) * m, s), hbox⟩, G), hG,
      fun q hq => Dvd.dvd.mul_right (val_dvd_prodG hq) m⟩
    have hdiv : (((prodG X G : ℕ) : ℤ) * m) / ((prodG X G : ℕ) : ℤ) = m :=
      Int.mul_ediv_cancel_left m hd0
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · show F ((((prodG X G : ℕ) : ℤ) * m) / ((prodG X G : ℕ) : ℤ)) s ≠ 0
      rw [hdiv]
      exact hFms
    · show ((((prodG X G : ℕ) : ℤ) * m) / ((prodG X G : ℕ) : ℤ), s) = (m, s)
      rw [hdiv]
  · -- the summands agree: `P` primitive forces `gcd(P₁ / prodG, P₂) = 1`
    intro x hx _
    have hxG : grpA x = G := (Finset.mem_filter.mp hx).2
    have hdx : ((prodG X G : ℕ) : ℤ) ∣ (posA x).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hxG] at hq; exact x.2.2 q hq)
    have hprimx : Int.gcd (posA x).1 (posA x).2 = 1 := (Finset.mem_filter.mp x.1.1.2).2
    have hcopx : Int.gcd ((posA x).1 / ((prodG X G : ℕ) : ℤ)) (posA x).2 = 1 := by
      have h1 : IsCoprime (((prodG X G : ℕ) : ℤ) * ((posA x).1 / ((prodG X G : ℕ) : ℤ)))
          (posA x).2 := by
        rw [Int.mul_ediv_cancel' hdx]
        exact Int.isCoprime_iff_gcd_eq_one.mpr hprimx
      exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left_iff.mp h1).2
    dsimp only
    simp only [hcopx, ↓reduceIte]

end Fable596FS

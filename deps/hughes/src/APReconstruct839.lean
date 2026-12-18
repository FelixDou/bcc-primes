import APReduction839
import APFinite839

namespace ArcPointGate839.Reconstruct
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory ArcPointGate839.Reduction
noncomputable section
abbrev Ix (X : Data) := Tup X × Tup X × ℤ × ℤ × ℤ × ℤ

def range6 (X : Data) (M N : ℝ) : Finset (Ix X) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.Icc (1 : ℤ) ⌊2*M⌋ ×ˢ
    (Finset.Icc (1 : ℤ) ⌊2*N⌋ ×ˢ (Finset.Icc (1 : ℤ) ⌊2*M⌋ ×ˢ Finset.Icc (1 : ℤ) ⌊2*N⌋))))

def coord {X : Data} (d e : ℕ) (j : Ix X) : Fin 6 → ℤ :=
  ![(aval j.1 : ℤ), (aval j.2.1 : ℤ), ((j.2.2.1.toNat / d : ℕ) : ℤ),
    j.2.2.2.1, ((j.2.2.2.2.1.toNat / e : ℕ) : ℤ), j.2.2.2.2.2]

theorem coord0 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 0 = (aval j.1 : ℤ) := rfl
theorem coord1 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 1 = (aval j.2.1 : ℤ) := rfl
theorem coord2 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 2 = ((j.2.2.1.toNat / d : ℕ) : ℤ) := rfl
theorem coord3 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 3 = j.2.2.2.1 := rfl
theorem coord4 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 4 = ((j.2.2.2.2.1.toNat / e : ℕ) : ℤ) := rfl
theorem coord5 {X : Data} (d e : ℕ) (j : Ix X) : coord d e j 5 = j.2.2.2.2.2 := rfl

def weight {X : Data} (Y : ℝ) (η0 ψ : ℝ → ℝ) (ν : ℤ) (lam : ℝ)
    (ξ : ℕ → ℂ) (α β : ℤ → ℂ) (j : Ix X) : ℂ :=
  let a := aval j.1
  let b := aval j.2.1
  let m := j.2.2.1
  let kk := j.2.2.2.1
  let r := j.2.2.2.2.1
  let ss := j.2.2.2.2.2
  let t : ℤ := (b : ℤ)*m*kk - (a : ℤ)*r*ss
  sig ξ a * (starRingEnd ℂ) (sig ξ b) *
    ((η0 ((a : ℝ) / Y) * η0 ((b : ℝ) / Y) : ℝ) : ℂ) *
    (α m * (starRingEnd ℂ) (α r) * β kk * (starRingEnd ℂ) (β ss) *
      (ψ (-(((t : ℝ) / Y) / (ν : ℝ))) : ℂ)) *
    Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ))

theorem phase_param (Y lam θ : ℝ) (q : ℕ) (h' ν : ℤ)
    (hθ : θ = (h' : ℝ) / q + lam / Y) (t a b : ℤ) :
    Complex.exp (2 * Real.pi * I * (θ : ℂ) * ((t - ν * (a - b) : ℤ) : ℂ)) =
      Complex.exp (2 * Real.pi * I * (((h' : ℝ) * (t - ν*(a-b)) / q : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((lam * t / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * (((ν : ℝ) * lam * b / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * I * ((-(ν : ℝ) * lam * a / Y : ℝ) : ℂ)) := by
  rw [hθ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem polynomial (hsplit : S0Split) (q : ℕ) (hq : 1 ≤ q) (h' ν : ℤ)
    (X : Data) (j : Ix X) (hm : 1 ≤ j.2.2.1) (hr : 1 ≤ j.2.2.2.2.1) :
    ArcPointGate839.Char.integerPhase h' ν (s0Part q j.2.2.1.toNat) (s0Part q j.2.2.2.2.1.toNat)
      (coord (s0Part q j.2.2.1.toNat) (s0Part q j.2.2.2.2.1.toNat) j) =
      h' * ((aval j.2.1 : ℤ) * j.2.2.1 * j.2.2.2.1 -
        (aval j.1 : ℤ) * j.2.2.2.2.1 * j.2.2.2.2.2 - ν * ((aval j.1 : ℤ) - aval j.2.1)) := by
  have hdm : ((s0Part q j.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) = j.2.2.1 := by
    have h := ((hsplit q hq).1 j.2.2.1.toNat (by omega)).2.2.2.2.2.1
    have hc : ((s0Part q j.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) = (j.2.2.1.toNat : ℤ) := by exact_mod_cast h
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ j.2.2.1)] using hc
  have hdr : ((s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) = j.2.2.2.2.1 := by
    have h := ((hsplit q hq).1 j.2.2.2.2.1.toNat (by omega)).2.2.2.2.2.1
    have hc : ((s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) *
      ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) = (j.2.2.2.2.1.toNat : ℤ) := by exact_mod_cast h
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ j.2.2.2.2.1)] using hc
  change h' * ((aval j.2.1 : ℤ) * (s0Part q j.2.2.1.toNat : ℤ) *
    ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ) * j.2.2.2.1 -
    (aval j.1 : ℤ) * (s0Part q j.2.2.2.2.1.toNat : ℤ) *
    ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ) * j.2.2.2.2.2 -
    ν * ((aval j.1 : ℤ) - aval j.2.1)) = _
  calc
    _ = h' * ((aval j.2.1 : ℤ) *
        ((s0Part q j.2.2.1.toNat : ℤ) * ((j.2.2.1.toNat / s0Part q j.2.2.1.toNat : ℕ) : ℤ)) * j.2.2.2.1 -
        (aval j.1 : ℤ) * ((s0Part q j.2.2.2.2.1.toNat : ℤ) *
          ((j.2.2.2.2.1.toNat / s0Part q j.2.2.2.2.1.toNat : ℕ) : ℤ)) * j.2.2.2.2.2 -
        ν * ((aval j.1 : ℤ) - aval j.2.1)) := by ring
    _ = _ := by rw [hdm, hdr]

theorem reconstruction (hsplit : S0Split) (hce : CharExpand) : Reconstruction := by
  classical
  intro X Y M N η0 ψ ν lam θ q h' ξ α β hY hM hN hν hq hθ htuple hβunit
  let J := range6 X M N
  let n : Ix X → ℕ := fun j => j.2.2.1.toNat
  let r : Ix X → ℕ := fun j => j.2.2.2.2.1.toNat
  let W : Ix X → ℂ := weight Y η0 ψ ν lam ξ α β
  have hmem (j : Ix X) (hj : j ∈ J) :
      j.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ j.2.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ ∧
      j.2.2.2.2.1 ∈ Finset.Icc (1 : ℤ) ⌊2*M⌋ ∧ j.2.2.2.2.2 ∈ Finset.Icc (1 : ℤ) ⌊2*N⌋ := by
    simpa only [J, range6, Finset.mem_product, Finset.mem_univ, true_and] using hj
  have hn (j : Ix X) (hj : j ∈ J) : 1 ≤ n j ∧ n j ≤ ⌊2*M⌋₊ :=
    ArcPointGate839.Split.integer_range M hM.le _ (hmem j hj).1
  have hr (j : Ix X) (hj : j ∈ J) : 1 ≤ r j ∧ r j ≤ ⌊2*M⌋₊ :=
    ArcPointGate839.Split.integer_range M hM.le _ (hmem j hj).2.2.1
  have hu (j : Ix X) (hj : j ∈ J) (hW : W j ≠ 0) (l : Fin 6) :
      IsUnit (coord (s0Part q (n j)) (s0Part q (r j)) j l : ZMod q) := by
    have hβk : β j.2.2.2.1 ≠ 0 := by
      intro hz
      apply hW
      simp [W, weight, hz]
    have hβs : β j.2.2.2.2.2 ≠ 0 := by
      intro hz
      apply hW
      simp [W, weight, hz]
    have hku : IsUnit (j.2.2.2.1 : ZMod q) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) (Int.toNat_of_nonneg (hβunit _ hβk).1)
      rw [← hh]
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (hβunit _ hβk).2
    have hsu : IsUnit (j.2.2.2.2.2 : ZMod q) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) (Int.toNat_of_nonneg (hβunit _ hβs).1)
      rw [← hh]
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (hβunit _ hβs).2
    have hmcu := ((hsplit q hq).1 (n j) (hn j hj).1).2.2.2.1
    have hrcu := ((hsplit q hq).1 (r j) (hr j hj).1).2.2.2.1
    fin_cases l
    · change IsUnit (((aval j.1 : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (htuple j.1)
    · change IsUnit (((aval j.2.1 : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr (htuple j.2.1)
    · change IsUnit (((n j / s0Part q (n j) : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr hmcu
    · change IsUnit (j.2.2.2.1 : ZMod q)
      exact hku
    · change IsUnit (((r j / s0Part q (r j) : ℕ) : ℤ) : ZMod q)
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime _ _).mpr hrcu
    · change IsUnit (j.2.2.2.2.2 : ZMod q)
      exact hsu
  obtain ⟨S, c, hcard, hc, hsum⟩ := ArcPointGate839.Finite.reconstruct_finite hce hsplit J q ⌊2*M⌋₊ hq h' ν
    n r coord W hn hr hu
  refine ⟨S, c, hcard, hc, ?_⟩
  have hflat : G X Y M N η0 ψ ν ξ α β θ =
      ((∏ i : Fin X.K, Vb X i ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ j ∈ J, W j * Complex.exp (2 * Real.pi * I *
        (((ArcPointGate839.Char.integerPhase h' ν (s0Part q (n j)) (s0Part q (r j))
          (coord (s0Part q (n j)) (s0Part q (r j)) j) : ℤ) : ℝ) / q : ℝ)) := by
    unfold G
    congr 1
    simp only [J, range6, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro kk hk
    apply Finset.sum_congr rfl
    intro rr hrr
    apply Finset.sum_congr rfl
    intro ss hs
    dsimp only [W, weight, n, r]
    rw [polynomial hsplit q hq h' ν X (a,b,m,kk,rr,ss)
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hrr).1]
    rw [phase_param Y lam θ q h' ν hθ]
    push_cast
    ring
  have hterm (d e : ℕ) (χ : Fin 6 → DirichletCharacter ℂ q) :
      sixTerm X Y M N η0 ψ ν lam q d e χ ξ α β =
        ∑ j ∈ J, if (d ∣ n j ∧ Nat.Coprime (n j / d) q) ∧
            (e ∣ r j ∧ Nat.Coprime (r j / e) q) then
          W j * ∏ l : Fin 6, χ l (coord d e j l : ZMod q) else 0 := by
    unfold sixTerm
    simp only [J, range6, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro kk hk
    apply Finset.sum_congr rfl
    intro rr hrr
    apply Finset.sum_congr rfl
    intro ss hs
    dsimp only [W, weight, n, r]
    rw [ArcPointGate839.Phase.prod_six]
    by_cases hc : d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q ∧ e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q
    · have hc' : (d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q) ∧ (e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q) := by tauto
      rw [ite_eq_left hc, ite_eq_left hc']
      simp only [coord0, coord1, coord2, coord3, coord4, coord5, Int.cast_natCast]
      push_cast
      ring
    · have hc' : ¬ ((d ∣ m.toNat ∧ Nat.Coprime (m.toNat/d) q) ∧ (e ∣ rr.toNat ∧ Nat.Coprime (rr.toNat/e) q)) := by tauto
      rw [ite_eq_right hc, ite_eq_right hc']
      ring
  rw [hflat, hsum]
  simp_rw [← hterm]

end
end ArcPointGate839.Reconstruct

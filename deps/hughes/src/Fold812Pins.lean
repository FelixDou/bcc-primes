import ArcsFoldPins

/-! unit : port of the local proof of the step-1 pins (n63, Rev790Pins.lean, sha256 57cf847c...)
to the frozen pins of the top-level audit-approved re-cut, `ArcsFold.ArcsMJPins.Pins` (ArcsFoldPins.lean, sha256 66c902c4..., n74).
Imports only `ArcsFoldPins` (closure: ArcsFoldTargets, ArcsFoldDefs and the retained DirtyDefs, DirtyGen, CountDefs,
RegDefs, plus Mathlib). The proof bodies are n63's; only the opened namespaces (`ArcsFold.*`; the retained `Count`
for the fixture, whose structure types `ArcsFold` aliases) and the declaration namespaces (`Fold812*`) are new.
Local file; not submitted to the gate. -/

open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ ArcsFold.ArcsMJPins Count

namespace Fold812

/-- The `C^∞` order is strictly below the analytic order `⊤ : WithTop ℕ∞`. -/
theorem smooth_ne_analytic : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ (⊤ : WithTop ℕ∞) := WithTop.coe_ne_top
theorem smooth_lt_analytic : ((⊤ : ℕ∞) : WithTop ℕ∞) < (⊤ : WithTop ℕ∞) := WithTop.coe_lt_top _

/-- The short form `(⊤ : ℕ∞)` in the target shapes is the coerced `C^∞` order (definitional, by `Iff.rfl`). -/
theorem short_form_is_coe (f : ℝ → ℝ) : ContDiff ℝ (⊤ : ℕ∞) f ↔ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := Iff.rfl

/-! ### A `Data` with one band `{3, 5}` (own construction). -/

def fixPos : PositionSet 0 where
  points := {e1}
  primitive := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    show Int.gcd (1 : ℤ) 0 = 1
    rfl
  root_mem := Finset.mem_singleton_self _
  ratio_bounds := by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    simp only [tau, e1]
    norm_num

def fixW : CompanionChoice fixPos where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    have hz' : z = e1 := Finset.mem_singleton.mp hz
    subst hz'
    show det e1 (0, 1) = 1
    rfl

def fixData : Data := ⟨1, 0, fun _ => {3, 5}, fun _ => 0, 0, fixPos, fixW⟩

theorem blFixture : BlFixture := ⟨fixData, rfl, fun _ => rfl⟩

/-! ### The explicit value `BlValue`, proved from the definition of `Bl`. -/

theorem exp_three_quarters :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4)) = -Complex.I := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4) =
      (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

theorem exp_five_quarters :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((5 : ℂ) / 4)) = Complex.I := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((5 : ℂ) / 4) =
      2 * (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

theorem blValue : BlValue := by
  intro X hK hband
  obtain ⟨K, J, band, w, ρ0, Zz, W⟩ := X
  simp only at hK hband
  subst hK
  set X : Data := ⟨1, J, band, w, ρ0, Zz, W⟩ with hXdef
  have hP : P X 0 = {3, 5} := by
    show (band 0).filter Nat.Prime = {3, 5}
    rw [hband 0]
    decide
  have hV : Vb X 0 = 1 / 3 + 1 / 5 := by
    unfold Vb
    rw [hP, Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    norm_num
  -- the sum over `Tup X` is the sum over the primes of the single band
  have hsum : ∀ f : ℕ → ℂ, (∑ b : Tup X, f (aval b)) = f 3 + f 5 := by
    intro f
    let e : Tup X ≃ {p : ℕ // p ∈ P X 0} := Equiv.piUnique (fun i : Fin 1 => {p : ℕ // p ∈ P X i})
    rw [Fintype.sum_equiv e _ (fun p : {p : ℕ // p ∈ P X 0} => f p.1)]
    · rw [← Finset.sum_subtype (P X 0) (fun _ => Iff.rfl) f, hP,
        Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    · intro b
      have hb : aval b = (b 0).1 := Fin.prod_univ_one (fun i : Fin 1 => (b i).1)
      rw [hb]
      rfl
  unfold Bl
  rw [hsum (fun n : ℕ => sig (fun p : ℕ => if p = 3 then 1 else 2) n *
      (((fun y : ℝ => y) ((n : ℝ) / 1) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * (n : ℝ) / 1 : ℝ) : ℂ)) *
      ((n : ℕ) : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I))]
  rw [Fin.prod_univ_one, hV]
  simp only [sig, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors, Finset.prod_singleton]
  have e3 : Complex.exp (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((3 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      -Complex.I := by
    rw [show (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((3 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4) by push_cast; ring]
    exact exp_three_quarters
  have e5 : Complex.exp (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((5 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      Complex.I := by
    rw [show (2 * Real.pi * Complex.I * (((1 / 4 : ℝ) * ((5 : ℕ) : ℝ) / 1 : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((5 : ℂ) / 4) by push_cast; ring]
    exact exp_five_quarters
  rw [e3, e5]
  simp only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one]
  push_cast
  field_simp
  ring_nf

/-! ### `BlEmpty`: no prime in some band gives an empty `Tup X`. -/

theorem blEmpty : BlEmpty := by
  intro X Y η μ ρ t ⟨i, hi⟩
  have hE : IsEmpty (Tup X) := ⟨fun b => by
    have h := (b i).2
    simp only [P, Finset.mem_filter] at h
    exact hi _ h.1 h.2⟩
  unfold Bl
  rw [Fintype.sum_empty, mul_zero]

/-! ### `SigConjChar` (squarefree `n`, any Dirichlet character, any modulus). -/

theorem sigConjChar : SigConjChar := by
  intro q χ ξ n hn
  unfold sig
  rw [Finset.prod_mul_distrib, map_prod (starRingEnd ℂ)]
  congr 1
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  rw [Nat.cast_prod, map_prod χ]

theorem sigMul : SigMul := by
  refine ⟨fun ρ p1 p2 h1 h2 hne => ?_, fun ρ => ?_⟩
  · unfold sig
    rw [Nat.primeFactors_mul h1.ne_zero h2.ne_zero, h1.primeFactors, h2.primeFactors,
      Finset.prod_union (Finset.disjoint_singleton.mpr hne), Finset.prod_singleton, Finset.prod_singleton]
  · simp [sig]

theorem qpDef : QpDef := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

end Fold812



/-! The required cutoff pins `EtaNV`, `PsiNV`, proved from the bump definitions (n63's proofs). -/
open ArcsFold.ArcsMJ ArcsFold.ArcsMJPins

namespace Fold812Cut

theorem etaNV_pin : EtaNV := by
  unfold EtaNV etaNV
  set f : ContDiffBump (5 / 2 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩ with hf
  refine ⟨f.contDiff, ?_, ?_, ?_, ?_⟩
  · intro y hy
    apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist y (5 / 2)
    rw [Real.dist_eq]
    rcases hy with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist (1 : ℝ) (5 / 2)
    rw [Real.dist_eq]; norm_num [abs_of_neg]
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |(2 : ℝ) - 5 / 2| ≤ 1
    norm_num [abs_of_neg]
  · apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist (4 : ℝ) (5 / 2)
    rw [Real.dist_eq]; norm_num

theorem psiNV_pin : PsiNV := by
  unfold PsiNV psiNV
  set f : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩ with hf
  refine ⟨f.contDiff, f.hasCompactSupport, ?_, ?_, ?_⟩
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |(0 : ℝ) - 0| ≤ 4
    norm_num
  · apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |(4 : ℝ) - 0| ≤ 4
    norm_num
  · apply f.zero_of_le_dist
    show (5 : ℝ) ≤ dist (5 : ℝ) 0
    rw [Real.dist_eq]; norm_num

end Fold812Cut



/-! The added pins of ArcsFoldPins, proved from the definitions (n63's proofs). -/
open ArcsFold.Dirty ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMJ ArcsFold.ArcsMJPins

namespace Fold812More

theorem sigEdge : SigEdge := by
  refine ⟨fun ρ p hp => ⟨?_, ?_⟩, fun ρ => ?_⟩
  · simp [sig, hp.primeFactors]
  · simp [sig, Nat.primeFactors_prime_pow (by norm_num : (2 : ℕ) ≠ 0) hp]
  · simp [sig]

theorem charOff : CharOff := by
  intro q χ n h
  apply χ.map_nonunit
  rwa [ZMod.isUnit_iff_coprime]

theorem etaNVMore : EtaNVMore := by
  unfold EtaNVMore etaNV
  set f : ContDiffBump (5 / 2 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩ with hf
  refine ⟨?_, fun y => ⟨f.nonneg, f.le_one⟩, ?_, f.contDiff, ?_, fun y => ?_⟩
  · intro y h1 h4
    apply f.pos_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq]
    show |y - 5 / 2| < 3 / 2
    rw [abs_lt]; constructor <;> linarith
  · intro y h1 h2
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |y - 5 / 2| ≤ 1
    rw [abs_le]; constructor <;> linarith
  · intro y hy
    apply f.zero_of_le_dist
    show (3 / 2 : ℝ) ≤ dist y (5 / 2)
    rw [Real.dist_eq]
    rcases hy with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg f.nonneg]; exact f.le_one

theorem psiNVMore : PsiNVMore := by
  unfold PsiNVMore psiNV
  set f : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩ with hf
  refine ⟨?_, ?_, fun x => ⟨f.nonneg, f.le_one⟩, f.contDiff, f.hasCompactSupport⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hx
  · intro x hx
    apply f.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    exact hx

theorem natcpow (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ((n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by norm_cast,
    ← Complex.ofReal_log (by positivity)]
  congr 1
  push_cast
  ring

theorem blValueT : BlValueT := by
  intro X hK hband t
  obtain ⟨K, J, band, w, ρ0, Zz, W⟩ := X
  simp only at hK hband
  subst hK
  set X : Data := ⟨1, J, band, w, ρ0, Zz, W⟩ with hXdef
  have hP : P X 0 = {3, 5} := by
    show (band 0).filter Nat.Prime = {3, 5}
    rw [hband 0]
    decide
  have hV : Vb X 0 = 1 / 3 + 1 / 5 := by
    unfold Vb
    rw [hP, Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    norm_num
  have hsum : ∀ f : ℕ → ℂ, (∑ b : Tup X, f (aval b)) = f 3 + f 5 := by
    intro f
    let e : Tup X ≃ {p : ℕ // p ∈ P X 0} := Equiv.piUnique (fun i : Fin 1 => {p : ℕ // p ∈ P X i})
    rw [Fintype.sum_equiv e _ (fun p : {p : ℕ // p ∈ P X 0} => f p.1)]
    · rw [← Finset.sum_subtype (P X 0) (fun _ => Iff.rfl) f, hP,
        Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5)]
    · intro b
      have hb : aval b = (b 0).1 := Fin.prod_univ_one (fun i : Fin 1 => (b i).1)
      rw [hb]
      rfl
  unfold Bl
  rw [hsum (fun n : ℕ => sig (fun _ : ℕ => (1 : ℂ)) n *
      (((fun y : ℝ => y) ((n : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((0 : ℝ) * (n : ℝ) / 2 : ℝ) : ℂ)) *
      ((n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I))]
  rw [Fin.prod_univ_one, hV, natcpow 3 (by norm_num) t, natcpow 5 (by norm_num) t]
  simp only [sig, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors, Finset.prod_singleton,
    zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul]
  push_cast
  ring

end Fold812More



theorem Fold812Pins.pins : ArcsFold.ArcsMJPins.Pins :=
  ⟨Fold812.sigMul, Fold812More.sigEdge, Fold812.sigConjChar, Fold812More.charOff,
    Fold812.qpDef, Fold812Cut.etaNV_pin, Fold812More.etaNVMore, Fold812Cut.psiNV_pin,
    Fold812More.psiNVMore, Fold812.blValue, Fold812More.blValueT, Fold812.blFixture,
    Fold812.blEmpty⟩


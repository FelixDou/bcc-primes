import CountT1

/-! Proof of the frozen target `Count.T1` (node n4), from the frozen `CountDefs`/`CountT1`.
Representation: h := det z' w, a ring identity using det z w = 1, then linearity of tau
and tau z ≠ 0 (forced by the diagonal ratio bound). CountBound: Bezout gives w; the map
z' ↦ det z' w is injective on the fibre and lands in Icc ⌈c⌉ (⌈c⌉+15), c = 1/16 - j r. -/

namespace Count
namespace T1Pf

theorem smul_mk' (j a b : ℤ) : (j • ((a, b) : Vec)) = (j * a, j * b) := rfl

theorem tau_e1' (rho : ℝ) : tau rho e1 = 1 := by simp [tau, e1]

theorem tau_ne {rho : ℝ} (P : PositionSet rho) {z : Vec} (hz : z ∈ P.points) :
    tau rho z ≠ 0 := by
  intro h0
  have h := (P.ratio_bounds z hz z hz).1
  rw [h0, div_zero] at h
  norm_num at h

theorem vec_rep (z w z' : Vec) (hw : det z w = 1) :
    z' = (det z z') • w + (det z' w) • z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  obtain ⟨x, y⟩ := z'
  simp only [det] at hw ⊢
  rw [smul_mk', smul_mk', Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · linear_combination (-x) * hw
  · linear_combination (-y) * hw

theorem tau_lin (rho : ℝ) (j h : ℤ) (w z : Vec) :
    tau rho (j • w + h • z) = (j : ℝ) * tau rho w + (h : ℝ) * tau rho z := by
  obtain ⟨c, d⟩ := w
  obtain ⟨a, b⟩ := z
  rw [smul_mk', smul_mk', Prod.mk_add_mk]
  simp only [tau]
  push_cast
  ring

theorem scalar_rep {rho : ℝ} (P : PositionSet rho) {z : Vec} (hz : z ∈ P.points)
    (w z' : Vec) (hw : det z w = 1) :
    (det z' w : ℝ) + (det z z' : ℝ) * r rho z w = tau rho z' / tau rho z := by
  have hne := tau_ne P hz
  have hv := vec_rep z w z' hw
  have ht : tau rho z' = (det z z' : ℝ) * tau rho w + (det z' w : ℝ) * tau rho z := by
    have := tau_lin rho (det z z') (det z' w) w z
    rw [← hv] at this
    exact this
  rw [ht]
  unfold r
  field_simp
  ring

theorem representation : Representation := by
  intro rho P z hz w hw j z' hz' hj
  subst hj
  exact ⟨det z' w, vec_rep z w z' hw, scalar_rep P hz w z' hw⟩

theorem count_bound : CountBound := by
  intro rho P z hz j
  obtain ⟨w, hw⟩ : ∃ w : Vec, det z w = 1 := by
    refine ⟨(-(Int.gcdB z.1 z.2), Int.gcdA z.1 z.2), ?_⟩
    have h := Int.gcd_eq_gcd_ab z.1 z.2
    have hp : Int.gcd z.1 z.2 = 1 := P.primitive z hz
    rw [hp, Nat.cast_one] at h
    simp only [det]
    linear_combination -h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / 16 - (j : ℝ) * r rho z w := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈c⌉ := ⟨_, rfl⟩
  have key : ∀ z' ∈ detFiber P z j, det z' w ∈ Finset.Icc m (m + 15) := by
    intro z' hz'
    simp only [detFiber, Finset.mem_filter] at hz'
    obtain ⟨hz'P, hj⟩ := hz'
    have hrep := scalar_rep P hz w z' hw
    rw [hj] at hrep
    have hb := P.ratio_bounds z hz z' hz'P
    rw [Finset.mem_Icc]
    constructor
    · rw [hm, Int.ceil_le]
      linarith [hb.1]
    · have h1 : c ≤ (m : ℝ) := by rw [hm]; exact Int.le_ceil c
      have h3 : ((det z' w : ℤ) : ℝ) - (m : ℝ) < 16 := by linarith [hb.2]
      have h4 : det z' w - m < 16 := by exact_mod_cast h3
      omega
  have inj : Set.InjOn (fun z' => det z' w) (detFiber P z j : Set Vec) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, detFiber, Finset.mem_filter] at hx hy
    simp only at hxy
    rw [vec_rep z w x hw, vec_rep z w y hw, hx.2, hy.2, hxy]
  calc (detFiber P z j).card ≤ (Finset.Icc m (m + 15)).card :=
        Finset.card_le_card_of_injOn _ (fun x hx => key x hx) inj
    _ = 16 := by
        rw [Int.card_Icc]
        omega

theorem t1_holds : T1 := ⟨representation, count_bound⟩

end T1Pf
end Count

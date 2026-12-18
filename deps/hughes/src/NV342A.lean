import Align324

/-!
# C3NonVac (n31), part A: the planned data, `BandHyp`, and the paper's `Good` on two states.

Data: `K = 1`, `J = 0`, band `{11, 13}`, `w = 0`, `ρ = 1/2`, `Zz = {(1,0), (1,-2)}`, companion `(0,1)` for
both positions. Kernel: n39's `Rev324.kW` (`Y = 8`, `d0 = 1`, `η = 1_[1,4]`, `ψ1 = CompactWitness.psi`,
`cmp = cmpM1 1 1 8`). States `s = (e1, {11})`, `t = ((1,-2), {13})`.
-/

open Reg Count

namespace NV342

/-- The planned positions. -/
def pts : Finset Vec := {(1, 0), (1, -2)}

lemma mem_pts {z : Vec} (hz : z ∈ pts) : z = (1, 0) ∨ z = (1, -2) := by
  simpa [pts] using hz

noncomputable def Zz : PositionSet ((1 : ℝ) / 2) where
  points := pts
  primitive := by
    intro z hz
    rcases mem_pts hz with rfl | rfl <;> (unfold Primitive; decide)
  root_mem := by simp [pts, e1]
  ratio_bounds := by
    intro z hz z' hz'
    rcases mem_pts hz with rfl | rfl <;> rcases mem_pts hz' with rfl | rfl <;> norm_num [tau]

@[simp] lemma Zz_points : Zz.points = pts := rfl

noncomputable def W : CompanionChoice Zz where
  w := fun _ => (0, 1)
  det_one := by
    rintro ⟨z, hz⟩
    rcases mem_pts hz with rfl | rfl <;> simp [det]

noncomputable def X : Dirty.Data where
  K := 1
  J := 0
  band := fun _ => {11, 13}
  w := fun _ => 0
  ρ := (1 : ℝ) / 2
  Zz := Zz
  W := W

def i0 : Fin X.K := ⟨0, Nat.zero_lt_one⟩

lemma fin_eq (i : Fin X.K) : i = i0 := by
  apply Fin.ext
  have hi : i.val < 1 := i.2
  show i.val = 0
  omega

lemma mem11 : (11 : ℕ) ∈ Dirty.P X i0 := by
  simp only [Dirty.P, Finset.mem_filter]
  exact ⟨by simp [X], by norm_num⟩

lemma mem13 : (13 : ℕ) ∈ Dirty.P X i0 := by
  simp only [Dirty.P, Finset.mem_filter]
  exact ⟨by simp [X], by norm_num⟩

def site11 : (Dirty.setup X).S := (⟨i0, ⟨11, mem11⟩⟩ : Dirty.Site X)
def site13 : (Dirty.setup X).S := (⟨i0, ⟨13, mem13⟩⟩ : Dirty.Site X)

lemma site_ne : site11 ≠ site13 := by
  intro h
  have := congrArg (fun q : Dirty.Site X => q.2.1) h
  simp [site11, site13] at this

lemma isG_single (q : (Dirty.setup X).S) : IsG (Dirty.setup X) ({q} : Finset (Dirty.setup X).S) := by
  intro i
  have hq : (Dirty.setup X).band q = i := (fin_eq _).trans (fin_eq i).symm
  rw [Finset.filter_singleton, if_pos hq, Finset.card_singleton]
  rfl

/-- The position `(1,-2)`. -/
def posT : X.Zz.Pos := ⟨(1, -2), by simp [X, pts]⟩

noncomputable def s : State (Dirty.setup X) :=
  ⟨(((Dirty.setup X).root : X.Zz.Pos), ({site11} : Finset (Dirty.setup X).S)), isG_single site11⟩

noncomputable def t : State (Dirty.setup X) :=
  ⟨((posT : X.Zz.Pos), ({site13} : Finset (Dirty.setup X).S)), isG_single site13⟩

lemma grp_s : grp s = ({site11} : Finset (Dirty.setup X).S) := rfl
lemma grp_t : grp t = ({site13} : Finset (Dirty.setup X).S) := rfl
lemma pos_s : (pos s).1 = e1 := rfl
lemma pos_t : (pos t).1 = (1, -2) := rfl

lemma inter_st : grp s ∩ grp t = ∅ := by
  rw [grp_s, grp_t]
  exact Finset.singleton_inter_of_notMem (by simpa using site_ne)

lemma joined_st : Joined (Dirty.setup X) s t := by
  intro i
  rw [inter_st]
  rfl

/-- With `K = 1`, `J = 0`, a singleton `G` has the single omission product `1`. -/
lemma omission_one {G : Finset (Dirty.Site X)} (q : Dirty.Site X) (hG : G = {q}) {Dd : ℕ}
    (h : Dirty.IsOmission X G Dd) : Dd = 1 := by
  obtain ⟨o, ho, rfl⟩ := h
  have hsub : G ⊆ Finset.univ.image o := by
    intro p hp
    rw [hG, Finset.mem_singleton] at hp
    have h0 := (ho i0).1
    rw [hG, Finset.mem_singleton] at h0
    exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, h0.trans hp.symm⟩
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.prod_empty]

lemma rpow_lt_two : (8 : ℝ) ^ (0.2 : ℝ) < 2 := by
  have h8 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num)]
  calc (2 : ℝ) ^ ((3 : ℝ) * 0.2) < 2 ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

lemma rpow_lt_quarter : (8 : ℝ) ^ (-0.7 : ℝ) < 1 / 4 := by
  have h8 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num)]
  calc (2 : ℝ) ^ ((3 : ℝ) * -0.7) < 2 ^ (-2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 1 / 4 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        norm_num

/-- Test1 for a singleton state whose lift is at distance at least `1/4` from the integers. -/
lemma test1_of (u : State (Dirty.setup X)) (q : (Dirty.setup X).S) (hu : grp u = {q})
    (hr : (1 / 4 : ℝ) ≤ Dirty.dZ (Dirty.rz X u)) : Dirty.Test1 X Rev324.kW u := by
  intro Dd hD _ _ ℓ hℓ1 hℓ2
  have hD1 : Dd = 1 := omission_one q hu hD
  subst hD1
  have hℓ2' : (ℓ : ℝ) ≤ (8 : ℝ) ^ (0.2 : ℝ) := hℓ2
  have hℓ : ℓ = 1 := by
    have h2 : (ℓ : ℝ) < 2 := lt_of_le_of_lt hℓ2' rpow_lt_two
    have h2' : ℓ < 2 := by exact_mod_cast h2
    omega
  subst hℓ
  show (8 : ℝ) ^ (-0.7 : ℝ) < Dirty.dZ (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * Dirty.rz X u)
  simp only [Nat.cast_one, one_mul]
  exact lt_of_lt_of_le rpow_lt_quarter hr

/-- Test2 holds for a singleton state when `K = 1`: every `Z` is the empty product and the only omission
product is `1`, so `DZ = D'Z'` always and `E = ∅` works. -/
lemma test2_of (u : State (Dirty.setup X)) (q : (Dirty.setup X).S) (hu : grp u = {q}) :
    Dirty.Test2 X u := by
  intro I hI
  refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
  · rw [Finset.sum_empty]
    exact (Real.exp_pos _).le
  · intro x _ _ Dd Dd' hD hD' y hy y' hy' hne
    exfalso
    apply hne
    rw [omission_one q hu hD, omission_one q hu hD']
    have hone : ∀ z ∈ Dirty.ZTuples X I (I.max' hI), ∀ i, z i = 1 := by
      intro z hz i
      have hzi := Fintype.mem_piFinset.mp hz i
      have hi : i = I.max' hI := (fin_eq i).trans (fin_eq _).symm
      rw [if_neg (fun h => h.2 hi)] at hzi
      simpa using hzi
    rw [Finset.prod_eq_one (fun i _ => hone y hy i), Finset.prod_eq_one (fun i _ => hone y' hy' i)]

lemma rz_s : Dirty.rz X s = -(1 / 2) := by
  simp [Dirty.rz, Count.r_z, Count.r, Count.w_z, Count.tau, X, W, s, pos, Dirty.setup, e1]

lemma rz_t : Dirty.rz X t = -(1 / 4) := by
  simp [Dirty.rz, Count.r_z, Count.r, Count.w_z, Count.tau, X, W, t, pos, posT]
  norm_num

lemma dZ_half : Dirty.dZ (-(1 / 2)) = 1 / 2 := by
  unfold Dirty.dZ
  rw [round_eq_zero_iff.mpr (by constructor <;> norm_num)]
  norm_num

lemma dZ_quarter : Dirty.dZ (-(1 / 4)) = 1 / 4 := by
  unfold Dirty.dZ
  rw [round_eq_zero_iff.mpr (by constructor <;> norm_num)]
  norm_num

lemma good_s : Dirty.Good X Rev324.kW s :=
  ⟨test1_of s site11 grp_s (by have h := dZ_half; rw [rz_s]; linarith), test2_of s site11 grp_s⟩

lemma good_t : Dirty.Good X Rev324.kW t :=
  ⟨test1_of t site13 grp_t (by have h := dZ_quarter; rw [rz_t]; linarith), test2_of t site13 grp_t⟩

lemma bandHyp : Dirty.BandHyp X := by
  refine ⟨?_, ?_⟩
  · intro i p hp
    have hp' : p = 11 ∨ p = 13 := by simpa [X] using hp
    have hw : X.w i = 0 := rfl
    rw [hw, Real.exp_zero]
    rcases hp' with rfl | rfl <;> norm_num
  · intro i j hij
    exact absurd ((fin_eq i).trans (fin_eq j).symm) hij

lemma v0_le (i : Fin X.K) : (1 / 13 : ℝ) ≤ Dirty.Vb X i := by
  have hi := fin_eq i
  subst hi
  unfold Dirty.Vb
  have h := Finset.single_le_sum (f := fun p : ℕ => (1 : ℝ) / p)
    (fun p _ => by positivity) mem13
  simpa using h

lemma logf_le (i : Fin X.K) : Real.log 1 ≤ X.w i := by
  rw [Real.log_one]; exact le_of_eq rfl

end NV342

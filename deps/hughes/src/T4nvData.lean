import T4nvCmp

/-! Witness data for `Dirty.T4NonVac`.
* `X0 : Data`: `K = J = 1`, band `{211, 223, 227}`, `w = log 200`, `ρ = -1/8`,
 `Zz = {e1, zu}` with `zu = (447,-3568)`, companions `(0,1)` and `(-56,447)`.
* `k0 : Kern`: `Y = d0 = 128`, `η ≡ 1`, `ψ1 = 1_{|x| ≤ 4}`, `cmp = cmpM1 1 1 128`.
* the sites `s211, s223, s227`, the states `stT = (e1, {211,223})`, `stS = (zu, {223,227})`.
Imports the frozen chain by name (through `T4nvCmp`); no frozen definition is restated. -/

namespace Dirty
namespace T4nv

open Reg Count

def zu : Vec := (447, -3568)

def pts : Finset Vec := {e1, zu}

theorem mem_pts {z : Vec} (h : z ∈ pts) : z = e1 ∨ z = zu := by
  simpa [pts] using h

theorem zu_ne_e1 : zu ≠ e1 := by decide

theorem tau_pts (z : Vec) (h : z ∈ pts) : tau (-1/8 : ℝ) z = 1 := by
  rcases mem_pts h with rfl | rfl <;> norm_num [tau, e1, zu]

def Zz0 : PositionSet (-1/8 : ℝ) where
  points := pts
  primitive := by
    intro z hz
    rcases mem_pts hz with rfl | rfl
    · norm_num [Primitive, e1]
    · norm_num [Primitive, zu]
  root_mem := by simp [pts]
  ratio_bounds := by
    intro z hz z' hz'
    rw [tau_pts z hz, tau_pts z' hz']
    norm_num

def wfun (z : Zz0.Pos) : Vec := if z.1 = e1 then (0, 1) else (-56, 447)

def W0 : CompanionChoice Zz0 where
  w := wfun
  det_one := by
    rintro ⟨z, hz⟩
    rcases mem_pts hz with rfl | rfl
    · simp [wfun, det, e1]
    · show det zu (if zu = e1 then (0, 1) else (-56, 447)) = 1
      simp only [zu_ne_e1, ite_false]
      decide

noncomputable def X0 : Data where
  K := 1
  J := 1
  band := fun _ => {211, 223, 227}
  w := fun _ => Real.log 200
  ρ := -1/8
  Zz := Zz0
  W := W0

noncomputable def k0 : Kern where
  Y := 128
  d0 := 128
  η := fun _ => 1
  ψ1 := fun x => if |x| ≤ 4 then 1 else 0
  cmp := cmpM1 1 1 128

theorem X0_K : X0.K = 1 := rfl
theorem X0_J : X0.J = 1 := rfl

def i0 : Fin X0.K := ⟨0, Nat.one_pos⟩

theorem fin_eq (i j : Fin X0.K) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  change i.val < 1 at hi
  change j.val < 1 at hj
  omega

theorem fin_eq' (i j : Fin (setup X0).K) : i = j := fin_eq i j

theorem mem_P (i : Fin X0.K) (p : ℕ) : p ∈ P X0 i ↔ p = 211 ∨ p = 223 ∨ p = 227 := by
  simp only [P, X0, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl | rfl <;> norm_num

def s211 : (setup X0).S := (⟨i0, ⟨211, (mem_P i0 211).2 (Or.inl rfl)⟩⟩ : Site X0)
def s223 : (setup X0).S := (⟨i0, ⟨223, (mem_P i0 223).2 (Or.inr (Or.inl rfl))⟩⟩ : Site X0)
def s227 : (setup X0).S := (⟨i0, ⟨227, (mem_P i0 227).2 (Or.inr (Or.inr rfl))⟩⟩ : Site X0)

theorem val_s211 : val (X := X0) s211 = 211 := rfl
theorem val_s223 : val (X := X0) s223 = 223 := rfl
theorem val_s227 : val (X := X0) s227 = 227 := rfl

theorem s211_ne_s223 : s211 ≠ s223 := fun h => by
  have := congrArg (val (X := X0)) h
  rw [val_s211, val_s223] at this
  exact absurd this (by decide)
theorem s211_ne_s227 : s211 ≠ s227 := fun h => by
  have := congrArg (val (X := X0)) h
  rw [val_s211, val_s227] at this
  exact absurd this (by decide)
theorem s223_ne_s227 : s223 ≠ s227 := fun h => by
  have := congrArg (val (X := X0)) h
  rw [val_s223, val_s227] at this
  exact absurd this (by decide)

/-- Every site is one of the three. -/
theorem site_cases (q : (setup X0).S) : q = s211 ∨ q = s223 ∨ q = s227 := by
  obtain ⟨i, p, hp⟩ := q
  have hi : i = i0 := fin_eq i i0
  subst hi
  rcases (mem_P i0 p).1 hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def posE : X0.Zz.Pos := ⟨e1, Zz0.root_mem⟩
def posU : X0.Zz.Pos := ⟨zu, show zu ∈ pts by simp [pts]⟩

theorem isG_pair (a b : (setup X0).S) (hab : a ≠ b) :
    IsG (setup X0) ({a, b} : Finset (setup X0).S) := by
  intro i
  rw [Finset.filter_true_of_mem (fun p _ => fin_eq' _ _), Finset.card_pair hab]
  rfl

noncomputable def Gt : Finset (setup X0).S := {s211, s223}
noncomputable def Gs : Finset (setup X0).S := {s223, s227}

/-- The column state `t = (e1, {211, 223})`. -/
noncomputable def stT : State (setup X0) := ⟨(posE, Gt), isG_pair s211 s223 s211_ne_s223⟩
/-- The row state `s = ((447,-3568), {223, 227})`. -/
noncomputable def stS : State (setup X0) := ⟨(posU, Gs), isG_pair s223 s227 s223_ne_s227⟩

theorem rz_T : rz X0 stT = 1/8 := by
  show tau (-1/8 : ℝ) (wfun posE) / tau (-1/8 : ℝ) e1 = 1/8
  have : wfun posE = (0, 1) := by simp [wfun, posE]
  rw [this]
  norm_num [tau, e1]

theorem rz_S : rz X0 stS = -1/8 := by
  show tau (-1/8 : ℝ) (wfun posU) / tau (-1/8 : ℝ) zu = -1/8
  have : wfun posU = (-56, 447) := by
    show (if zu = e1 then ((0, 1) : Vec) else (-56, 447)) = (-56, 447)
    simp only [zu_ne_e1, ite_false]
  rw [this]
  norm_num [tau, zu]

theorem Vb_eq (i : Fin X0.K) : Vb X0 i = 1/211 + 1/223 + 1/227 := by
  have hp211 : Nat.Prime 211 := by norm_num
  have hp223 : Nat.Prime 223 := by norm_num
  have hp227 : Nat.Prime 227 := by norm_num
  simp only [Vb, P, X0]
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  simp only [hp211, hp223, hp227, ite_true]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  ring

theorem Vb_pos (i : Fin X0.K) : 0 < Vb X0 i := by
  rw [Vb_eq]; norm_num

theorem bandHyp : BandHyp X0 := by
  refine ⟨?_, fun i j hij => absurd (fin_eq i j) hij⟩
  intro i p hp
  have hexp : Real.exp (X0.w i) = 200 := Real.exp_log (by norm_num)
  rw [hexp]
  simp only [X0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

end T4nv
end Dirty

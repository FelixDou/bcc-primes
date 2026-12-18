import Sep897Mass

open Finset
open scoped BigOperators
namespace Sep897
noncomputable section

def u (H lo hi : ℕ) (k : Mod H) (a : ℕ) : ℂ :=
  (ZMod.stdAddChar (-(k * ((min H (hi/a) : ℕ) : Mod H))) -
    ZMod.stdAddChar (-(k * ((min H ((lo-1)/a) : ℕ) : Mod H)))) / 2

def v (H : ℕ) (k : Mod H) (h : ℕ) : ℂ := ZMod.stdAddChar (k * (h : Mod H))

lemma u_bound (H lo hi : ℕ) (k : Mod H) (a : ℕ) : ‖u H lo hi k a‖ ≤ 1 := by
  unfold u
  rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ ‖ZMod.stdAddChar (-(k * ((min H (hi/a) : ℕ) : Mod H)))‖ +
        ‖ZMod.stdAddChar (-(k * ((min H ((lo-1)/a) : ℕ) : Mod H)))‖ := norm_sub_le _ _
    _ = _ := by rw [char_norm, char_norm]; norm_num

lemma v_bound (H : ℕ) (k : Mod H) (h : ℕ) : ‖v H k h‖ ≤ 1 := by
  exact le_of_eq (char_norm H _)

theorem separation : TypeIPlan.Separation := by
  intro H lo hi hH hlo hlh
  refine ⟨2*H+1, (fun k => 2 * coeff H k), u H lo hi, v H,
    rfl, u_bound H lo hi, v_bound H, mass_bound H hH, ?_⟩
  intro a h ha hh hhH
  rw [interval H lo hi a h hlo hlh ha hh hhH]
  apply sum_congr rfl
  intro k hk
  dsimp [u, v]
  ring

end
end Sep897

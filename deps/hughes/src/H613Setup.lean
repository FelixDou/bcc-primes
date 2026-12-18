import H613Packet
import H613OldScale
import H613Envelope
namespace HeadV613
open Reg Count Dirty Engine EngineRoot Finset
set_option maxHeartbeats 800000
noncomputable def data (t : ℕ) : Data := bandData 21 (t^2) 2 (vw t)
lemma data_band_upper (t : ℕ) (i : Fin (data t).K) (p : ℕ) (hp : p ∈ P (data t) i) :
    (p : ℝ) ≤ Real.exp (2*(data t).w i) := by
  have hb := (Finset.mem_filter.mp hp).1
  change p ∈ exactBand 2 (vw t i) at hb
  have hr := (Finset.mem_filter.mp hb).1
  have hn : p ≤ ⌊Real.exp (2*vw t i)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hn
lemma data_packet (t : ℕ) :
    ∃ F : ListPair (data t), F.bp < F.ap ∧ F.ap ≤ 2*F.bp ∧
      (∀ i, vn t i < (F.a i).val ∧ vn t i < (F.b i).val) := by
  apply packet (data t) rfl (vn t)
  · intro i
    exact lt_of_lt_of_le (by decide : 0 < 2) (vn_two t i)
  · intro i p hp hlo hhi
    change Fin 21 at i
    apply Finset.mem_filter.mpr
    refine ⟨in_exactBand 2 (vw t i) p hp ?_ ?_, hp⟩
    · rw [exp_vw]
      exact_mod_cast hlo
    · have hn : p ≤ (vn t i)^2 := hhi.trans (chain_room t i)
      have he : Real.exp (2*vw t i) = (vn t i : ℝ)^2 := by
        rw [two_mul, Real.exp_add, exp_vw,pow_two]
      rw [he]
      exact_mod_cast hn

end HeadV613
namespace HeadV613
open Reg Count Dirty Engine EngineRoot Finset
lemma data_site_upper (t : ℕ) (q : Site (data t)) : val q ≤ 2^(2*ve t q.1) := by
  have hb := data_band_upper t q.1 (val q) q.2.property
  have he : Real.exp (2*(data t).w q.1) = ((2 : ℕ)^(2*ve t q.1) : ℝ) := by
    change Real.exp (2*vw t q.1) = _
    simp only [vw, Nat.cast_pow, Nat.cast_ofNat]
    rw [show 2*((ve t q.1 : ℝ)*Real.log 2) = ((2*ve t q.1 : ℕ) : ℝ)*Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [he] at hb
  exact_mod_cast hb
lemma exp_sum_vw (t : ℕ) : Real.exp (2*∑ i, vw t i) = (2 : ℝ)^(2*∑ i, ve t i) := by
  rw [show 2*(∑ i, vw t i) = ((2*∑ i,ve t i : ℕ) : ℝ)*Real.log 2 by
    simp only [vw, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    rw [← Finset.sum_mul]
    ring]
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
end HeadV613
namespace HeadV613
open Reg Count Dirty Engine EngineRoot Finset
lemma data_bp_upper (t : ℕ) (F : ListPair (data t)) :
    (F.bp : ℝ) ≤ (2 : ℝ)^(2*∑ i : Fin 21, ve t i) := by
  have hu := F.bp_upper (data_band_upper t)
  have hu' : (F.bp : ℝ) ≤ Real.exp (2*∑ i : Fin 21, vw t i) := by
    simpa +instances only [data, bandData] using hu
  rwa [exp_sum_vw] at hu'
end HeadV613

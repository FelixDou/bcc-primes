import EngineGParts
import RegChain
import RegSector
import RegBound

/-!
# Proof of `EngineGParts.SubmultSector` (n32) from `Reg.Split` (n35) and `Reg.Raise` (n37)

Core's proof of `Reg.Submult` (RegSubmultProof.lean, verified there), with the start
vector `bu` replaced by any `u` with `Π_0 u = u`: that proof uses `bu` only through `PiB_bu`, in
the base case of `chain`. Everything else is unchanged.

(i) By Raise, each factor `X ∈ {bA, bAᴴ}` sends the range of `Π_b` into the range of `Π_{b+K}`;
while `b + K ≤ B`, `X v = (Π_B X Π_B) v`, so `‖X v‖ ≤ c ‖v‖`. With `W = (bA bAᴴ)^m` for `R = 2m`
and `W = bAᴴ (bA bAᴴ)^m` for `R = 2m+1`, `⟨u, (bA bAᴴ)^R u⟩ = ‖W u‖² ≤ c^{2R} ‖u‖²`.
(ii) By Split, `Π_B bA Π_B = ∑ Π_B bA^{St,I} Π_B`, and bounds add.
-/

namespace EngineGSubmult401

open Reg Matrix Engine

theorem submultSector (hS : Reg.Split) (hR : Reg.Raise) : EngineGParts.SubmultSector := by
  intro D AAA hJ R B hRB
  have hRa : ∀ b, PiB D (b + D.K) * bA D AAA * PiB D b = bA D AAA * PiB D b :=
    fun b => (hR D AAA hJ b).1
  have hRh : ∀ b, PiB D (b + D.K) * (bA D AAA)ᴴ * PiB D b = (bA D AAA)ᴴ * PiB D b :=
    fun b => (hR D AAA hJ b).2
  refine ⟨fun u hu c hc => ?_, fun c hc => ?_⟩
  · -- (i)
    have hcH : IsBound (PiB D B * (bA D AAA)ᴴ * PiB D B) c := by
      have := isBound_conjTranspose hc
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, PiB_herm, ← Matrix.mul_assoc]
        at this
    have step : ∀ X : Matrix (RegBasis D) (RegBasis D) ℂ,
        (∀ b, PiB D (b + D.K) * X * PiB D b = X * PiB D b) →
        IsBound (PiB D B * X * PiB D B) c →
        ∀ (b : ℕ) (v : RegBasis D → ℂ), PiB D b *ᵥ v = v → b + D.K ≤ B →
          PiB D (b + D.K) *ᵥ (X *ᵥ v) = X *ᵥ v ∧ normSq (X *ᵥ v) ≤ c ^ 2 * normSq v := by
      intro X hX hXc b v hv hb
      have e1 : PiB D (b + D.K) *ᵥ (X *ᵥ v) = X *ᵥ v := by
        have h := congrArg (fun M => M *ᵥ v) (hX b)
        simp only [← Matrix.mulVec_mulVec, hv] at h
        exact h
      refine ⟨e1, ?_⟩
      have e2 : PiB D B *ᵥ v = v := by
        rw [← hv, Matrix.mulVec_mulVec, PiB_mono (by omega : b ≤ B)]
      have e3 : PiB D B *ᵥ (X *ᵥ v) = X *ᵥ v := by
        rw [← e1, Matrix.mulVec_mulVec, PiB_mono hb]
      have e4 : (PiB D B * X * PiB D B) *ᵥ v = X *ᵥ v := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e2, e3]
      rw [← e4]
      exact hXc.2 v
    have chain : ∀ j : ℕ, 2 * j * D.K ≤ B →
        PiB D (2 * j * D.K) *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u) =
          (bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u ∧
        normSq ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u) ≤ c ^ (4 * j) * normSq u := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [hu]
      | succ j ih =>
        intro hj
        obtain ⟨h1, h2⟩ := ih (by nlinarith)
        obtain ⟨h3, h4⟩ := step _ hRh hcH (2 * j * D.K) _ h1 (by nlinarith)
        obtain ⟨h5, h6⟩ := step _ hRa hc (2 * j * D.K + D.K) _ h3 (by nlinarith)
        have ev : (bA D AAA * (bA D AAA)ᴴ) ^ (j + 1) *ᵥ u =
            bA D AAA *ᵥ ((bA D AAA)ᴴ *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u)) := by
          rw [pow_succ', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [ev]
        refine ⟨?_, ?_⟩
        · rw [show 2 * (j + 1) * D.K = 2 * j * D.K + D.K + D.K by ring]
          exact h5
        · calc _ ≤ c ^ 2 * normSq ((bA D AAA)ᴴ *ᵥ ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u)) := h6
            _ ≤ c ^ 2 * (c ^ 2 * normSq ((bA D AAA * (bA D AAA)ᴴ) ^ j *ᵥ u)) :=
                mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
            _ ≤ c ^ 2 * (c ^ 2 * (c ^ (4 * j) * normSq u)) := by gcongr
            _ = c ^ (4 * (j + 1)) * normSq u := by ring
    have hX : (bA D AAA * (bA D AAA)ᴴ)ᴴ = bA D AAA * (bA D AAA)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' R
    · -- R = 2m: (bA bAᴴ)^(2m) = W Wᴴ with W = (bA bAᴴ)^m
      have hm := chain m (by rw [show 2 * m * D.K = D.K * (2 * m) by ring]; exact hRB)
      have e : (bA D AAA * (bA D AAA)ᴴ) ^ (2 * m) =
          (bA D AAA * (bA D AAA)ᴴ) ^ m * ((bA D AAA * (bA D AAA)ᴴ) ^ m)ᴴ := by
        rw [Matrix.conjTranspose_pow, hX, two_mul, pow_add]
      rw [e, dot_QQh, Matrix.conjTranspose_pow, hX, Complex.norm_real,
        Real.norm_of_nonneg (normSq_nonneg' _)]
      calc _ ≤ c ^ (4 * m) * normSq u := hm.2
        _ = normSq u * c ^ (2 * (2 * m)) := by ring
    · -- R = 2m+1: (bA bAᴴ)^(2m+1) = Q Qᴴ with Q = (bA bAᴴ)^m bA
      have hm := chain m (by nlinarith)
      have e : (bA D AAA * (bA D AAA)ᴴ) ^ (2 * m + 1) =
          ((bA D AAA * (bA D AAA)ᴴ) ^ m * bA D AAA) *
            ((bA D AAA * (bA D AAA)ᴴ) ^ m * bA D AAA)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
          show 2 * m + 1 = m + (m + 1) by ring, pow_add, pow_succ']
        simp only [Matrix.mul_assoc]
      obtain ⟨_, h4⟩ := step _ hRh hcH (2 * m * D.K) _ hm.1 (by nlinarith)
      rw [e, dot_QQh, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hX,
        ← Matrix.mulVec_mulVec, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _)]
      calc _ ≤ c ^ 2 * normSq ((bA D AAA * (bA D AAA)ᴴ) ^ m *ᵥ u) := h4
        _ ≤ c ^ 2 * (c ^ (4 * m) * normSq u) := mul_le_mul_of_nonneg_left hm.2 (sq_nonneg c)
        _ = normSq u * c ^ (2 * (2 * m + 1)) := by ring
  · -- (ii)
    have e : PiB D B * bA D AAA * PiB D B =
        ∑ St : Finset (Fin D.K), ∑ I : Finset (Fin D.K), PiB D B * ASI D AAA St I * PiB D B := by
      rw [hS D AAA hJ]
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [e]
    exact isBound_sum _ _ _ (fun St _ => isBound_sum _ _ _ (fun I _ => hc St I))

end EngineGSubmult401

import Mathlib

/-!
# MainM3: target M3 of Main

The corollary of Theorem thm:moment at the parameters of [LWW], the paper
(sha256 306c6a03fb491f70...): statement lines 676-677, proof line 818, parameters line 640.

Parameters of [LWW] (line 640), written as Lean terms in the real `L`:
* `f = Real.exp (L ^ (1 / 10 : ℝ))`,
* `J = ⌊L ^ (0.01 : ℝ)⌋₊` (the natural floor),
* `R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊` (the natural ceiling),
* `C = 1 / 2` and `theta = 1 / 5`, written `(1 / 2 : ℝ)` and `(1 / 5 : ℝ)` where M2 has `C` and
 `theta`.

`f`, `J` and `R` are bound variables tied to these terms by equations, so that the hypotheses of
M2 and the conclusion of M2 (ii) appear exactly as M2 writes them, with `C` and `theta`
replaced by the two literals. Only Mathlib definitions occur. This file holds closed
propositions and no proofs.

* `M3a` : for large `L` these `f, J, R` satisfy M2's hypotheses `1 ≤ R`, `(R : ℝ) ≤ L ^ C`,
 `(R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1` and `L ^ (4 * C * K + 1) ≤ f` at `C = 1 / 2`.
* `M3b` : for large `L`, M2 (ii)'s conclusion at these data forces `‖M‖ ≤ L ^ (-(2 R G))`.
* `M3NonVac` : M2's hypotheses on `Y` can be met at `f = exp (L ^ (1/10))`, `theta = 1 / 5`.
* `M3Pins` : closed values of the casts, floors, ceilings, literals and zero conventions.
* `M3` : the conjunction of the four.
-/

namespace MainM3

/-- M3 (a). For fixed `G > 0`, `A0 > G + 3` and natural `K` with `200 (G + 3) < K`, there is
`L1` such that for every `L ≥ L1` the parameters `f, J, R` of [LWW] satisfy M2's hypotheses
`1 ≤ R`, `(R : ℝ) ≤ L ^ C`, `(R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1`, `L ^ (4 * C * K + 1) ≤ f`
at `C = 1 / 2`. -/
def M3a : Prop :=
  ∀ (G A0 : ℝ) (K : ℕ), 0 < G → G + 3 < A0 → 200 * (G + 3) < (K : ℝ) →
    ∃ L1 : ℝ, ∀ L : ℝ, L1 ≤ L →
      ∀ (f : ℝ) (J R : ℕ),
        f = Real.exp (L ^ (1 / 10 : ℝ)) → J = ⌊L ^ (0.01 : ℝ)⌋₊ → R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
          1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 / 2 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹ ≤ 1 ∧
            L ^ (4 * (1 / 2 : ℝ) * K + 1) ≤ f

/-- M3 (b). For fixed `G > 0`, `A0 > G + 3`, natural `K` with `200 (G + 3) < K`, and every
`Cmain > 0`, there is `L2` such that for every `L ≥ L2` and every complex `M` satisfying the
conclusion of M2 (ii) at `C = 1 / 2`, `theta = 1 / 5` and the parameters `f, J, R` of [LWW],
`‖M‖ ≤ L ^ (-(2 R G))` (line 677: `M_R ≤ L^{-2 R G_0}`). -/
def M3b : Prop :=
  ∀ (G A0 : ℝ) (K : ℕ), 0 < G → G + 3 < A0 → 200 * (G + 3) < (K : ℝ) →
    ∀ Cmain : ℝ, 0 < Cmain →
      ∃ L2 : ℝ, ∀ L : ℝ, L2 ≤ L →
        ∀ (f : ℝ) (J R : ℕ),
          f = Real.exp (L ^ (1 / 10 : ℝ)) → J = ⌊L ^ (0.01 : ℝ)⌋₊ → R = ⌈L ^ (1 / 2 : ℝ) / 2⌉₊ →
            ∀ M : ℂ,
              ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤
                  Cmain * (L ^ ((1 / 5 : ℝ) - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K)⁻¹) +
                    L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) →
                ‖M‖ ≤ L ^ (-(2 * (R : ℝ) * G))

/-- M3NonVac. M2's hypotheses on `Y` (`1 ≤ Y`, `f ≤ cY * Y`, `Real.log Y ≤ ctheta * L ^ theta`,
line 640: `Y ≫ f`, `log Y ≪_K L^theta`) can be met at `f = exp (L ^ (1 / 10))` and
`theta = 1 / 5`, for every `cY > 0` and `ctheta > 0` and all large `L`. -/
def M3NonVac : Prop :=
  ∀ cY ctheta : ℝ, 0 < cY → 0 < ctheta →
    ∃ L3 : ℝ, ∀ L : ℝ, L3 ≤ L →
      ∃ Y : ℝ, 1 ≤ Y ∧ Real.exp (L ^ (1 / 10 : ℝ)) ≤ cY * Y ∧
        Real.log Y ≤ ctheta * L ^ (1 / 5 : ℝ)

/-- Closed pins.
(a) the literal `0.01` is `1 / 100`;
(b) `R = ⌈L ^ (1/2) / 2⌉₊` is the natural ceiling: `0` at `L = 0` (`0 ^ (1/2) = 0`) and at
 `L = -4` (the negative-base `rpow` at exponent `1/2` is `0`), `1` at `L = 1` and `L = 4`,
 `2` at `L = 9` (`⌈3/2⌉₊ = 2`) and `L = 16`;
(c) `J = ⌊L ^ 0.01⌋₊` is the natural floor: `0` at `L = 0` and `L = 1/2`, `1` at `L = 1` and
 `L = 2^100 - 1`, `2` at `L = 2^100`;
(d) `f = exp (L ^ (1/10))` is `1` at `L = 0` and `exp 2` at `L = 1024`, and
 `f ^ (-(1/20)) = exp (-1)` at `L = 20 ^ 10`;
(e) the exponent `(1 : ℝ) / (2 * R)` of M2 (ii) is `0` at `R = 0` (Lean's `x / 0 = 0`), so its
 left side is then `‖M‖ ^ 0 = 1` for every `M`, and it is `1/2` at `R = 1`;
(f) `0 ^ x = 0` for `x ≠ 0`, as at `x = 1/5 - A0` with `A0 > 3`, and `0 ^ 0 = 1`, as in the
 conclusion at `R = 0`;
(g) `((J : ℝ) + 1) ^ K` is the natural power of a real: it is `1` at `J = 0` for every `K`,
 `8` at `J = 1, K = 3`, and `√(4 * ((1 + 1) ^ 2)⁻¹) = 1`;
(h) `200 * (G + 3) < K` compares reals with `K` cast from `ℕ`: true at `G = 1, K = 801`,
 false at `G = 1, K = 800`. -/
def M3Pins : Prop :=
  (0.01 : ℝ) = 1 / 100 ∧
  ⌈(0 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 0 ∧
  ⌈(-4 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 0 ∧
  ⌈(1 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 1 ∧
  ⌈(4 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 1 ∧
  ⌈(9 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 2 ∧
  ⌈(16 : ℝ) ^ (1 / 2 : ℝ) / 2⌉₊ = 2 ∧
  ⌊(0 : ℝ) ^ (0.01 : ℝ)⌋₊ = 0 ∧
  ⌊(1 / 2 : ℝ) ^ (0.01 : ℝ)⌋₊ = 0 ∧
  ⌊(1 : ℝ) ^ (0.01 : ℝ)⌋₊ = 1 ∧
  ⌊((2 : ℝ) ^ (100 : ℕ) - 1) ^ (0.01 : ℝ)⌋₊ = 1 ∧
  ⌊((2 : ℝ) ^ (100 : ℕ)) ^ (0.01 : ℝ)⌋₊ = 2 ∧
  Real.exp ((0 : ℝ) ^ (1 / 10 : ℝ)) = 1 ∧
  Real.exp ((1024 : ℝ) ^ (1 / 10 : ℝ)) = Real.exp 2 ∧
  Real.exp (((20 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ)) ^ (-(1 / 20 : ℝ)) = Real.exp (-1) ∧
  (1 : ℝ) / (2 * ((0 : ℕ) : ℝ)) = 0 ∧
  (∀ M : ℂ, ‖M‖ ^ ((1 : ℝ) / (2 * ((0 : ℕ) : ℝ))) = 1) ∧
  (1 : ℝ) / (2 * ((1 : ℕ) : ℝ)) = 1 / 2 ∧
  (∀ A0 : ℝ, 3 < A0 → (0 : ℝ) ^ ((1 / 5 : ℝ) - A0) = 0) ∧
  (∀ G : ℝ, (0 : ℝ) ^ (-(2 * ((0 : ℕ) : ℝ) * G)) = 1) ∧
  (∀ K : ℕ, (((0 : ℕ) : ℝ) + 1) ^ K = 1) ∧
  (((1 : ℕ) : ℝ) + 1) ^ (3 : ℕ) = 8 ∧
  Real.sqrt (((4 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ) + 1) ^ (2 : ℕ))⁻¹) = 1 ∧
  200 * ((1 : ℝ) + 3) < ((801 : ℕ) : ℝ) ∧
  ¬ (200 * ((1 : ℝ) + 3) < ((800 : ℕ) : ℝ))

/-- Target M3 with its non-vacuity and pins. -/
def M3 : Prop := M3Pins ∧ M3a ∧ M3b ∧ M3NonVac

end MainM3

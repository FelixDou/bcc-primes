# Reading and checking the BCC proof

## What the theorem asserts

Compare [Jones and Zvonkin, p. 2](https://math.colgate.edu/~integers/z75/z75.pdf#page=2), the [pinned proposition](evidence/target.json), the [Mathlib-only definition](src/BCCTarget.lean) and the [proof](src/BCCInfinitude.lean#L15). For primes `p` the integer `p+2` is positive, so membership in its set of prime factors is exactly prime divisibility. Remainder 3 is the representative of −1 modulo 4. Repeated factors are allowed. For instance `p=7` qualifies via `9=3²`.

The [lower bound](src/BCCQuantitative.lean#L15) has a single fixed `k ≥ 2` outside the eventual quantifier on `x`. Its [family](src/BCCPairs.lean#L23) uses the interval open on the left and closed on the right, squarefreeness, and exactly `k` distinct prime factors. These conditions are stronger than those in the main question. The proof gives no particular `k`.

## Where the prime conditions enter

1. The [reduction](src/R2.lean#L130) separates three estimates. The comparison uses a selector on each small prime in a product `a` and another on a prime cofactor `h`. Setting both selectors to the class 3 modulo 4 accounts for **every** prime divisor of `p+2 = ah`. There is no unrestricted factor of the shift.
2. [The comparison](src/BCCCofactor.lean#L161) controls the loss on removing higher prime powers from the von Mangoldt weight on `ah−2`. It averages over many choices of `a`. No prime-pair theorem for any single value of `a` is assumed.
3. [The model estimate](src/BCCProgressions.lean#L71) uses a lower sieve in which the cofactor is already restricted to the class 3 modulo 4. [The reciprocal prime sum](src/BCCBand.lean#L60) keeps positive mass in every small interval. The interval count is fixed before letting `x` grow.
4. [Distinctness](src/BCCPairs.lean#L100) uses the size of `h` to recover it as the largest prime factor. The small prime factors are recovered by their separate intervals. This turns a weighted count of tuples into a count of distinct primes.

## How the analytic input is discharged

The [standard second estimate](deps/hughes/src/ThmCofDefs.lean#L123) is the relevant part of [Hughes, Theorem 12](https://arxiv.org/pdf/2612.15815v1#page=5). The hypotheses in Hughes's upstream proof are recorded in its [README](deps/hughes/README.md). This project gives an alternative route to the downstream estimates. It does not establish every numerical bound appearing in those upstream hypotheses.

The [comparison proof](src/BCCComparison.lean#L31) accepts a [precise nonvanishing statement](deps/grh/src/Statements.lean#L6). The [compact formalization](deps/grh/src/Main.lean#L8) supplies that theorem. [BCCInfinitude](src/BCCInfinitude.lean) applies the implication to its proof. The [audit](Audit.lean) checks the composed result.

## What to check in the written asymptotic

For an independent reading of the second theorem, the only formal input needed is [Proposition 3](src/BCCTransferStatement.lean#L29). The proof of this proposition is [here](src/BCCTransfer.lean#L51), composed with the analytic result in [BCCQuantitative](src/BCCQuantitative.lean#L21).

* The cofactor weight may depend on the selected intervals and on the cofactor, and has absolute value at most one. In Section 4 the first occupied intervals rule out alternative choices of the index set. A selected interval with `s` distinct divisors, `d` of which repeat, contributes exactly `1−d/(s(s+1))`. The remaining errors come from repeated large primes and too few occupied intervals.
* Section 4 bounds the latter exceptions twice. The true prime term is sifted through `z`. The model is sifted through `w` and multiplied by the normalizing factor `D_w`. Mixing these two levels would lose the required logarithmic saving.
* In Section 5, after extracting the unique largest prime factor, the Euler factors for the class 3 modulo 4 cancel. The class 1 factors survive, and the factor at 2 is two. The [finite checks](numerics/check_finite.py) exercise these identities independently of the proof.
* Section 7 evaluates the exact product in [Jones and Zvonkin, equation (29)](https://math.colgate.edu/~integers/z75/z75.pdf#page=16). The [integer bounds](numerics/certify.py) distinguish it from the printed decimal in (30).

The counting argument after Proposition 3 and the numerical enclosure are written and computational work. They are outside the Lean claims. See the [verification instructions](README.md) to replay the formal part.

## Source editions and parameter order

The [written Theorem 12 of Hughes](https://arxiv.org/pdf/2612.15815v1#page=5) fixes the band parameters and the exponent A before choosing K₀ and B. The [upstream guide](deps/hughes/README.md) lists `AuditOpenItems.thm_cofactor_joint` for the two displays together. Here we use only the second display. Its separate [`ThmCof.Std2Body` definition](deps/hughes/src/ThmCofDefs.lean#L123) lets B depend on A alone. The [formal comparison](src/BCCComparison.lean#L31) proves this order. Both Theorem 1 and Lemma 5 of our paper work with the weaker parameter order of the printed theorem. In each application the band parameters have already been fixed when the threshold for w is chosen.

The numerical references are to the journal edition of Jones and Zvonkin. The printed value of c appears in [equation (18), p. 7](https://math.colgate.edu/~integers/z75/z75.pdf#page=7). The finite product over q ≤ 10¹⁰ is on [p. 16, between (29) and (30)](https://math.colgate.edu/~integers/z75/z75.pdf#page=16). In [arXiv v2, p. 6](https://arxiv.org/pdf/2401.00270v2#page=6), c appears in equation (15), and the corresponding [finite product on p. 14](https://arxiv.org/pdf/2401.00270v2#page=14) uses q ≤ 10⁸. The certified enclosure uses the infinite product and is independent of either cutoff.

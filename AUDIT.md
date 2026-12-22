# Audit notes

## Scope and proof dependencies

* The binary theorem allows all deletions except the marks. Choosing only the same marks on two paths immediately defeats family independence. The independent family uses one fixed selection before any block assignments. Its existence proof uses classical choice.
* The reserve in [RoomK247](lean/RoomK247.lean) takes the union over **all** stages. A single finite interval would fail. At the cutoff 16n² there are at least n reserve positions and o(n) free positions. This gives the exact condition in [BlocksF247](lean/BlocksF247.lean), for every a,c there exists N with H(N) > a G(N) + c. There is no uniform lower bound on H at all cutoffs in the argument.
* A critique questioned the selection step and the base dependence. Section 4 includes the proof, which is separate from the single-value argument. Records use only bits, including for b > 2. The comparison is between powers of two. In [Fusion247](lean/Fusion247.lean), Robust quantifies over assignments and then over a single base. Independence is indexed by paths, so the usual finite polynomial tests apply.
* The simultaneous conditions in [BoundH247](lean/BoundH247.lean) hold at the same cutoff. In [SieveH247](lean/SieveH247.lean), distinct primes p,q congruent to 3 modulo 4 give disjoint multiples of the positive two-square values. Their p-adic valuations have opposite parity. [BalanceJ247](lean/BalanceJ247.lean) includes the factor 2^W in the size condition for the whole band.
* The conditional obstruction in [BoundaryJ247](lean/BoundaryJ247.lean) explicitly assumes the representation of 3 mod 8 by three squares. It is not an input to the affirmative proofs. Section 7 credits Ghidelli and Bradshaw for the gap method. The construction and the precise robustness claims still need a priority review.

## Reproducible checks

The [verifier](lean/verify.sh) checks 50 modules. The axiom reports contain only propext, Classical.choice and Quot.sound. The [statement controls](tests/negative.py) first reuse the theorem at its original type. They then try base one, unrestricted added positions, reversed spacing and arbitrary supports. Rejection means that the proved theorem does not type-check as those statements. It is not a proof of their negations. Base one gives a divergent series with Lean tsum zero, both unrestricted cases permit the support of all positive integers in base two, and reversed spacing forces s(k+1) ≤ s(k) since an increase would put a square inside a nonsquare block, contradicting s(k) ≥ k eventually.

The [finite checks](tests/run.sh) compare freshly generated CSV output to the archived results.

* [H](tests/H/counts.csv) counts pairs and carries in finite binary prefixes.
* [I](tests/I/audit.csv) compares ordered triple counts with a rounded exact cube. One forbidden position changes the residue from 13 to 15 while preserving 13 hits.
* [J](tests/J/audit.csv) tests 32 masks in each of six degrees, both with and without a deliberately broken gap. In degree six the broken case agrees only once in 32 trials.
* [Modular examples](tests/modular.csv) check 466,224 distances for multisets drawn from finite sample backgrounds at scales 2, 3 and 4, including every possible exceptional index. They also check 96 weighted band identities. Padding with zero covers shorter sums. These small models exercise the arithmetic separately from the asymptotic size condition at n ≥ 64.

All finite examples are diagnostic. Only the formal proofs address the full infinite statements. The local log records one machine run. A public CI rebuild checks reproducibility, separate from a mathematical review.

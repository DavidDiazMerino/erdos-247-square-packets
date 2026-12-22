# Square subseries with free digit blocks and algebraically independent values

David Díaz Merino · 22 December 2026 · AI-assisted research draft

[Paper](square-packets.pdf) · [LaTeX](paper.tex) · [Expanded theorem](lean/StatementK247.lean) · [Audit](AUDIT.md) · [Local replay](lean/verification.log)

This is a partial result related to [Erdős problem 247](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/247.lean). The question for arbitrary increasing sequences with unbounded limsup of the index ratio remains open here.

## Two guarantees on the same set of squares

There is a set Q of positive squares with marked squares sₖ and disjoint nonsquare blocks of k positions right after sₖ. Write G for their union.

* Keep the marks, delete any other members of Q, and add any subset of G. The sum of 2⁻ⁱ over the resulting support is transcendental.
* There are continuum many selected subsets Uₓ of Q containing a common core C and all marks. Assign **any** subset of G separately to each Uₓ. For every fixed integer b ≥ 2 the sums of b⁻ⁱ over the completed supports are algebraically independent over the rationals. A polynomial may use finitely many distinct paths at that one base.

The blocks contribute o(√X) positions through X. The core contains all squares with roots in [R,R²] for arbitrarily large R. For each integer e ≥ 1 and all sufficiently large X, its count satisfies `X^e ≤ X · C(X)^(2e)`. Thus supports containing C have counting exponent 1/2 and limsup of the count divided by √X equal to one. Arbitrary deletions can lose the counting estimate and independence. The results do not give joint independence across different bases.

## Proof map

| File | Role |
|---|---|
| [StatementK247](lean/StatementK247.lean) | Theorem 1 with all quantifiers, stated with standard mathematical objects |
| [RoomK247](lean/RoomK247.lean) | Infinite reserve of odd squares, counting inequality and growth of the shared core |
| [Fusion247](lean/Fusion247.lean) | Selection under arbitrary per-path free digits, using the [earlier package](https://github.com/DavidDiazMerino/erdos-247-lean) |
| [StatementJ247](lean/StatementJ247.lean) | All degrees in base two, including arbitrary deletions outside the marks |
| [StatementI247](lean/StatementI247.lean) | Separate cubic construction using one isolated coefficient |
| [StatementH247](lean/StatementH247.lean) | Quadratic exclusion for infinite positive supports with o(√X) nonsquares |

## Reproduce

Use the pinned Lean 4.37.0 toolchain, Lake, Git, Bash and Python 3. Run from the repository root on Linux.

~~~bash
sha256sum --strict -c SHA256SUMS
bash tests/run.sh
cd lean
mapfile -t imports < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
lake exe cache get "${imports[@]}"
bash verify.sh
~~~

Mathlib is pinned at b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The [workflow](.github/workflows/check.yml) checks all nine dependency revisions. The verifier builds project modules in a fresh temporary directory, invokes leanchecker on each and checks the reported axioms. The last line should be OK. The finite Python tests use exact integers and the standard library. The PDF can be typeset separately with Tectonic, pypdf, ReportLab and DejaVu Sans on Linux via `python3 build_pdf.py`. Regenerating a PDF can change its byte-level checksum.

Codex assisted in mathematical development, Lean implementation, testing and writing. Claude Opus 4.8 contributed critical feedback. No claim of priority or independent human verification is made. The status of the earlier submission does not apply to this package.

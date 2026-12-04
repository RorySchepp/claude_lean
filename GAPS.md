# Errors and gaps found in the paper

Bian & Selinger, *Generators and Relations for U_n(ℤ[1/2, i])*, arXiv:2105.14047v2.

Each entry gives the location in the paper, the problem, the minimal fix, and the Lean
file where the fix is recorded in a comment.

## Found so far

None. Checked so far: §2.1–2.3 (rings, one-/two-level matrices, exact synthesis,
Theorem 2.14, Corollary 2.11) and a numerical check of every relation in Figure 1.

## Notes (not errors)

- The generation corollary is proved from Theorem 2.14 together with inverse words,
  not from the paper's column lemma; the statement is unchanged.
- In r17, when `k = l` the relation's two sides are the same word, so the condition `k ≠ l`
  is harmless.

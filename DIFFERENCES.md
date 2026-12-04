# Departures from the paper

Bian & Selinger, *Generators and Relations for U_n(ℤ[1/2, i])*, arXiv:2105.14047v2.

This file lists every place where the formalization departs from the paper, in its
statements or in its proofs, and what was done instead. Errors found in the paper are
recorded separately in `GAPS.md`.

## Statements (`Statement.lean`)

1. **`U_n(D[i])` is a submonoid, not a subgroup.** `U n` is the submonoid of
   `Matrix (Fin n) (Fin n) ℂ` of unitary matrices with entries in `D[i]`. The paper's
   presentations are "in the monoid sense" (§2.4), so nothing is lost, and this avoids
   proving inside `Statement.lean` that inverses stay in `D[i]`.
2. **Theorem 2.16 is stated with a step budget.** The paper says Algorithm 2.14
   "outputs a finite sequence". `synthesize fuel M` runs at most `fuel` iterations and
   returns `none` if the budget runs out. The theorem says some budget is enough and the
   output `w` satisfies `⟦w⟧ M = I`. This keeps a termination proof out of the statement.
3. **The algorithm outputs `K⁷` for `K†`.** The paper's Algorithm 2.14 outputs matrices of
   types `X`, `K†` and `i`; the output words here use the generator `K` seven times for
   each `K†`, as the paper itself does when it defines normal words (§3.2).
4. **`q` in step 3(b) is chosen explicitly.** Lemma "Row operation" only says some
   `q ∈ {0, 1}` works; `step` takes `q = 0` if `γᵏvⱼ ≡ γᵏv_ℓ (mod γ²)` and `q = 1`
   otherwise. For odd entries exactly one value works, so this is the paper's choice
   made explicit.
5. **Theorem 3.1 is stated twice.** Once as separate soundness and completeness
   statements about `eval`, and once as an isomorphism from Mathlib's `PresentedMonoid`
   to `U n` sending each generator to its matrix (`Presentation`).

## Proofs (`Proof/`)

1. **Generation (Corollary 2.13) is proved from Theorem 2.16, not from the column lemma.**
   The paper proves the column lemma (Lemma 2.11) and the matrix decomposition lemma
   (Lemma 2.12) and derives the corollary from them. Instead, `Proof/Synthesis/Basic.lean`
   proves Theorem 2.16 directly and then uses inverse words: each generator has an
   inverse word (`i³`, `X`, `K⁷`), so if `⟦w⟧ M = I` then `M` is the value of the inverse
   word of `w`. The column lemma and the matrix decomposition lemma are not formalized.
2. **Termination is proved on whole matrices.** The paper proves termination of
   Algorithm 2.14 by well-founded induction on the level of `M` (Theorem 2.16), as here.
   The level is shifted (`p + 1` instead of `p`) so that the identity has the least
   level `(0, 0, 0)` without a special case.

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
3. **Completeness (Theorem 3.1, `⊆`) is proved by a Schreier-style induction on `n`, not
   by normal forms in the Cayley graph.** The paper (§3.2–3.4) defines normal words via
   Algorithm 2.14, shows that the relations let any generator times a normal word be
   rewritten into a normal word (the Main Lemma, Lemma 3.7, with the appendix case
   analysis), and concludes because normal words are unique. Here, instead:
   - `Q n` is the monoid presented by `𝒢` and `ℛ` (`Proof/Completeness/Quotient`); it
     is a group, and `ι : Q n → Q (n+1)` is induced by putting matrices in the upper-left
     block.
   - For each unit vector `v` (a column of some `M ∈ U_{n+1}(D[i])`), `T(v) ∈ Q (n+1)` is
     a word that sends `e_L` (the last basis vector) to `v`. It is built from the syllables
     of Algorithm 2.14 applied to the single column `v`, without the pivot
     (`Proof/Completeness/Transversal`). It decreases the vector part `(k, m)` of the
     level (Definition 2.15).
   - The Schreier step (`Proof/MainLemma`) says that for each generator `g`,
     `g · T(v) = T(g v) · ι(y)` for some `y`. This is the analogue of the Main Lemma; it
     reuses the appendix case analysis with the column `v` in place of the normal word.
   - So each element of `Q (n+1)` is `T(M e_L) · ι(y)`, where `M` is its matrix. If
     `M = I`, then `T(e_L) = 1` and `ι(y)` has matrix `I`; by induction on `n`, `y = 1`.
     Hence evaluation `Q n → U n` is injective, which is completeness
     (`Proof/Completeness/Basic`).
   This avoids formalizing the Cayley graph, normal words for whole matrices, and the
   uniqueness of the output of Algorithm 2.14 used in §3.2.
4. **The Schreier step is proved for a smaller set of generators, then extended.** The
   appendix treats the generators one case at a time. Here the step is first proved for
   the *basic* generators: every `i_[a]`, `K_[0,1]`, and `X_[α,α+1]`
   (`Proof/MainLemma/Good.lean`, `B`). The other generators are then reduced to these
   using relations 11, 12 and 12' (`good_X_of`, `good_K_of_lt`). All phases `i_[a]` are
   handled directly (`Proof/MainLemma/Phase.lean`), not only `i_[0]`.
5. **The Schreier step is proved by well-founded induction on the column's measure.** The
   measure is `μ v = (k, #odd entries of γᵏ v)`, compared lexicographically; this is the
   vector part of the level in Definition 2.15. The paper argues on normal words. The
   case analysis is the appendix's, with the column `v` in place of the normal word
   (`Proof/MainLemma/KStep.lean`, `XStep.lean`).
6. **The hard case of `X_[α,α+1]` (`ℓ = α` with entry `α+1` odd) uses the paper's idea in
   a different order.** As in the paper, the four odd entries `j < α < α+1 < ℓ'` are first
   multiplied by phases so that each becomes `≡ 1 (mod γ³)` (Lemma 2.3). Then
   `W = K†_[α,ℓ'] K†_[j,α+1] K†_[α+1,ℓ'] K†_[j,α]` is used, which commutes with
   `X_[α,α+1]` by relation 17. The proof checks directly that every intermediate vector of
   `W` lies lower; it does not follow the paper's subcases (`Proof/MainLemma/Hard.lean`).

---

# Second paper: 3-qubit Clifford+CS (arXiv:2306.08530v2)

Statements are in `StatementCS3.lean`, proofs in `Proof/CS3/`.

1. **The relations come from `Theorem.agda`, not the paper's figures.** Figure 2 draws the
   relations as circuits. The relations here are transcribed from the authors' Agda
   statement (`Theorem.agda`), one constructor per relation. Each relation was also checked
   against the figure. The figure numbers its wires from the bottom (TikZ `y` points up),
   so wire `y` is qubit `2 − y`. Read that way, the figure and `Theorem.agda` agree.
2. **Words are monoid words.** As in the first paper, `PresentedMonoid` is used, and
   `Rel` includes `ι⁴ ∼ ε`, `K² ∼ ι³` and `S⁴ ∼ ε`. These make every generator
   invertible, so the presented monoid is a group. The monoidal relations (generators on
   different qubits commute, and `ι` is central) are listed as their own constructors, as
   in `Theorem.agda`.
3. **The basis is indexed by `Fin 2 × Fin 2 × Fin 2`.** Qubit 0 is the first coordinate,
   so it is the most significant bit. `K_q` is the Kronecker product of `Gaussian.Kmat` on
   qubit `q` with identities. `CliffordCS(3)` is defined as the submonoid generated by the
   generators.
4. **Soundness is checked by kernel computation in a `ℤ[i]` model.** Each generator equals
   `(1+i)^{-#K} •` (a Gaussian-integer matrix). So a relation `w ∼ v` holds if
   `(1+i)^{#K(v)} ⟦w⟧ = (1+i)^{#K(w)} ⟦v⟧` over `ℤ[i]`. This is checked column by column,
   by applying the words to basis vectors stored as eight explicit entries, with
   `decide +kernel` (no `native_decide`) (`Proof/CS3/Soundness.lean`).

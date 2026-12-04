# Errors and gaps found in the paper

Bian & Selinger, *Generators and Relations for U_n(ℤ[1/2, i])*, arXiv:2105.14047v2.

Departures from the paper that are not errors are listed in `DIFFERENCES.md`.

Each entry gives the location in the paper, the problem, the minimal fix, and the Lean
file where the fix is recorded in a comment.

## Found so far

None. Checked so far: §2.1–2.4 (rings, one-/two-level matrices, exact synthesis,
Theorem 2.16, Corollary 2.13, monoid presentations), soundness in §3.1 (every
relation in Figure 1 is formally verified to hold), and completeness. Completeness was
proved by another route (see `DIFFERENCES.md`), but it uses the appendix's case analysis
and relations, and no errors turned up in them.

## Notes (not errors)

- In r17, when `k = l` the relation's two sides are the same word, so the condition `k ≠ l`
  is harmless.

---

# Second paper: 3-qubit Clifford+CS (arXiv:2306.08530v2)

## Found so far

None. Every relation of Theorem 3.2, as stated in `Theorem.agda`, was formally verified to
hold (soundness). Figure 2 numbers its wires from the bottom. This convention is
consistent and is not an error (see `DIFFERENCES.md`).

## Open

- **Completeness of Theorem 3.2 is not proved yet.** `Proof/CS3/Completeness.lean` is a
  `sorry` placeholder, so `CS3.completeness` and `CS3.presentation` print `sorryAx`.

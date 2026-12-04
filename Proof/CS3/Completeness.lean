import StatementCS3

/-!
# Proof/CS3/Completeness

Theorem 3.2 of arXiv:2306.08530, completeness. **Not yet proved** (see `GAPS.md`): this file
holds the placeholder, so that `Main.lean` can state the result and `lake build` passes.

The planned route goes through Theorem 3.1 of arXiv:2105.14047 at `n = 8` (already proved in
`Proof/Completeness`): `CliffordCS(3)` is the index-2 subgroup of `U_8(ℤ[½,i])` of matrices with
determinant `±1`, so Reidemeister–Schreier gives a presentation of it, and the work is to derive
each rewritten relation from C1–C17, using the action of the basis permutations (all of which
lie in `CliffordCS(3)`) to reduce the instances to orbit representatives.
-/

namespace CS3.Proof

theorem completeness : CS3.Completeness := by
  sorry

end CS3.Proof

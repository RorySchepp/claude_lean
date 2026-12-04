import Proof.Completeness.Basic
import Proof.CS3.Transfer
import Proof.CS3.Symmetry
import Proof.CS3.Link

/-!
# Proof/CS3/Completeness

Theorem 3.2 of arXiv:2306.08530, completeness.

The proof has three parts:

1. **`U_8` and its nine-generator presentation.** Theorem 3.1 of arXiv:2105.14047 at `n = 8`
   (proved in `Proof/Completeness`) gives completeness for `U_8(ℤ[½,i])`. By the symmetry argument
   (`Proof/CS3/Symmetry.lean`), its relations follow from the small set `RelA` on the generators
   `i₀`, `K₀₁`, `X_[a,a+1]` (`Proof/CS3/U8.lean`).
2. **`CliffordCS(3)` inside `U_8`.** Each generator of `CliffordCS(3)` is the matrix of a word over
   `U_8`'s generators (`Proof/CS3/Link.lean`).
3. **Reidemeister–Schreier.** `CliffordCS(3)` is the subgroup of index 2 (determinant `±1`). With
   the cosets `Bool`, Schreier words `E c x` over `CliffordCS(3)`'s generators, and the
   hypotheses `H1` (each relation of `RelA` rewrites to a consequence of C1–C17, from both
   cosets) and `H2` (each generator rewrites back to itself), completeness follows
   (`Proof/CS3/Transfer.lean`).

`completeness_of_schreier` assembles the three parts; it is fully proved. What remains is to
choose `E` and prove `H1` and `H2`, which are statements about words only; these will be
checked by certificates. Until then `CS3.Proof.completeness` is a `sorry` (see `GAPS.md`).
-/

namespace CS3

open Transfer

/-- A generator of `CliffordCS(3)` as a word in the nine generators of `U_8`. -/
def fA (s : Gen) : U8.W := FreeMonoid.lift U8.gA (FreeMonoid.ofList (fB s))

/-- **Completeness from the Schreier data.** -/
theorem completeness_of_schreier (act : U8.GA → Bool → Bool) (E : Bool → U8.GA → FreeMonoid Gen)
    (H1 : ∀ l r, U8.RelA l r → ∀ c, endC act c l.toList = endC act c r.toList ∧
      RelEquiv (psi act E c l.toList) (psi act E c r.toList))
    (H2 : ∀ s : Gen, endC act false (fA s).toList = false ∧
      RelEquiv (psi act E false (fA s).toList) (FreeMonoid.of s)) :
    CS3.Completeness := by
  intro w v h
  set fG : Gen → FreeMonoid (Gaussian.Gen 8) := fun g => FreeMonoid.ofList (fB g)
  have hG : Gaussian.eval (FreeMonoid.lift fG w) = Gaussian.eval (FreeMonoid.lift fG v) := by
    rw [eval_lift_fB, eval_lift_fB, h]
  have hA := U8.relEquiv_le (Gaussian.Proof.completeness 8 _ _ hG)
  have hcomp : ∀ u, FreeMonoid.lift U8.gA (FreeMonoid.lift fG u) = FreeMonoid.lift fA u := by
    intro u
    have : (FreeMonoid.lift U8.gA).comp (FreeMonoid.lift fG) = FreeMonoid.lift fA :=
      FreeMonoid.hom_eq fun g => rfl
    exact DFunLike.congr_fun this u
  rw [hcomp, hcomp] at hA
  exact transfer act E U8.RelA RelEquiv false fA H1 H2 hA

end CS3

namespace CS3.Proof

theorem completeness : CS3.Completeness := by
  sorry

end CS3.Proof

import Proof.Soundness.Basic
import Proof.Synthesis.Basic
import Proof.Completeness.Basic

/-!
# Proof/Presentation

§2.4 Monoid presentations: Theorem 3.1 as an isomorphism
`PresentedMonoid ℛ ≃* U_n(D[i])`, assembled from generation (Corollary 2.13), soundness and
completeness, as in the paper's remark that a sound and complete presentation determines
the monoid up to isomorphism.
-/

namespace Gaussian

variable {n : ℕ}

/-- A generator, as an element of `U_n(D[i])`. -/
noncomputable def genU (n : ℕ) (g : Gen n) : U n := ⟨g.mat, g.mat_mem_U⟩

lemma coe_lift_genU (w : FreeMonoid (Gen n)) :
    ((FreeMonoid.lift (genU n) w : U n) : Matrix (Fin n) (Fin n) ℂ) = eval w := by
  have : (U n).subtype.comp (FreeMonoid.lift (genU n)) = eval := FreeMonoid.hom_eq fun _ => rfl
  exact DFunLike.congr_fun this w

/-- The homomorphism from the presented monoid, well defined by soundness. -/
noncomputable def presHom (n : ℕ) : PresentedMonoid (Rel (n := n)) →* U n :=
  PresentedMonoid.lift (genU n) fun _ _ h =>
    Subtype.ext (by rw [coe_lift_genU, coe_lift_genU]; exact Rel.eval_eq h)

lemma presHom_mk (w : FreeMonoid (Gen n)) :
    ((presHom n (PresentedMonoid.mk _ w) : U n) : Matrix (Fin n) (Fin n) ℂ) = eval w :=
  coe_lift_genU w

end Gaussian

namespace Gaussian.Proof

open Gaussian

theorem presentation : Presentation := by
  intro n
  refine ⟨MulEquiv.ofBijective (presHom n) ⟨fun x y hxy => ?_, fun M => ?_⟩, fun g => rfl⟩
  · induction x using PresentedMonoid.inductionOn with | _ w
    induction y using PresentedMonoid.inductionOn with | _ v
    refine PresentedMonoid.mk_eq_mk_iff.2 (completeness n w v ?_)
    have := congrArg Subtype.val hxy
    rwa [presHom_mk, presHom_mk] at this
  · obtain ⟨w, hw⟩ := (generation n M).1 M.2
    exact ⟨PresentedMonoid.mk _ w, Subtype.ext (by rw [presHom_mk, hw])⟩

end Gaussian.Proof

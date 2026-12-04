import Proof.MainLemma.Basic

/-!
# Proof/Completeness

Completeness (Theorem 3.1, `⊆` direction), by induction on `n`. The transversal `T` of
`Proof/Completeness/Transversal` and the Schreier step of `Proof/MainLemma` show that every
element of `Q (n+1)` has the form `T(M e_L) · ι(y)`, where `M` is its matrix. If `M = I`,
then `T(e_L) = 1`, so the element is `ι(y)` with `y` of matrix `I`; by induction `y = 1`.
See `DIFFERENCES.md` for how this departs from the paper's argument.
-/

namespace Gaussian

open Complex Matrix

lemma cls_decomp {n : ℕ} (w : FreeMonoid (Gen (n + 1))) :
    ∃ y : Q n, cls w = T (eval w *ᵥ eL n) * ι n y := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact ⟨1, by simp [T_eL]⟩
  | of_mul g w ih =>
    obtain ⟨y, hy⟩ := ih
    have hv : IsUnitVec (eval w *ᵥ eL n) := isUnitVec_eL.eval w
    obtain ⟨y', hy'⟩ := schreier g hv
    refine ⟨y' * y, ?_⟩
    rw [map_mul, cls_of, hy, ← mul_assoc, hy', map_mul, mul_assoc, map_mul, eval,
      FreeMonoid.lift_eval_of, Matrix.mulVec_mulVec]

lemma evalQ_eq_one {n : ℕ} {x : Q n} (h : evalQ n x = 1) : x = 1 := by
  induction n with
  | zero =>
    obtain ⟨w, rfl⟩ := cls_surjective x
    have : w = 1 := by
      induction w using FreeMonoid.inductionOn' with
      | one => rfl
      | of_mul g _ _ => cases g <;> exact Fin.elim0 ‹_›
    rw [this, map_one]
  | succ n ih =>
    obtain ⟨w, rfl⟩ := cls_surjective x
    obtain ⟨y, hy⟩ := cls_decomp w
    have hw : eval w = 1 := h
    rw [hw, Matrix.one_mulVec, T_eL, one_mul] at hy
    rw [hy] at h ⊢
    rw [ih (x := y), map_one]
    apply embedMat_injective
    rw [← evalQ_ι, h, embedMat_one]

lemma evalQ_injective (n : ℕ) : Function.Injective (evalQ n) := by
  intro x y h
  have : evalQ n (x * y⁻¹) = 1 := by
    rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.1 (evalQ_eq_one this)

namespace Proof

theorem completeness : Completeness := fun n w v h =>
  cls_eq_iff.1 (evalQ_injective n (by simpa using h))

end Proof

end Gaussian

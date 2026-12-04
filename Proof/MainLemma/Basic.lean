import Proof.Completeness.Transversal

/-!
# Proof/MainLemma

The Schreier step, which replaces the paper's Main Lemma (Lemma 3.7): for every generator
`g` and unit vector `v`, the element `g · T(v)` of `Q (n+1)` differs from `T(g v)` by an
element of the image of `ι : Q n → Q (n+1)`. The proof follows the case analysis of the
appendix, using the relations derived there (Figure 2).
-/

namespace Gaussian

open Complex Matrix

variable {n : ℕ}

/-- The Schreier step. -/
theorem schreier (g : Gen (n + 1)) {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) :
    ∃ y : Q n, gq g * T v = T (g.mat *ᵥ v) * ι n y := by
  sorry

end Gaussian

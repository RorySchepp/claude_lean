import Statement
import Proof.Presentation.Basic
import StatementCS3
import Proof.CS3.Presentation

/-!
# Main results

Each main result of the paper is proved here in one line from `Proof/`, followed by
`#print axioms`; the expected output is `propext`, `Classical.choice`, `Quot.sound` only.

The second part covers the 3-qubit Clifford+CS paper (arXiv:2306.08530, statements in
`StatementCS3.lean`). Its completeness is not yet proved, so `CS3.completeness` and
`CS3.presentation` still print `sorryAx`; see `GAPS.md`.
-/

namespace Gaussian

/-- Corollary 2.13. -/
theorem generation : Generation := Proof.generation

/-- Theorem 2.16. -/
theorem synthesisCorrect : SynthesisCorrect := Proof.synthesisCorrect

/-- Theorem 3.1, soundness. -/
theorem soundness : Soundness := Proof.soundness

/-- Theorem 3.1, completeness. -/
theorem completeness : Completeness := Proof.completeness

/-- Theorem 3.1, as an isomorphism `PresentedMonoid ℛ ≃* U_n(D[i])`. -/
theorem presentation : Presentation := Proof.presentation

end Gaussian

namespace CS3

/-- Theorem 3.2 of arXiv:2306.08530, soundness. -/
theorem soundness : Soundness := Proof.soundness

/-- Theorem 3.2 of arXiv:2306.08530, completeness. (Not yet proved: uses `sorry`.) -/
theorem completeness : Completeness := Proof.completeness

/-- Theorem 3.2 of arXiv:2306.08530, as an isomorphism `PresentedMonoid 𝒮_X ≃* CliffordCS(3)`. -/
theorem presentation : Presentation := Proof.presentation

end CS3

#print axioms Gaussian.generation
#print axioms Gaussian.synthesisCorrect
#print axioms Gaussian.soundness
#print axioms Gaussian.completeness
#print axioms Gaussian.presentation
#print axioms CS3.soundness
#print axioms CS3.completeness
#print axioms CS3.presentation

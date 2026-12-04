import Statement
import Proof.Presentation.Basic

/-!
# Main results

Each main result of the paper is proved here in one line from `Proof/`, followed by
`#print axioms`; the expected output is `propext`, `Classical.choice`, `Quot.sound` only.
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

#print axioms Gaussian.generation
#print axioms Gaussian.synthesisCorrect
#print axioms Gaussian.soundness
#print axioms Gaussian.completeness
#print axioms Gaussian.presentation

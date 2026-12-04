import Proof.MainLemma.XStep
import Proof.MainLemma.KStep
import Proof.MainLemma.Base

/-!
# Proof/MainLemma

The Schreier step, which replaces the paper's Main Lemma (Lemma 3.7): for every generator
`g` and unit vector `v`, the element `g · T(v)` of `Q (n+1)` differs from `T(g v)` by an
element of the image of `ι : Q n → Q (n+1)`. The proof follows the case analysis of the
appendix, using the relations derived there (Figure 2).

We first prove the step for the basic generators (all `i_[a]`, `K_[0,1]` and the
`X_[α,α+1]`) by well-founded induction on the measure `μ v` (`B_all`), and then extend it to
all generators.
-/

namespace Gaussian

open Complex Matrix

variable {n : ℕ}

/-- The Schreier step for the basic generators, at every unit vector. -/
theorem B_all : ∀ v : Fin (n + 1) → ℂ, IsUnitVec v → B v := by
  intro v
  induction hm : μ v using WellFoundedLT.induction generalizing v with
  | _ m ih =>
  intro hv
  have IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u :=
    fun u hu hlt => ih (μ u) hlt u rfl hu
  rcases Nat.eq_zero_or_pos (lde v) with h0 | h0
  · exact B_base hv h0
  · exact ⟨good_phase IH hv hm h0, good_K01 IH hv hm h0,
      fun α β h hab => good_Xadj IH hv hm h0 h hab⟩

lemma lt_bound {u : Fin (n + 1) → ℂ} (N : ℕ) (h : lde u < N) : μ u < toLex (N, 0) := by
  unfold μ; rw [Prod.Lex.toLex_lt_toLex]; exact Or.inl h

/-- The Schreier step. -/
theorem schreier (g : Gen (n + 1)) {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) :
    ∃ y : Q n, gq g * T v = T (g.mat *ᵥ v) * ι n y := by
  have key : Good (gq g) v := by
    cases g with
    | i a => exact (B_all v hv).1 a
    | X a b h =>
      exact good_X_of (c := μ v) (fun u hu => B_all u hu.1) a b h v ⟨hv, rfl⟩
    | K a b h =>
      have hv' : IsUnitVec (evalQ (n + 1) (qK a b h) *ᵥ v) := hv.evalQ _
      exact good_K_of_lt (m := toLex (lde v + lde (evalQ (n + 1) (qK a b h) *ᵥ v) + 1, 0))
        (fun u hu _ => B_all u hu) h hv (lt_bound _ (by omega)) (lt_bound _ (by omega))
  obtain ⟨y, hy⟩ := key
  exact ⟨y, by rw [hy, evalQ_gq]⟩

end Gaussian

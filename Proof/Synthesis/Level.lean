import Proof.Synthesis.Pivot

/-!
# Proof/Synthesis/Level

The level of a matrix (Definition "level", §2.3) and the fact that each syllable produced
by Algorithm 2.14 strictly decreases it (the termination part of Theorem 2.16).
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

/-- The pivot column of `M` at `p`, as a vector. -/
def col (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin n) : Fin n → ℂ := fun a => M a p

/-- The odd entries of `γᵏ v`. -/
noncomputable def oddSet (v : Fin n → ℂ) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun a => IsOdd (γ ^ k * v a)

/-- The level `(p, k, m)` of a matrix, with `p` shifted by one so that `I` has the least
level `(0, 0, 0)`. -/
noncomputable def level (M : Matrix (Fin n) (Fin n) ℂ) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  match pivot M with
  | none => toLex (0, toLex (0, 0))
  | some p => toLex (p.val + 1, toLex (lde (col M p), (oddSet (col M p) (lde (col M p))).card))

lemma level_of_pivot {M : Matrix (Fin n) (Fin n) ℂ} {p : Fin n} (h : pivot M = some p) :
    level M = toLex (p.val + 1, toLex (lde (col M p), (oddSet (col M p) (lde (col M p))).card)) := by
  simp [level, h]

lemma level_of_none {M : Matrix (Fin n) (Fin n) ℂ} (h : pivot M = none) :
    level M = toLex (0, toLex (0, 0)) := by
  simp [level, h]

/-- Core of the base case: a syllable that fixes all columns beyond the pivot and turns
the pivot column into `eₚ` decreases the level. -/
lemma level_lt_of_fix {M A : Matrix (Fin n) (Fin n) ℂ} {p : Fin n} (hp : pivot M = some p)
    (hA : ∀ q, p < q → FixesCol A q) (hcol : FixesCol (A * M) p) :
    level (A * M) < level M := by
  have hfix : ∀ q, p < q → FixesCol (A * M) q :=
    fun q hq => (hA q hq).mul ((pivot_eq_some hp).2 q hq)
  rw [level_of_pivot hp]
  rcases pivot_le hfix with h | ⟨p', h, -, hlt⟩
  · rw [level_of_none h, Prod.Lex.toLex_lt_toLex]; left; simp
  · rw [level_of_pivot h, Prod.Lex.toLex_lt_toLex]; left
    have := hlt hcol
    simp only [Fin.lt_def] at this
    simp only; omega

/-- Core of the row-operation case. -/
lemma level_lt_of_row_op {M A : Matrix (Fin n) (Fin n) ℂ} {p : Fin n} (hp : pivot M = some p)
    (hA : ∀ q, p < q → FixesCol A q)
    (h1 : ∀ a, γ ^ lde (col M p) * (A * M) a p ∈ ZI)
    (h2 : ∃ j ∈ oddSet (col M p) (lde (col M p)), ¬ IsOdd (γ ^ lde (col M p) * (A * M) j p))
    (h3 : ∀ a, IsOdd (γ ^ lde (col M p) * (A * M) a p) → IsOdd (γ ^ lde (col M p) * M a p)) :
    level (A * M) < level M := by
  have hfix : ∀ q, p < q → FixesCol (A * M) q :=
    fun q hq => (hA q hq).mul ((pivot_eq_some hp).2 q hq)
  rw [level_of_pivot hp]
  rcases pivot_le hfix with h | ⟨p', h, hle, -⟩
  · rw [level_of_none h, Prod.Lex.toLex_lt_toLex]; left; simp
  rw [level_of_pivot h, Prod.Lex.toLex_lt_toLex]
  rcases lt_or_eq_of_le hle with hlt | rfl
  · left; simp only [Fin.lt_def] at hlt; simp only; omega
  right
  refine ⟨rfl, ?_⟩
  simp only
  rw [Prod.Lex.toLex_lt_toLex]
  have hle' : lde (col (A * M) p') ≤ lde (col M p') := lde_le h1
  rcases lt_or_eq_of_le hle' with hlt | heq
  · left; exact hlt
  right
  refine ⟨heq, ?_⟩
  simp only
  rw [heq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨j, hj, hj'⟩ := h2
    exact ⟨j, hj, fun hmem => hj' (Finset.mem_filter.1 hmem).2⟩
  · intro a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3 a (Finset.mem_filter.1 ha).2⟩

end Gaussian

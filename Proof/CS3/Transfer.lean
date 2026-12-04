import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.Congruence.Defs

/-!
# Proof/CS3/Transfer

The Reidemeister–Schreier step in the form used here: completeness passes from a presentation
of a group to a presentation of a subgroup.

Let `(Γ, R_Γ)` present a group `G`, and let `H ≤ G` be a subgroup with generators `Λ`.
Fix a set `C` of cosets with a base coset `c₀`, and for each coset `c` and generator `x ∈ Γ`
a word `E c x` over `Λ` (the Schreier generator for `t_c x t_{c·x}⁻¹`). Rewriting a word over
`Γ` letter by letter, while tracking the coset, gives a word `ψ c u` over `Λ`.

If every relation of `R_Γ` is rewritten into a consequence of the relations of `Λ`, from every
coset, and if each generator `s ∈ Λ`, written as a word `f s` over `Γ`, rewrites back to a word
equivalent to `s`, then any two words over `Λ` whose images under `f` are `R_Γ`-equivalent are
already equivalent over `Λ`. (Theorem `transfer`.)

Nothing here mentions matrices: the hypotheses are purely about words, and the proof is a short
induction. That the words `E c x` denote the right elements is never needed.
-/

namespace CS3.Transfer

variable {Γ Λ C : Type*}

/-- The coset reached from `c` after reading the word `u`. -/
def endC (act : Γ → C → C) : C → List Γ → C
  | c, [] => c
  | c, x :: u => endC act (act x c) u

/-- Schreier rewriting of a word `u` over `Γ`, starting in coset `c`. -/
def psi (act : Γ → C → C) (E : C → Γ → FreeMonoid Λ) : C → List Γ → FreeMonoid Λ
  | _, [] => 1
  | c, x :: u => E c x * psi act E (act x c) u

variable (act : Γ → C → C) (E : C → Γ → FreeMonoid Λ)

lemma endC_append (c : C) (u v : List Γ) : endC act c (u ++ v) = endC act (endC act c u) v := by
  induction u generalizing c with
  | nil => rfl
  | cons x u ih => exact ih _

lemma psi_append (c : C) (u v : List Γ) :
    psi act E c (u ++ v) = psi act E c u * psi act E (endC act c u) v := by
  induction u generalizing c with
  | nil => simp [psi, endC]
  | cons x u ih => simp only [List.cons_append, psi, endC, ih, mul_assoc]

/-- Two words are interchangeable if, from every coset, they end in the same coset and rewrite to
equivalent words. This is a congruence. -/
def schreierCon (RΛ : Con (FreeMonoid Λ)) : Con (FreeMonoid Γ) where
  r a b := ∀ c, endC act c a.toList = endC act c b.toList ∧
    RΛ (psi act E c a.toList) (psi act E c b.toList)
  iseqv :=
    ⟨fun _ _ => ⟨rfl, RΛ.refl _⟩,
      fun h c => ⟨(h c).1.symm, RΛ.symm (h c).2⟩,
      fun h h' c => ⟨(h c).1.trans (h' c).1, RΛ.trans (h c).2 (h' c).2⟩⟩
  mul' := by
    intro a b a' b' h h' c
    simp only [FreeMonoid.toList_mul, endC_append, psi_append]
    rw [(h c).1]
    exact ⟨(h' _).1, RΛ.mul (h c).2 (h' _).2⟩

/-- **Completeness transfers to the subgroup** (Reidemeister–Schreier, monoid form). -/
theorem transfer (RΓ : FreeMonoid Γ → FreeMonoid Γ → Prop) (RΛ : Con (FreeMonoid Λ))
    (c₀ : C) (f : Λ → FreeMonoid Γ)
    (H1 : ∀ l r, RΓ l r → ∀ c, endC act c l.toList = endC act c r.toList ∧
      RΛ (psi act E c l.toList) (psi act E c r.toList))
    (H2 : ∀ s, endC act c₀ (f s).toList = c₀ ∧
      RΛ (psi act E c₀ (f s).toList) (FreeMonoid.of s))
    {u u' : FreeMonoid Λ} (h : conGen RΓ (FreeMonoid.lift f u) (FreeMonoid.lift f u')) :
    RΛ u u' := by
  have hle : conGen RΓ ≤ schreierCon act E RΛ := Con.conGen_le.2 fun l r hlr => H1 l r hlr
  -- Rewriting `f u` from the base coset gives back `u`.
  have back : ∀ u : FreeMonoid Λ, endC act c₀ (FreeMonoid.lift f u).toList = c₀ ∧
      RΛ (psi act E c₀ (FreeMonoid.lift f u).toList) u := by
    intro u
    induction u using FreeMonoid.inductionOn' with
    | one => exact ⟨rfl, RΛ.refl _⟩
    | of_mul s u ih =>
      rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.toList_mul, endC_append, psi_append,
        (H2 s).1, ih.1]
      exact ⟨rfl, RΛ.mul (H2 s).2 ih.2⟩
  have := (hle h c₀).2
  exact RΛ.trans (RΛ.symm (back u).2) (RΛ.trans this (back u').2)

end CS3.Transfer

import Statement
import Proof.CS3.Coxeter

/-!
# Proof/CS3/U8

A presentation of `U_8(ℤ[½,i])` with nine generators, used as the starting point of the
Reidemeister–Schreier step for `CliffordCS(3)`:

* `i₀ = i_[0]`, `K₀₁ = K_[0,1]`, and the adjacent swaps `X_a = X_[a,a+1]` for `a < 7`;
* the relations `RelA`: the Coxeter relations of the `X_a`, and eleven relations involving
  `i₀` and `K₀₁` (the base instances of the relations of Figure 1 of arXiv:2105.14047).

This file holds the definitions, and the finite facts about the conjugating words that the
symmetry argument needs, each checked by `decide`. The argument itself is in
`Proof/CS3/Symmetry.lean`. The presentation and the reduction follow Step 2 of the Agda proof
accompanying arXiv:2306.08530, with one change: the permutation part is handled once and for all by
the Coxeter presentation of `S₈` (`Proof/CS3/Coxeter.lean`).

The other one- and two-level generators are conjugates of these: `i_[j] = P i₀ P⁻¹` where the word
`P` in swaps sends `0 ↦ j`, and `K_[j,k] = P K₀₁ P⁻¹` where `P` sends `0 ↦ j, 1 ↦ k`. The words `P`
are computed by bubble sort (`wordOf`).
-/

namespace CS3.U8

open Equiv Coxeter

/-! ### Words in adjacent transpositions, computed by bubble sort -/

/-- One bubble-sort pass from position `p`, carrying the element `cur`; returns the new list and
the positions swapped. -/
def bpass (p cur : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([cur], [])
  | y :: rest =>
    if y < cur then
      let r := bpass (p + 1) cur rest
      (y :: r.1, p :: r.2)
    else
      let r := bpass (p + 1) y rest
      (cur :: r.1, r.2)

/-- One full pass. -/
def pass : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: rest => bpass 0 x rest

/-- The swaps of bubble sort, with `fuel` passes. -/
def sortSwaps : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, l => let r := pass l; r.2 ++ sortSwaps n r.1

/-- A word in adjacent transpositions for a permutation of `{0, …, 7}` (correct on the
permutations used here; each use is checked by `decide`). -/
def wordOf (σ : Perm ℕ) : List ℕ := (sortSwaps 8 ((List.range 8).map σ)).reverse

/-- Do two permutations agree on `{0, …, 7}`? -/
def agree (σ τ : Perm ℕ) : Bool := (List.range 8).all fun p => σ p == τ p

/-- Are all letters of a word in `[lo, 7)`? -/
def inRange (lo : ℕ) (l : List ℕ) : Bool := l.all fun a => lo ≤ a && a < 7

lemma lt_of_inRange {lo : ℕ} {l : List ℕ} (h : inRange lo l = true) : ∀ a ∈ l, a < 7 := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

lemma ge_of_inRange {lo : ℕ} {l : List ℕ} (h : inRange lo l = true) : ∀ a ∈ l, lo ≤ a := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

lemma permOf_eq_of_agree {l l' : List ℕ} (hl : inRange 0 l = true) (hl' : inRange 0 l' = true)
    (h : agree (permOf l) (permOf l') = true) : permOf l = permOf l' := by
  ext p
  by_cases hp : p < 8
  · have := List.all_eq_true.1 h p (List.mem_range.2 hp)
    simpa using this
  · rw [permOf_fix (lt_of_inRange hl) (by omega), permOf_fix (lt_of_inRange hl') (by omega)]

/-! ### The conjugating words -/

/-- `P` with `P 0 = j`, used for `i_[j]`. -/
def P1 (j : ℕ) : List ℕ := wordOf (swap 0 j)

/-- A permutation with `0 ↦ j`, `1 ↦ k`. -/
def σ2 (j k : ℕ) : Perm ℕ := swap 0 j * swap 1 (swap 0 j k)

/-- `P` with `P 0 = j`, `P 1 = k`, used for `K_[j,k]`. -/
def P2 (j k : ℕ) : List ℕ := wordOf (σ2 j k)

/-- A word for the transposition `(j k)`, used for `X_[j,k]`. -/
def XL (j k : ℕ) : List ℕ := wordOf (swap j k)

/-! ### Finite facts, checked by `decide` -/

lemma P1_spec : ∀ j < 8, inRange 0 (P1 j) = true ∧ permOf (P1 j) 0 = j := by decide +kernel

lemma P2_spec : ∀ j < 8, ∀ k < 8, j ≠ k →
    inRange 0 (P2 j k) = true ∧ permOf (P2 j k) 0 = j ∧ permOf (P2 j k) 1 = k := by decide +kernel

lemma XL_spec : ∀ j < 8, ∀ k < 8, inRange 0 (XL j k) = true ∧
    agree (permOf (XL j k)) (swap j k) = true := by decide +kernel

lemma P1_zero : P1 0 = [] := by decide +kernel

lemma P2_zero_one : P2 0 1 = [] := by decide +kernel

lemma XL_adj : XL 0 1 = [0] ∧ XL 1 2 = [1] ∧ XL 2 3 = [2] := by decide +kernel

/-! ### Generators and relations -/

/-- The nine generators. -/
inductive GA where
  | i0 | K01 | X (a : Fin 7)
  deriving DecidableEq

/-- Words. -/
abbrev W := FreeMonoid GA

/-- The swap `X_[a,a+1]` (the empty word if `a ≥ 7`). -/
def xw (a : ℕ) : W := if h : a < 7 then .of (.X ⟨a, h⟩) else 1

/-- A word in swaps. -/
def pw (l : List ℕ) : W := prodW xw l

/-- `i₀`. -/
def i0w : W := .of .i0

/-- `K₀₁`. -/
def Kw : W := .of .K01

/-- `i_[j] = P i₀ P⁻¹`. -/
def igw (j : ℕ) : W := pw (P1 j) * i0w * pw (P1 j).reverse

/-- `K_[j,k] = P K₀₁ P⁻¹`. -/
def Kgw (j k : ℕ) : W := pw (P2 j k) * Kw * pw (P2 j k).reverse

/-- `X_[j,k]`. -/
def Xgw (j k : ℕ) : W := pw (XL j k)

/-- The relations. -/
inductive RelA : W → W → Prop
  /- Coxeter relations of `S₈`. -/
  | sq (a : ℕ) (ha : a < 7) : RelA (xw a * xw a) 1
  | comm (a b : ℕ) (hb : b < 7) (hab : a + 2 ≤ b) : RelA (xw a * xw b) (xw b * xw a)
  | braid (a : ℕ) (ha : a + 1 < 7) :
      RelA (xw a * xw (a + 1) * xw a) (xw (a + 1) * xw a * xw (a + 1))
  /- `i₀` and its stabilizer; relations 1 and 4. -/
  | i4 : RelA (i0w ^ 4) 1
  | iX (a : ℕ) (h1 : 1 ≤ a) (ha : a < 7) : RelA (i0w * xw a) (xw a * i0w)
  | ii : RelA (igw 1 * i0w) (i0w * igw 1)
  /- `K₀₁` and its stabilizer; relations 6 and 9. -/
  | KX (a : ℕ) (h2 : 2 ≤ a) (ha : a < 7) : RelA (Kw * xw a) (xw a * Kw)
  | iK : RelA (igw 2 * Kw) (Kw * igw 2)
  | KK : RelA (Kgw 2 3 * Kw) (Kw * Kgw 2 3)
  /- Relations 13–17 at the indices `0, 1, 2, 3`. -/
  | r13 : RelA (Kw * igw 1 ^ 2) (xw 0 * Kw)
  | r14 : RelA (Kw * igw 1 ^ 3) (igw 1 * Kw * igw 1 * Kw)
  | r15 : RelA (Kw * i0w * igw 1) (i0w * igw 1 * Kw)
  | r16 : RelA (Kw ^ 2 * i0w * igw 1) 1
  | r17 : RelA (Kw * Kgw 2 3 * Kgw 0 2 * Kgw 1 3) (Kgw 0 2 * Kgw 1 3 * Kw * Kgw 2 3)

/-- The translation of the generators of arXiv:2105.14047 at `n = 8`. -/
def gA : Gaussian.Gen 8 → W
  | .i j => igw j
  | .X j k _ => Xgw j k
  | .K j k _ => Kgw j k

end CS3.U8

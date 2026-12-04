import Mathlib

/-!
# Statement

Formalization of X. Bian and P. Selinger,
*Generators and Relations for `U_n(ℤ[1/2, i])`* (arXiv:2105.14047v2, QPL 2021).

This file contains only the readable definitions and the main results, stated as
`Prop`-valued definitions. It imports only Mathlib. Proofs live in `Proof/`, and
`Main.lean` proves each statement in one line.

Conventions, following the paper:
* Matrices are `n × n` complex matrices indexed by `Fin n` (rows/columns numbered from `0`).
* A word `[g₁, …, gₘ]` evaluates to the matrix product `g₁ ⋯ gₘ`.
* Presentations are "in the monoid sense" (paper §2.4): `U_n(D[i])` is a submonoid of the
  matrix monoid, and the relations generate a monoid congruence on words.
-/

namespace Gaussian

open Complex Matrix

/-! ## §2.1 Rings -/

/-- The Gaussian integers `ℤ[i] = {a + bi | a, b ∈ ℤ}`, as a subring of `ℂ`. -/
def ZI : Subring ℂ := GaussianInt.toComplex.range

/-- The ring `D[i] = ℤ[1/2, i]`: the smallest subring of `ℂ` containing `1/2` and `i`. -/
noncomputable def Di : Subring ℂ := Subring.closure {(1 / 2 : ℂ), I}

/-- The Gaussian prime `γ = 1 + i`. -/
def γ : ℂ := 1 + I

/-- A Gaussian integer is *odd* if it is not divisible by `γ` in `ℤ[i]`. -/
def IsOdd (x : ℂ) : Prop := x ∈ ZI ∧ x / γ ∉ ZI

/-- The least denominator exponent of a vector: the least `k` with `γᵏ v ∈ ℤ[i]ⁿ`. -/
noncomputable def lde {n : ℕ} (v : Fin n → ℂ) : ℕ := sInf {k : ℕ | ∀ a, γ ^ k * v a ∈ ZI}

/-! ## §2.2 One- and two-level matrices -/

/-- The one-level matrix `z_[j]`: the identity, except that entry `(j, j)` is `z`. -/
def oneLevel {n : ℕ} (z : ℂ) (j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun a b => if a = j ∧ b = j then z else (1 : Matrix (Fin n) (Fin n) ℂ) a b

/-- The two-level matrix `U_[j,k]`: the identity, except that rows and columns `j, k`
carry the entries of the `2 × 2` matrix `U`. -/
def twoLevel {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun a b =>
    if a = j ∧ b = j then U 0 0
    else if a = j ∧ b = k then U 0 1
    else if a = k ∧ b = j then U 1 0
    else if a = k ∧ b = k then U 1 1
    else (1 : Matrix (Fin n) (Fin n) ℂ) a b

/-- `X = [[0, 1], [1, 0]]`. -/
def Xmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `K = 1/(1+i) · [[1, 1], [1, -1]]`. -/
noncomputable def Kmat : Matrix (Fin 2) (Fin 2) ℂ := (1 + I)⁻¹ • !![1, 1; 1, -1]

/-! ## §2.3 The group `U_n(D[i])` -/

/-- `U_n(D[i])`: unitary `n × n` matrices with all entries in `D[i]`
(a submonoid of the matrix monoid; it is a group, presented in the monoid sense). -/
def U (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {M | M ∈ unitaryGroup (Fin n) ℂ ∧ ∀ a b, M a b ∈ Di}
  one_mem' := ⟨one_mem _, fun a b => by
    show (1 : Matrix (Fin n) (Fin n) ℂ) a b ∈ Di
    rw [Matrix.one_apply]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]⟩
  mul_mem' := fun {M N} hM hN => ⟨mul_mem hM.1 hN.1, fun a b => by
    show (M * N : Matrix (Fin n) (Fin n) ℂ) a b ∈ Di
    rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (hM.2 a c) (hN.2 c b)⟩

/-! ## §3.1 Generators -/

/-- The generators `𝒢`: `i_[j]`, and `X_[j,k]`, `K_[j,k]` for `j < k`. -/
inductive Gen (n : ℕ) where
  | i (j : Fin n) : Gen n
  | X (j k : Fin n) (h : j < k) : Gen n
  | K (j k : Fin n) (h : j < k) : Gen n
  deriving DecidableEq

/-- The matrix denoted by a generator. -/
noncomputable def Gen.mat {n : ℕ} : Gen n → Matrix (Fin n) (Fin n) ℂ
  | .i j => oneLevel I j
  | .X j k _ => twoLevel Xmat j k
  | .K j k _ => twoLevel Kmat j k

/-- The semantics `⟦-⟧` of words: `⟦g₁ ⋯ gₘ⟧ = g₁ ⋯ gₘ`. -/
noncomputable def eval {n : ℕ} : FreeMonoid (Gen n) →* Matrix (Fin n) (Fin n) ℂ :=
  FreeMonoid.lift Gen.mat

/-! ## §3.1 The relations of Figure 1

In each relation the indices are distinct, and whenever `X_[a,b]` or `K_[a,b]` is
mentioned, `a < b`. A generator stands for the one-letter word. -/

section Relations

variable {n : ℕ}

local notation "i_[" j "]" => FreeMonoid.of (Gen.i j)
local notation "X_[" j ", " k "]" => FreeMonoid.of (Gen.X j k ‹_›)
local notation "K_[" j ", " k "]" => FreeMonoid.of (Gen.K j k ‹_›)
local notation "ε" => (1 : FreeMonoid (Gen _))

/-- The relations `ℛ` of Figure 1, labelled as in the paper. -/
inductive Rel : FreeMonoid (Gen n) → FreeMonoid (Gen n) → Prop
  /- Orders of the generators. -/
  | r1 (j : Fin n) : Rel (i_[j] ^ 4) ε
  | r2 (j k : Fin n) (_ : j < k) : Rel (X_[j, k] ^ 2) ε
  | r3 (j k : Fin n) (_ : j < k) : Rel (K_[j, k] ^ 8) ε
  /- Generators with disjoint indices commute. -/
  | r4 (j k : Fin n) (_ : j ≠ k) : Rel (i_[j] * i_[k]) (i_[k] * i_[j])
  | r5 (j k l : Fin n) (_ : k < l) (_ : j ≠ k) (_ : j ≠ l) :
      Rel (i_[j] * X_[k, l]) (X_[k, l] * i_[j])
  | r6 (j k l : Fin n) (_ : k < l) (_ : j ≠ k) (_ : j ≠ l) :
      Rel (i_[j] * K_[k, l]) (K_[k, l] * i_[j])
  | r7 (j k l m : Fin n) (_ : j < k) (_ : l < m) (_ : j ≠ l) (_ : j ≠ m) (_ : k ≠ l) (_ : k ≠ m) :
      Rel (X_[j, k] * X_[l, m]) (X_[l, m] * X_[j, k])
  | r8 (j k l m : Fin n) (_ : j < k) (_ : l < m) (_ : j ≠ l) (_ : j ≠ m) (_ : k ≠ l) (_ : k ≠ m) :
      Rel (X_[j, k] * K_[l, m]) (K_[l, m] * X_[j, k])
  | r9 (j k l m : Fin n) (_ : j < k) (_ : l < m) (_ : j ≠ l) (_ : j ≠ m) (_ : k ≠ l) (_ : k ≠ m) :
      Rel (K_[j, k] * K_[l, m]) (K_[l, m] * K_[j, k])
  /- `X_[j,k]` swaps the indices `j` and `k` in other generators. -/
  | r10 (j k : Fin n) (_ : j < k) : Rel (i_[k] * X_[j, k]) (X_[j, k] * i_[j])
  | r11 (j k l : Fin n) (_ : j < k) (_ : k < l) (_ : j < l) :
      Rel (X_[k, l] * X_[j, k]) (X_[j, k] * X_[j, l])
  | r11' (j k l : Fin n) (_ : j < k) (_ : k < l) (_ : j < l) :
      Rel (X_[j, l] * X_[k, l]) (X_[k, l] * X_[j, k])
  | r12 (j k l : Fin n) (_ : j < k) (_ : k < l) (_ : j < l) :
      Rel (K_[k, l] * X_[j, k]) (X_[j, k] * K_[j, l])
  | r12' (j k l : Fin n) (_ : j < k) (_ : k < l) (_ : j < l) :
      Rel (K_[j, l] * X_[k, l]) (X_[k, l] * K_[j, k])
  /- Additional properties of the generators. -/
  | r13 (j k : Fin n) (_ : j < k) : Rel (K_[j, k] * i_[k] ^ 2) (X_[j, k] * K_[j, k])
  | r14 (j k : Fin n) (_ : j < k) :
      Rel (K_[j, k] * i_[k] ^ 3) (i_[k] * K_[j, k] * i_[k] * K_[j, k])
  | r15 (j k : Fin n) (_ : j < k) :
      Rel (K_[j, k] * i_[j] * i_[k]) (i_[j] * i_[k] * K_[j, k])
  | r16 (j k : Fin n) (_ : j < k) : Rel (K_[j, k] ^ 2 * i_[j] * i_[k]) ε
  | r17 (j k l m : Fin n) (_ : j < k) (_ : l < m) (_ : j < l) (_ : k < m)
      (_ : j ≠ m) (_ : k ≠ l) :
      Rel (K_[j, k] * K_[l, m] * K_[j, l] * K_[k, m]) (K_[j, l] * K_[k, m] * K_[j, k] * K_[l, m])

end Relations

/-- `w ∼_ℛ v`: the consequences of `ℛ`, i.e. the smallest congruence containing `ℛ`. -/
def RelEquiv (n : ℕ) : Con (FreeMonoid (Gen n)) := conGen (Rel (n := n))

/-! ## §2.3 The exact synthesis algorithm (Algorithm 2.12)

Output words use `K⁷` for `K†`, as in the paper's definition of normal words. -/

section Synthesis

variable {n : ℕ}

/-- `X_[a,b]` or `X_[b,a]`, whichever has its indices in increasing order. -/
def Gen.X' (a b : Fin n) (h : a ≠ b) : Gen n :=
  if hab : a < b then .X a b hab else .X b a (lt_of_le_of_ne (not_lt.1 hab) h.symm)

open scoped Classical in
/-- The pivot column of `M`: the greatest `p` with `M eₚ ≠ eₚ`; `none` iff `M = I`. -/
noncomputable def pivot (M : Matrix (Fin n) (Fin n) ℂ) : Option (Fin n) :=
  let S := Finset.univ.filter fun p => ∃ a, M a p ≠ (1 : Matrix (Fin n) (Fin n) ℂ) a p
  if h : S.Nonempty then some (S.max' h) else none

open scoped Classical in
/-- One step of Algorithm 2.12: the syllable `S` produced in step 3 for the current `M`,
or `none` if `M = I` (step 2). Values for non-unitary inputs are irrelevant.
* (a) `k = 0`: the pivot column has a unique non-zero entry `vₘ`; with `iᵉ vₘ = 1`, the
  syllable is `i_[m]ᵉ` if `m = p` and `X_[m,p] i_[m]ᵉ` otherwise (Corollary 2.6).
* (b) `k > 0`: with `j < ℓ` the first two odd entries of `γᵏ v` and `q ∈ {0, 1}` such that
  `γᵏvⱼ ≡ iᵠ γᵏv_ℓ (mod γ²)`, the syllable is `K†_[j,ℓ] i_[ℓ]ᵠ` (Lemma 2.8). -/
noncomputable def step (M : Matrix (Fin n) (Fin n) ℂ) : Option (List (Gen n)) :=
  match pivot M with
  | none => none
  | some p =>
    let v : Fin n → ℂ := fun a => M a p
    let k := lde v
    if k = 0 then
      let nz := Finset.univ.filter fun a => v a ≠ 0
      if h : nz.Nonempty then
        let m := nz.min' h
        let e := sInf {e : ℕ | I ^ e * v m = 1}
        if hmp : m = p then some (List.replicate e (.i m))
        else some (Gen.X' m p hmp :: List.replicate e (.i m))
      else some []
    else
      let w : Fin n → ℂ := fun a => γ ^ k * v a
      let odd := Finset.univ.filter fun a => IsOdd (w a)
      if h : odd.Nonempty then
        let j := odd.min' h
        if h' : (odd.erase j).Nonempty then
          let l := (odd.erase j).min' h'
          if hjl : j < l then
            let q := if (w j - w l) / γ ^ 2 ∈ ZI then 0 else 1
            some (List.replicate 7 (.K j l hjl) ++ List.replicate q (.i l))
          else some []
        else some []
      else some []

/-- Run Algorithm 2.12 on `M` for at most `fuel` iterations of steps 2–4. Returns the
output `G⃗ = Sₘ ⋯ S₁` (later syllables prepended), or `none` if the fuel ran out. -/
noncomputable def synthesize : ℕ → Matrix (Fin n) (Fin n) ℂ → Option (List (Gen n))
  | 0, _ => none
  | fuel + 1, M =>
    match step M with
    | none => some []
    | some S => (synthesize fuel (eval (FreeMonoid.ofList S) * M)).map (· ++ S)

end Synthesis

/-! ## Main results -/

/-- **Corollary 2.11 (generation).** A complex matrix is unitary with entries in `D[i]`
if and only if it is a product of generators. -/
def Generation : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M ∈ U n ↔ ∃ w : FreeMonoid (Gen n), eval w = M

/-- **Theorem 2.14 (correctness of exact synthesis).** On every `M ∈ U_n(D[i])`,
Algorithm 2.12 terminates and outputs a word `G⃗` with `⟦G⃗⟧ M = I`. -/
def SynthesisCorrect : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), M ∈ U n →
    ∃ (fuel : ℕ) (w : List (Gen n)),
      synthesize fuel M = some w ∧ eval (FreeMonoid.ofList w) * M = 1

/-- **Theorem 3.1, soundness.** Relationally equivalent words denote the same matrix. -/
def Soundness : Prop :=
  ∀ (n : ℕ) (w v : FreeMonoid (Gen n)), RelEquiv n w v → eval w = eval v

/-- **Theorem 3.1, completeness.** Words denoting the same matrix are relationally
equivalent. -/
def Completeness : Prop :=
  ∀ (n : ℕ) (w v : FreeMonoid (Gen n)), eval w = eval v → RelEquiv n w v

/-- **Theorem 3.1 (main theorem), as an isomorphism.** `(𝒢, ℛ)` is a presentation of
`U_n(D[i])`: the monoid presented by `𝒢` and `ℛ` is isomorphic to `U_n(D[i])` via the map
sending each generator to its matrix. -/
def Presentation : Prop :=
  ∀ n : ℕ, ∃ e : PresentedMonoid (Rel (n := n)) ≃* U n,
    ∀ g : Gen n, (e (PresentedMonoid.of _ g) : Matrix (Fin n) (Fin n) ℂ) = g.mat

end Gaussian

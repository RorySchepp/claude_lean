import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Proof/CS3/Coxeter

The Coxeter presentation of the symmetric group: in any monoid, elements `x 0, …, x (m-1)`
with `x a² = 1`, `x a x b = x b x a` for `|a - b| ≥ 2` and `x a x (a+1) x a = x (a+1) x a x (a+1)`
satisfy every relation that the adjacent transpositions `(a a+1)` satisfy.

This is what lets the symmetry argument (`Proof/CS3/Symmetry.lean`) treat words in the swaps
`X_[a,a+1]` purely through the permutations they denote.

Proof: by induction on `m`. Every word equals `h · c_j`, where `h` is a word in the first
`m - 1` generators and `c_j = x (m-1) x (m-2) ⋯ x j` is a descending chain (`j ≤ m`). The chain is
determined by where the permutation sends `m` (it sends `j` there), so two words with the same
permutation have the same `j`, and their `h` parts have the same permutation.

Indices are natural numbers, and permutations are permutations of `ℕ`, which avoids casts
between `Fin` types.
-/

namespace CS3.Coxeter

open Equiv

/-- The adjacent transposition `(a a+1)`. -/
def sw (a : ℕ) : Perm ℕ := swap a (a + 1)

/-- The permutation denoted by a word in adjacent transpositions. -/
def permOf (l : List ℕ) : Perm ℕ := (l.map sw).prod

lemma permOf_nil : permOf [] = 1 := rfl

lemma permOf_cons (a : ℕ) (l : List ℕ) : permOf (a :: l) = sw a * permOf l := by
  simp [permOf]

lemma permOf_append (l l' : List ℕ) : permOf (l ++ l') = permOf l * permOf l' := by
  simp [permOf]

lemma permOf_reverse (l : List ℕ) : permOf l.reverse = (permOf l)⁻¹ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, permOf_append, ih, permOf_cons a l, mul_inv_rev]
    simp [permOf, sw, swap_inv]

/-- A word with all letters `< m` fixes every point `> m`. -/
lemma permOf_fix {m : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a < m) {p : ℕ} (hp : m < p) :
    permOf l p = p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [permOf_cons, Perm.mul_apply, ih fun b hb => hl b (by simp [hb])]
    have := hl a (by simp)
    exact swap_apply_of_ne_of_ne (by omega) (by omega)

variable {M : Type*} [Monoid M]

/-- The product of a word. -/
def prodW (x : ℕ → M) (l : List ℕ) : M := (l.map x).prod

lemma prodW_nil (x : ℕ → M) : prodW x [] = 1 := rfl

lemma prodW_cons (x : ℕ → M) (a : ℕ) (l : List ℕ) : prodW x (a :: l) = x a * prodW x l := by
  simp [prodW]

lemma prodW_append (x : ℕ → M) (l l' : List ℕ) : prodW x (l ++ l') = prodW x l * prodW x l' := by
  simp [prodW]

/-- The Coxeter relations of type `A`, for the first `m` generators. -/
structure IsCox (m : ℕ) (x : ℕ → M) : Prop where
  sq : ∀ a, a < m → x a * x a = 1
  comm : ∀ a b, b < m → a + 2 ≤ b → x a * x b = x b * x a
  braid : ∀ a, a + 1 < m → x a * x (a + 1) * x a = x (a + 1) * x a * x (a + 1)

lemma IsCox.mono {m k : ℕ} {x : ℕ → M} (h : IsCox m x) (hk : k ≤ m) : IsCox k x :=
  ⟨fun a ha => h.sq a (by omega), fun a b hb hab => h.comm a b (by omega) hab,
    fun a ha => h.braid a (by omega)⟩

/-- The transpositions themselves satisfy the Coxeter relations. -/
lemma isCox_sw (m : ℕ) : IsCox m sw := by
  refine ⟨fun a _ => swap_mul_self _ _, fun a b _ hab => ?_, fun a _ => ?_⟩ <;>
    ext p <;> simp only [sw, Perm.mul_apply, swap_apply_def] <;> split_ifs <;> omega

/-- `x a` commutes with a word whose letters are all at distance `≥ 2` from `a`. -/
lemma comm_prodW {m : ℕ} {x : ℕ → M} (hx : IsCox m x) {a : ℕ} {l : List ℕ}
    (ha : a < m) (hl : ∀ b ∈ l, b < m ∧ (a + 2 ≤ b ∨ b + 2 ≤ a)) :
    x a * prodW x l = prodW x l * x a := by
  induction l with
  | nil => simp [prodW]
  | cons b l ih =>
    have hab : x a * x b = x b * x a := by
      rcases hl b (by simp) with ⟨hb, h | h⟩
      · exact hx.comm a b hb h
      · exact (hx.comm b a ha h).symm
    rw [prodW_cons, ← mul_assoc, hab, mul_assoc, ih fun c hc => hl c (by simp [hc]), mul_assoc]

/-- The descending chain `[j+t-1, …, j+1, j]`. -/
def dn (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => (j + t) :: dn j t

lemma mem_dn {j t b : ℕ} : b ∈ dn j t ↔ j ≤ b ∧ b < j + t := by
  induction t with
  | zero => simp [dn]
  | succ t ih => simp only [dn, List.mem_cons, ih]; omega

lemma dn_add (j s t : ℕ) : dn j (s + t) = dn (j + t) s ++ dn j t := by
  induction s with
  | zero => simp [dn]
  | succ s ih =>
    rw [show s + 1 + t = (s + t) + 1 by omega, dn, ih, dn, List.cons_append,
      show j + (s + t) = j + t + s by omega]

lemma dn_succ' (j t : ℕ) : dn j (t + 1) = dn (j + 1) t ++ [j] := by
  rw [dn_add j t 1]; rfl

lemma permOf_dn (j t : ℕ) : permOf (dn j t) j = j + t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [dn_succ', permOf_append, Perm.mul_apply, show permOf [j] = sw j by simp [permOf], sw,
      swap_apply_left, ih]
    omega

/-- A word with all letters in `[lo, hi)` fixes every point outside `[lo, hi]`. -/
lemma permOf_fix' {lo hi : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, lo ≤ a ∧ a < hi) {p : ℕ}
    (hp : p < lo ∨ hi < p) : permOf l p = p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [permOf_cons, Perm.mul_apply, ih fun b hb => hl b (by simp [hb])]
    have := hl a (by simp)
    exact swap_apply_of_ne_of_ne (by omega) (by omega)

/-- **Generation.** A permutation of `ℕ` that fixes every point outside `[lo, hi]` is the
permutation of a word with letters in `[lo, hi)`. -/
theorem exists_word (lo : ℕ) : ∀ (d : ℕ) (σ : Perm ℕ), (∀ p, p < lo ∨ lo + d < p → σ p = p) →
    ∃ l : List ℕ, (∀ a ∈ l, lo ≤ a ∧ a < lo + d) ∧ permOf l = σ := by
  intro d
  induction d with
  | zero =>
    intro σ hσ
    refine ⟨[], by simp, ?_⟩
    ext p
    by_cases hp : p = lo
    · subst hp
      by_contra hne
      have h1 : σ (σ p) = σ p := hσ _ (by
        have : σ p ≠ p := fun h => hne (by simp [permOf_nil, h])
        omega)
      exact hne (by simpa [permOf_nil] using (σ.injective h1).symm)
    · simp [permOf_nil, hσ p (by omega)]
  | succ d ih =>
    intro σ hσ
    set hi := lo + (d + 1)
    set p := σ⁻¹ hi with hpdef
    have hσp : σ p = hi := by simp [hpdef]
    have hp : lo ≤ p ∧ p ≤ hi := by
      by_contra h
      have := hσ p (by omega)
      omega
    set c := dn p (hi - p)
    have hc : ∀ a ∈ c, lo ≤ a ∧ a < hi := fun a ha => by rw [mem_dn] at ha; omega
    have hcp : permOf c p = hi := by rw [permOf_dn]; omega
    obtain ⟨l', hl', hperm⟩ := ih (σ * (permOf c)⁻¹) (by
      intro q hq
      rcases Nat.lt_or_ge (lo + d) q with h | h
      · rcases Nat.lt_or_ge hi q with h' | h'
        · rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 (permOf_fix' hc (Or.inr h')).symm,
            hσ q (by omega)]
        · obtain rfl : q = hi := by omega
          rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 hcp.symm, hσp]
      · rcases hq with hq | hq
        · rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 (permOf_fix' hc (Or.inl hq)).symm,
            hσ q (by omega)]
        · omega)
    refine ⟨l' ++ c, fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · have := hl' a ha; omega
      · exact hc a ha
    · rw [permOf_append, hperm, inv_mul_cancel_right]

/-! ### One step of the normal form

A state `(h, j)` stands for `h · c_j`, where `c_j = dn j (m - j)` for the bound `m`. -/

/-- Multiply the state `(h, j)` on the right by the generator `a`. -/
def step (s : List ℕ × ℕ) (a : ℕ) : List ℕ × ℕ :=
  if a + 1 = s.2 then (s.1, s.2 - 1)
  else if a = s.2 then (s.1, s.2 + 1)
  else if a + 2 ≤ s.2 then (s.1 ++ [a], s.2)
  else (s.1 ++ [a - 1], s.2)

/-- The normal form of a word: the state reached from `([], m)`. -/
def nf (m : ℕ) (l : List ℕ) : List ℕ × ℕ := l.foldl step ([], m)

/-- The invariant: `j ≤ m`, and `h` uses only the first `m - 1` generators. -/
def Inv (m : ℕ) (s : List ℕ × ℕ) : Prop := s.2 ≤ m ∧ ∀ b ∈ s.1, b + 1 < m

lemma step_spec {m : ℕ} {x : ℕ → M} (hx : IsCox m x) {s : List ℕ × ℕ} (hs : Inv m s)
    {a : ℕ} (ha : a < m) :
    Inv m (step s a) ∧
      prodW x s.1 * prodW x (dn s.2 (m - s.2)) * x a =
        prodW x (step s a).1 * prodW x (dn (step s a).2 (m - (step s a).2)) := by
  obtain ⟨h, j⟩ := s
  obtain ⟨hj, hh⟩ := hs
  simp only at hj hh ⊢
  unfold step
  simp only
  split_ifs with h1 h2 h3
  · -- `a = j - 1`: the chain grows by one letter.
    refine ⟨⟨by omega, hh⟩, ?_⟩
    have e : dn (j - 1) (m - (j - 1)) = dn j (m - j) ++ [a] := by
      rw [show m - (j - 1) = (m - j) + 1 by omega, dn_succ', show j - 1 + 1 = j by omega,
        show j - 1 = a by omega]
    rw [e, prodW_append, prodW_cons, prodW_nil, mul_one, mul_assoc]
  · -- `a = j`: the last letter of the chain cancels.
    subst h2
    refine ⟨⟨by omega, hh⟩, ?_⟩
    rw [show m - a = (m - (a + 1)) + 1 by omega, dn_succ', prodW_append, mul_assoc, mul_assoc,
      prodW_cons, prodW_nil, mul_one, hx.sq a ha, mul_one]
  · -- `a ≤ j - 2`: `x a` commutes past the chain.
    refine ⟨⟨hj, fun b hb => ?_⟩, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hh b hb
      · omega
    · rw [prodW_append, mul_assoc, ← comm_prodW hx ha fun b hb => ?_, prodW_cons, prodW_nil,
        mul_one, mul_assoc]
      rw [mem_dn] at hb
      omega
  · -- `a ≥ j + 1`: braid `x a` through the chain; it comes out as `x (a-1)` on the left.
    refine ⟨⟨hj, fun b hb => ?_⟩, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hh b hb
      · omega
    have hsplit : dn j (m - j) = dn (a + 1) (m - (a + 1)) ++ ((a :: [a - 1]) ++ dn j (a - 1 - j)) := by
      rw [show m - j = (m - (a + 1)) + (2 + (a - 1 - j)) by omega, dn_add, dn_add]
      congr 2
      · omega
      · simp [dn]; omega
    rw [hsplit]
    simp only [prodW_append, prodW_cons, prodW_nil, mul_one]
    set T := prodW x (dn (a + 1) (m - (a + 1)))
    set B := prodW x (dn j (a - 1 - j))
    -- `x a` commutes with the bottom part `B`.
    have hbot : B * x a = x a * B :=
      (comm_prodW hx ha fun b hb => by rw [mem_dn] at hb; omega).symm
    -- `x (a-1)` commutes with the top part `T`.
    have htop : T * x (a - 1) = x (a - 1) * T :=
      (comm_prodW hx (by omega) fun b hb => by rw [mem_dn] at hb; omega).symm
    have hbr := hx.braid (a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega] at hbr
    have hmid : x a * (x (a - 1) * (x a * B)) = x (a - 1) * (x a * (x (a - 1) * B)) := by
      calc x a * (x (a - 1) * (x a * B)) = x a * x (a - 1) * x a * B := by simp only [mul_assoc]
        _ = x (a - 1) * x a * x (a - 1) * B := by rw [hbr]
        _ = _ := by simp only [mul_assoc]
    simp only [mul_assoc]
    rw [hbot, hmid, ← mul_assoc T, htop, mul_assoc]

lemma nf_spec {m : ℕ} {x : ℕ → M} (hx : IsCox m x) (l : List ℕ) (hl : ∀ a ∈ l, a < m) :
    Inv m (nf m l) ∧ prodW x l = prodW x (nf m l).1 * prodW x (dn (nf m l).2 (m - (nf m l).2)) := by
  suffices ∀ (s : List ℕ × ℕ), Inv m s → Inv m (l.foldl step s) ∧
      prodW x s.1 * prodW x (dn s.2 (m - s.2)) * prodW x l =
        prodW x (l.foldl step s).1 *
          prodW x (dn (l.foldl step s).2 (m - (l.foldl step s).2)) by
    have := this ([], m) ⟨le_rfl, by simp⟩
    simpa [nf, prodW, dn] using this
  induction l with
  | nil => intro s hs; simpa [prodW] using hs
  | cons a l ih =>
    intro s hs
    obtain ⟨hs', heq⟩ := step_spec hx hs (hl a (by simp))
    obtain ⟨h1, h2⟩ := ih (fun b hb => hl b (by simp [hb])) _ hs'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, ← h2, ← heq, prodW_cons, mul_assoc _ (x a)]

/-- **Coxeter presentation of `S_m+1`.** Words in generators satisfying the Coxeter relations
have equal products whenever the corresponding words in adjacent transpositions denote the
same permutation. -/
theorem prodW_eq_of_permOf_eq {m : ℕ} {x : ℕ → M} (hx : IsCox m x) {l l' : List ℕ}
    (hl : ∀ a ∈ l, a < m) (hl' : ∀ a ∈ l', a < m) (hperm : permOf l = permOf l') :
    prodW x l = prodW x l' := by
  induction m generalizing l l' with
  | zero =>
    cases l with
    | nil => cases l' with
      | nil => rfl
      | cons b _ => exact absurd (hl' b (by simp)) (by omega)
    | cons b _ => exact absurd (hl b (by simp)) (by omega)
  | succ k ih =>
    obtain ⟨⟨hj, hh⟩, hp⟩ := nf_spec hx l hl
    obtain ⟨⟨hj', hh'⟩, hp'⟩ := nf_spec hx l' hl'
    obtain ⟨⟨-, -⟩, hq⟩ := nf_spec (isCox_sw (k + 1)) l hl
    obtain ⟨⟨-, -⟩, hq'⟩ := nf_spec (isCox_sw (k + 1)) l' hl'
    set h := (nf (k + 1) l).1
    set j := (nf (k + 1) l).2
    set h' := (nf (k + 1) l').1
    set j' := (nf (k + 1) l').2
    have hpw : ∀ l : List ℕ, prodW sw l = permOf l := fun _ => rfl
    rw [hpw, hpw, hpw] at hq hq'
    -- The `h` parts fix the point `k + 1`.
    have fixh : ∀ g : List ℕ, (∀ b ∈ g, b + 1 < k + 1) → permOf g (k + 1) = k + 1 := fun g hg =>
      permOf_fix (m := k) (fun b hb => by have := hg b hb; omega) (by omega)
    -- The chains send `j` to `k + 1`, so `j = j'`.
    have hjj : j = j' := by
      have e1 : permOf l j = k + 1 := by
        rw [hq, Perm.mul_apply, permOf_dn, show j + (k + 1 - j) = k + 1 by omega, fixh h hh]
      have e2 : permOf l' j' = k + 1 := by
        rw [hq', Perm.mul_apply, permOf_dn, show j' + (k + 1 - j') = k + 1 by omega, fixh h' hh']
      rw [hperm] at e1
      exact (permOf l').injective (e1.trans e2.symm)
    have hhh : permOf h = permOf h' := by
      have := hq.symm.trans (hperm.trans hq')
      rw [hjj] at this
      exact mul_right_cancel this
    rw [hp, hp', hjj, ih (hx.mono (Nat.le_succ k)) (fun b hb => by have := hh b hb; omega)
      (fun b hb => by have := hh' b hb; omega) hhh]

end CS3.Coxeter

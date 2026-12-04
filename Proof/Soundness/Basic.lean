import Proof.Matrices.Basic

/-!
# Proof/Soundness

§3.1 Soundness: every relation of Figure 1 holds in `U_n(D[i])` (Remark 3.2), hence so
does every consequence of the relations (Remark 2.17).

Each relation is checked entrywise: after case-splitting on whether the row and column
indices equal each of the (at most four) indices in the relation, every entry of both
sides reduces to an explicit complex number.
-/

namespace Gaussian

open Complex Matrix

variable {n : ℕ}

lemma Kmat_apply' : Kmat 0 0 = (1 - I) / 2 ∧ Kmat 0 1 = (1 - I) / 2 ∧
    Kmat 1 0 = (1 - I) / 2 ∧ Kmat 1 1 = -((1 - I) / 2) := by
  have h : (1 + I) * ((1 - I) / 2) = 1 := by ring_nf; rw [I_sq]; ring
  have := inv_eq_of_mul_eq_one_right h
  simp [Kmat, this]

/-- Case split on whether the indices `a`, `b` equal `x`, recording both orientations of
each disequality. -/
macro "idx " a:ident b:ident x:ident : tactic =>
  `(tactic| (rcases eq_or_ne $a $x with h | h <;> (try have := Ne.symm h) <;>
    rcases eq_or_ne $b $x with h' | h' <;> (try have := Ne.symm h')))

/-- Turn `eval w a b` into a product of generator matrices applied at `a b`. -/
macro "rel_pre" : tactic => `(tactic| (
  simp only [map_mul, map_pow, map_one, eval, FreeMonoid.lift_eval_of, Gen.mat, pow_succ,
    pow_zero, one_mul, mul_assoc]))

/-- Evaluate both sides entrywise and compare. -/
macro "rel_post" : tactic => `(tactic| (
  all_goals (obtain ⟨k00, k01, k10, k11⟩ := Kmat_apply')
  all_goals (simp only [twoLevel_mul_apply, oneLevel_mul_apply, oneLevel_apply, twoLevel_apply,
      k00, k01, k10, k11, Xmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, ne_eq,
      not_false_eq_true, ite_true, ite_false, Matrix.one_apply, *] at *)
  all_goals (try simp [Complex.ext_iff]) <;> ring_nf <;> simp))

set_option maxHeartbeats 4000000 in
/-- Every relation of Figure 1 is true in `U_n(D[i])`. -/
lemma Rel.eval_eq {w v : FreeMonoid (Gen n)} (h : Rel w v) : eval w = eval v := by
  induction h with
  | r1 j =>
    ext a b
    rel_pre
    idx a b j
    rel_post
  | r2 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r3 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r4 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r5 j k l h1 h2 h3 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l
    rel_post
  | r6 j k l h1 h2 h3 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l
    rel_post
  | r7 j k l m h1 h2 h3 h4 h5 h6 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : j ≠ m := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : k ≠ m := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    have : l ≠ m := by omega
    have : m ≠ j := by omega
    have : m ≠ k := by omega
    have : m ≠ l := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l <;> idx a b m
    rel_post
  | r8 j k l m h1 h2 h3 h4 h5 h6 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : j ≠ m := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : k ≠ m := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    have : l ≠ m := by omega
    have : m ≠ j := by omega
    have : m ≠ k := by omega
    have : m ≠ l := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l <;> idx a b m
    rel_post
  | r9 j k l m h1 h2 h3 h4 h5 h6 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : j ≠ m := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : k ≠ m := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    have : l ≠ m := by omega
    have : m ≠ j := by omega
    have : m ≠ k := by omega
    have : m ≠ l := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l <;> idx a b m
    rel_post
  | r10 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r11 j k l h1 h2 h3 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l
    rel_post
  | r11' j k l h1 h2 h3 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l
    rel_post
  | r12 j k l h1 h2 h3 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l
    rel_post
  | r12' j k l h1 h2 h3 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l
    rel_post
  | r13 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r14 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r15 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r16 j k h1 =>
    have : j ≠ k := by omega
    have : k ≠ j := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k
    rel_post
  | r17 j k l m h1 h2 h3 h4 h5 =>
    have : j ≠ k := by omega
    have : j ≠ l := by omega
    have : j ≠ m := by omega
    have : k ≠ j := by omega
    have : k ≠ l := by omega
    have : k ≠ m := by omega
    have : l ≠ j := by omega
    have : l ≠ k := by omega
    have : l ≠ m := by omega
    have : m ≠ j := by omega
    have : m ≠ k := by omega
    have : m ≠ l := by omega
    ext a b
    rel_pre
    idx a b j <;> idx a b k <;> idx a b l <;> idx a b m
    rel_post

end Gaussian

namespace Gaussian.Proof

open Gaussian

theorem soundness : Soundness := by
  intro n w v h
  have : RelEquiv n ≤ Con.ker eval :=
    Con.conGen_le.2 fun x y hxy => (Con.ker_rel eval).2 (Rel.eval_eq hxy)
  exact (Con.ker_rel eval).1 (this h)

end Gaussian.Proof

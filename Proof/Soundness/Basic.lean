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

/-- Case split on whether the index `a` equals one of the listed indices (one branch for
each, plus one where it equals none), recording both orientations of each disequality. -/
syntax "pick " ident " [" ident,* "]" : tactic
macro_rules
  | `(tactic| pick $_ [ ]) => `(tactic| skip)
  | `(tactic| pick $a [ $x ]) =>
    `(tactic| (rcases eq_or_ne $a $x with h | h <;> [subst $a; have := Ne.symm h]))
  | `(tactic| pick $a [ $x, $xs,* ]) =>
    `(tactic| (rcases eq_or_ne $a $x with h | h <;> [subst $a; (have := Ne.symm h; pick $a [ $xs,* ])]))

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
      not_false_eq_true, ite_true, ite_false, Matrix.one_apply, *])
  all_goals (try simp [Complex.ext_iff]) <;> ring_nf <;> simp))

local notation "i_[" j "]" => FreeMonoid.of (Gen.i j)
local notation "X_[" j ", " k "]" => FreeMonoid.of (Gen.X j k ‹_›)
local notation "K_[" j ", " k "]" => FreeMonoid.of (Gen.K j k ‹_›)
local notation "ε" => (1 : FreeMonoid (Gen _))

lemma twoLevel_apply_of_ne {j k a : Fin n} (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : a ≠ j)
    (ha' : a ≠ k) (b : Fin n) : twoLevel U j k a b = if a = b then 1 else 0 := by
  unfold twoLevel; simp [ha, ha', Matrix.one_apply]

/-- Two-level matrices on disjoint pairs of indices commute. -/
lemma twoLevel_comm {j k l m : Fin n} (U V : Matrix (Fin 2) (Fin 2) ℂ) (hjk : j ≠ k) (hlm : l ≠ m)
    (h1 : j ≠ l) (h2 : j ≠ m) (h3 : k ≠ l) (h4 : k ≠ m) :
    twoLevel U j k * twoLevel V l m = twoLevel V l m * twoLevel U j k := by
  ext a b
  rw [twoLevel_mul_apply U hjk, twoLevel_mul_apply V hlm,
    twoLevel_apply_of_ne V h1 h2, twoLevel_apply_of_ne V h3 h4,
    twoLevel_apply_of_ne U h1.symm h3.symm, twoLevel_apply_of_ne U h2.symm h4.symm]
  by_cases ha1 : a = j
  · subst ha1
    rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, twoLevel_apply _ hjk, ite_eq_left rfl]
    by_cases hb1 : a = b <;> by_cases hb2 : k = b <;> simp_all [eq_comm]
  by_cases ha2 : a = k
  · subst ha2
    rw [ite_eq_right ha1, ite_eq_left rfl, ite_eq_right h3, ite_eq_right h4, twoLevel_apply _ hjk,
      ite_eq_right ha1, ite_eq_left rfl]
    by_cases hb1 : j = b <;> by_cases hb2 : a = b <;> simp_all [eq_comm]
  by_cases ha3 : a = l
  · subst ha3
    rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_left rfl, twoLevel_apply _ hlm, ite_eq_left rfl]
    by_cases hb1 : a = b <;> by_cases hb2 : m = b <;> simp_all [eq_comm]
  by_cases ha4 : a = m
  · subst ha4
    rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right ha3, ite_eq_left rfl, twoLevel_apply _ hlm,
      ite_eq_right ha3, ite_eq_left rfl]
    by_cases hb1 : l = b <;> by_cases hb2 : a = b <;> simp_all [eq_comm]
  rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right ha3, ite_eq_right ha4,
    twoLevel_apply_of_ne V ha3 ha4, twoLevel_apply_of_ne U ha1 ha2]

/-! Each relation is proved as a separate lemma, so that they elaborate in parallel. -/

set_option maxHeartbeats 4000000 in
lemma eval_r1 (j : Fin n) :
    eval (i_[j] ^ 4) = eval (ε) := by
  ext a b
  rel_pre
  pick a [j] <;> pick b [j]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r2 (j k : Fin n) (h1 : j < k) :
    eval (X_[j, k] ^ 2) = eval (ε) := by
  have : j ≠ k := by omega
  have : k ≠ j := by omega
  ext a b
  rel_pre
  pick a [j, k] <;> pick b [j, k]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r3 (j k : Fin n) (h1 : j < k) :
    eval (K_[j, k] ^ 8) = eval (ε) := by
  simp only [map_pow, map_one, eval, FreeMonoid.lift_eval_of, Gen.mat]
  rw [twoLevel_pow _ (ne_of_lt h1), Kmat_pow_eight, twoLevel_one (ne_of_lt h1)]

set_option maxHeartbeats 4000000 in
lemma eval_r4 (j k : Fin n) (h1 : j ≠ k) :
    eval (i_[j] * i_[k]) = eval (i_[k] * i_[j]) := by
  have : j ≠ k := by omega
  have : k ≠ j := by omega
  ext a b
  rel_pre
  pick a [j, k] <;> pick b [j, k]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r5 (j k l : Fin n) (h1 : k < l) (h2 : j ≠ k) (h3 : j ≠ l) :
    eval (i_[j] * X_[k, l]) = eval (X_[k, l] * i_[j]) := by
  have : j ≠ k := by omega
  have : j ≠ l := by omega
  have : k ≠ j := by omega
  have : k ≠ l := by omega
  have : l ≠ j := by omega
  have : l ≠ k := by omega
  ext a b
  rel_pre
  pick a [j, k, l] <;> pick b [j, k, l]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r6 (j k l : Fin n) (h1 : k < l) (h2 : j ≠ k) (h3 : j ≠ l) :
    eval (i_[j] * K_[k, l]) = eval (K_[k, l] * i_[j]) := by
  have : j ≠ k := by omega
  have : j ≠ l := by omega
  have : k ≠ j := by omega
  have : k ≠ l := by omega
  have : l ≠ j := by omega
  have : l ≠ k := by omega
  ext a b
  rel_pre
  pick a [j, k, l] <;> pick b [j, k, l]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r7 (j k l m : Fin n) (h1 : j < k) (h2 : l < m) (h3 : j ≠ l) (h4 : j ≠ m) (h5 : k ≠ l) (h6 : k ≠ m) :
    eval (X_[j, k] * X_[l, m]) = eval (X_[l, m] * X_[j, k]) := by
  simp only [map_mul, eval, FreeMonoid.lift_eval_of, Gen.mat]
  exact twoLevel_comm Xmat Xmat (ne_of_lt h1) (ne_of_lt h2) h3 h4 h5 h6

set_option maxHeartbeats 4000000 in
lemma eval_r8 (j k l m : Fin n) (h1 : j < k) (h2 : l < m) (h3 : j ≠ l) (h4 : j ≠ m) (h5 : k ≠ l) (h6 : k ≠ m) :
    eval (X_[j, k] * K_[l, m]) = eval (K_[l, m] * X_[j, k]) := by
  simp only [map_mul, eval, FreeMonoid.lift_eval_of, Gen.mat]
  exact twoLevel_comm Xmat Kmat (ne_of_lt h1) (ne_of_lt h2) h3 h4 h5 h6

set_option maxHeartbeats 4000000 in
lemma eval_r9 (j k l m : Fin n) (h1 : j < k) (h2 : l < m) (h3 : j ≠ l) (h4 : j ≠ m) (h5 : k ≠ l) (h6 : k ≠ m) :
    eval (K_[j, k] * K_[l, m]) = eval (K_[l, m] * K_[j, k]) := by
  simp only [map_mul, eval, FreeMonoid.lift_eval_of, Gen.mat]
  exact twoLevel_comm Kmat Kmat (ne_of_lt h1) (ne_of_lt h2) h3 h4 h5 h6

set_option maxHeartbeats 4000000 in
lemma eval_r10 (j k : Fin n) (h1 : j < k) :
    eval (i_[k] * X_[j, k]) = eval (X_[j, k] * i_[j]) := by
  have : j ≠ k := by omega
  have : k ≠ j := by omega
  ext a b
  rel_pre
  pick a [j, k] <;> pick b [j, k]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r11 (j k l : Fin n) (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    eval (X_[k, l] * X_[j, k]) = eval (X_[j, k] * X_[j, l]) := by
  have : j ≠ k := by omega
  have : j ≠ l := by omega
  have : k ≠ j := by omega
  have : k ≠ l := by omega
  have : l ≠ j := by omega
  have : l ≠ k := by omega
  ext a b
  rel_pre
  pick a [j, k, l] <;> pick b [j, k, l]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r11' (j k l : Fin n) (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    eval (X_[j, l] * X_[k, l]) = eval (X_[k, l] * X_[j, k]) := by
  have : j ≠ k := by omega
  have : j ≠ l := by omega
  have : k ≠ j := by omega
  have : k ≠ l := by omega
  have : l ≠ j := by omega
  have : l ≠ k := by omega
  ext a b
  rel_pre
  pick a [j, k, l] <;> pick b [j, k, l]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r12 (j k l : Fin n) (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    eval (K_[k, l] * X_[j, k]) = eval (X_[j, k] * K_[j, l]) := by
  have : j ≠ k := by omega
  have : j ≠ l := by omega
  have : k ≠ j := by omega
  have : k ≠ l := by omega
  have : l ≠ j := by omega
  have : l ≠ k := by omega
  ext a b
  rel_pre
  pick a [j, k, l] <;> pick b [j, k, l]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r12' (j k l : Fin n) (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    eval (K_[j, l] * X_[k, l]) = eval (X_[k, l] * K_[j, k]) := by
  have : j ≠ k := by omega
  have : j ≠ l := by omega
  have : k ≠ j := by omega
  have : k ≠ l := by omega
  have : l ≠ j := by omega
  have : l ≠ k := by omega
  ext a b
  rel_pre
  pick a [j, k, l] <;> pick b [j, k, l]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r13 (j k : Fin n) (h1 : j < k) :
    eval (K_[j, k] * i_[k] ^ 2) = eval (X_[j, k] * K_[j, k]) := by
  have : j ≠ k := by omega
  have : k ≠ j := by omega
  ext a b
  rel_pre
  pick a [j, k] <;> pick b [j, k]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r14 (j k : Fin n) (h1 : j < k) :
    eval (K_[j, k] * i_[k] ^ 3) = eval (i_[k] * K_[j, k] * i_[k] * K_[j, k]) := by
  have : j ≠ k := by omega
  have : k ≠ j := by omega
  ext a b
  rel_pre
  pick a [j, k] <;> pick b [j, k]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r15 (j k : Fin n) (h1 : j < k) :
    eval (K_[j, k] * i_[j] * i_[k]) = eval (i_[j] * i_[k] * K_[j, k]) := by
  have : j ≠ k := by omega
  have : k ≠ j := by omega
  ext a b
  rel_pre
  pick a [j, k] <;> pick b [j, k]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r16 (j k : Fin n) (h1 : j < k) :
    eval (K_[j, k] ^ 2 * i_[j] * i_[k]) = eval (ε) := by
  have : j ≠ k := by omega
  have : k ≠ j := by omega
  ext a b
  rel_pre
  pick a [j, k] <;> pick b [j, k]
  rel_post

set_option maxHeartbeats 4000000 in
lemma eval_r17 (j k l m : Fin n) (h1 : j < k) (h2 : l < m) (h3 : j < l) (h4 : k < m) (h5 : k ≠ l) :
    eval (K_[j, k] * K_[l, m] * K_[j, l] * K_[k, m]) = eval (K_[j, l] * K_[k, m] * K_[j, k] * K_[l, m]) := by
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
  pick a [j, k, l, m] <;> pick b [j, k, l, m]
  rel_post

/-- Every relation of Figure 1 is true in `U_n(D[i])`. -/
lemma Rel.eval_eq {w v : FreeMonoid (Gen n)} (h : Rel w v) : eval w = eval v := by
  cases h with
  | r1 j => exact eval_r1 j
  | r2 j k h1 => exact eval_r2 j k h1
  | r3 j k h1 => exact eval_r3 j k h1
  | r4 j k h1 => exact eval_r4 j k h1
  | r5 j k l h1 h2 h3 => exact eval_r5 j k l h1 h2 h3
  | r6 j k l h1 h2 h3 => exact eval_r6 j k l h1 h2 h3
  | r7 j k l m h1 h2 h3 h4 h5 h6 => exact eval_r7 j k l m h1 h2 h3 h4 h5 h6
  | r8 j k l m h1 h2 h3 h4 h5 h6 => exact eval_r8 j k l m h1 h2 h3 h4 h5 h6
  | r9 j k l m h1 h2 h3 h4 h5 h6 => exact eval_r9 j k l m h1 h2 h3 h4 h5 h6
  | r10 j k h1 => exact eval_r10 j k h1
  | r11 j k l h1 h2 h3 => exact eval_r11 j k l h1 h2 h3
  | r11' j k l h1 h2 h3 => exact eval_r11' j k l h1 h2 h3
  | r12 j k l h1 h2 h3 => exact eval_r12 j k l h1 h2 h3
  | r12' j k l h1 h2 h3 => exact eval_r12' j k l h1 h2 h3
  | r13 j k h1 => exact eval_r13 j k h1
  | r14 j k h1 => exact eval_r14 j k h1
  | r15 j k h1 => exact eval_r15 j k h1
  | r16 j k h1 => exact eval_r16 j k h1
  | r17 j k l m h1 h2 h3 h4 h5 => exact eval_r17 j k l m h1 h2 h3 h4 h5

end Gaussian

namespace Gaussian.Proof

open Gaussian

theorem soundness : Soundness := by
  intro n w v h
  have : RelEquiv n ≤ Con.ker eval :=
    Con.conGen_le.2 fun x y hxy => (Con.ker_rel eval).2 (Rel.eval_eq hxy)
  exact (Con.ker_rel eval).1 (this h)

end Gaussian.Proof

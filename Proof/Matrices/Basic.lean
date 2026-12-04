import Proof.Rings.Basic

/-!
# Proof/Matrices

§2.2 One- and two-level matrices: their action by left multiplication, products,
adjoints, unitarity; the generators lie in `U_n(D[i])`; inverse words.
-/

namespace Gaussian

open Complex Matrix

variable {n : ℕ}

/-! ### One-level matrices -/

lemma oneLevel_apply (z : ℂ) (j a c : Fin n) :
    oneLevel z j a c = if a = c then (if a = j then z else 1) else 0 := by
  unfold oneLevel
  by_cases h1 : a = j <;> by_cases h2 : c = j <;> by_cases h3 : a = c <;>
    simp_all [Matrix.one_apply]

lemma oneLevel_mul_apply (z : ℂ) (j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    (oneLevel z j * M) a b = if a = j then z * M a b else M a b := by
  rw [Matrix.mul_apply]
  simp only [oneLevel_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs <;> simp

lemma oneLevel_mul_oneLevel (z w : ℂ) (j : Fin n) :
    oneLevel z j * oneLevel w j = oneLevel (z * w) j := by
  ext a b
  rw [oneLevel_mul_apply]
  simp only [oneLevel_apply]
  split_ifs <;> simp_all

lemma oneLevel_one (j : Fin n) : oneLevel 1 j = 1 := by
  ext a b; rw [oneLevel_apply, Matrix.one_apply]; split_ifs <;> rfl

lemma oneLevel_pow (z : ℂ) (j : Fin n) (e : ℕ) : oneLevel z j ^ e = oneLevel (z ^ e) j := by
  induction e with
  | zero => simp [oneLevel_one]
  | succ e ih => rw [pow_succ, ih, oneLevel_mul_oneLevel, pow_succ]

lemma star_oneLevel (z : ℂ) (j : Fin n) : star (oneLevel z j) = oneLevel (star z) j := by
  ext a b
  rw [Matrix.star_apply, oneLevel_apply, oneLevel_apply]
  by_cases h : a = b
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

/-! ### Two-level matrices -/

section twoLevel

variable {j k : Fin n}

lemma twoLevel_apply (U : Matrix (Fin 2) (Fin 2) ℂ) (hjk : j ≠ k) (a c : Fin n) :
    twoLevel U j k a c =
      if a = j then (if c = j then U 0 0 else 0) + (if c = k then U 0 1 else 0)
      else if a = k then (if c = j then U 1 0 else 0) + (if c = k then U 1 1 else 0)
      else if a = c then 1 else 0 := by
  unfold twoLevel
  by_cases h1 : a = j <;> by_cases h2 : a = k <;> by_cases h3 : c = j <;>
    by_cases h4 : c = k <;> simp_all [Matrix.one_apply] <;> grind

lemma twoLevel_mul_apply (U : Matrix (Fin 2) (Fin 2) ℂ) (hjk : j ≠ k)
    (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    (twoLevel U j k * M) a b =
      if a = j then U 0 0 * M j b + U 0 1 * M k b
      else if a = k then U 1 0 * M j b + U 1 1 * M k b
      else M a b := by
  rw [Matrix.mul_apply]
  simp only [twoLevel_apply U hjk, ite_mul, add_mul, zero_mul, one_mul, Finset.sum_ite_irrel,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_eq]

lemma twoLevel_mul_twoLevel (U V : Matrix (Fin 2) (Fin 2) ℂ) (hjk : j ≠ k) :
    twoLevel U j k * twoLevel V j k = twoLevel (U * V) j k := by
  ext a b
  rw [twoLevel_mul_apply U hjk]
  simp only [twoLevel_apply _ hjk, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases h1 : a = j <;> by_cases h2 : a = k <;> by_cases h3 : b = j <;>
    by_cases h4 : b = k <;> simp_all <;> grind

lemma twoLevel_one (hjk : j ≠ k) : twoLevel (1 : Matrix (Fin 2) (Fin 2) ℂ) j k = 1 := by
  ext a b
  rw [twoLevel_apply _ hjk, Matrix.one_apply]
  by_cases h1 : a = j <;> by_cases h2 : a = k <;> by_cases h3 : b = j <;>
    by_cases h4 : b = k <;> simp_all [Matrix.one_apply] <;> grind

lemma twoLevel_pow (U : Matrix (Fin 2) (Fin 2) ℂ) (hjk : j ≠ k) (e : ℕ) :
    twoLevel U j k ^ e = twoLevel (U ^ e) j k := by
  induction e with
  | zero => simp [twoLevel_one hjk]
  | succ e ih => rw [pow_succ, ih, twoLevel_mul_twoLevel _ _ hjk, pow_succ]

lemma star_twoLevel (U : Matrix (Fin 2) (Fin 2) ℂ) (hjk : j ≠ k) :
    star (twoLevel U j k) = twoLevel (star U) j k := by
  ext a b
  rw [Matrix.star_apply, twoLevel_apply _ hjk, twoLevel_apply _ hjk]
  simp only [Matrix.star_apply]
  by_cases h1 : a = j <;> by_cases h2 : a = k <;> by_cases h3 : b = j <;>
    by_cases h4 : b = k <;> simp_all <;> grind

lemma twoLevel_mem_Di (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ a b, U a b ∈ Di) (a b : Fin n) :
    twoLevel U j k a b ∈ Di := by
  unfold twoLevel
  split_ifs
  any_goals exact hU _ _
  rw [Matrix.one_apply]; split_ifs
  exacts [Subring.one_mem _, Subring.zero_mem _]

end twoLevel

lemma oneLevel_mem_Di {z : ℂ} (hz : z ∈ Di) (j a b : Fin n) : oneLevel z j a b ∈ Di := by
  rw [oneLevel_apply]; split_ifs
  exacts [hz, Subring.one_mem _, Subring.zero_mem _]

/-! ### The 2×2 matrices `X` and `K` -/

lemma one_add_I_ne_zero : (1 + I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma one_sub_I_ne_zero : (1 - I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma star_inv_one_add_I : star ((1 + I : ℂ)⁻¹) = (1 - I)⁻¹ := by
  rw [star_inv₀]; congr 1; simp [Complex.ext_iff]

lemma inv_one_sub_I_mul_inv_one_add_I : (1 - I : ℂ)⁻¹ * (1 + I)⁻¹ = 1 / 2 := by
  rw [← mul_inv]; congr 1; ring_nf; rw [I_sq]; ring

lemma star_Xmat_mul : star Xmat * Xmat = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Xmat, Matrix.mul_apply, Fin.sum_univ_two]

lemma star_Kmat_mul : star Kmat * Kmat = 1 := by
  have h : (1 + -I : ℂ)⁻¹ * (1 + I)⁻¹ = 1 / 2 := by
    rw [← sub_eq_add_neg]; exact inv_one_sub_I_mul_inv_one_add_I
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Kmat, Matrix.mul_apply, Fin.sum_univ_two] <;> rw [h] <;> norm_num

lemma Kmat_sq : Kmat ^ 2 = (-I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : (1 + I : ℂ)⁻¹ * (1 + I)⁻¹ = -I / 2 := by
    rw [← mul_inv, eq_div_iff (by norm_num)]
    field_simp [one_add_I_ne_zero]
    ring_nf; rw [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Kmat, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination 2 * h

lemma Kmat_pow_eight : Kmat ^ 8 = 1 := by
  rw [show 8 = 2 * 4 by rfl, pow_mul, Kmat_sq, smul_pow, one_pow]
  rw [show (-I) ^ 4 = (1 : ℂ) by rw [neg_pow, I_pow_four]; norm_num, one_smul]

lemma Kmat_pow_seven : Kmat ^ 7 = I • Kmat := by
  have : Kmat ^ 7 = (Kmat ^ 2) ^ 3 * Kmat := by rw [← pow_mul, ← pow_succ]
  rw [this, Kmat_sq, smul_pow, one_pow, smul_one_mul]
  congr 1; rw [neg_pow, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]; ring

lemma Xmat_mem_Di (a b : Fin 2) : Xmat a b ∈ Di := by
  fin_cases a <;> fin_cases b <;> simp [Xmat, Subring.zero_mem]

lemma Kmat_mem_Di (a b : Fin 2) : Kmat a b ∈ Di := by
  fin_cases a <;> fin_cases b <;> simp [Kmat, inv_one_add_I_mem_Di, Subring.neg_mem]

/-! ### Generators lie in `U_n(D[i])` -/

lemma Gen.lt_ne {j k : Fin n} (h : j < k) : j ≠ k := ne_of_lt h

lemma Gen.mat_mem_U (g : Gen n) : g.mat ∈ U n := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    cases g with
    | i j => rw [Gen.mat, star_oneLevel, oneLevel_mul_oneLevel]; simp [oneLevel_one]
    | X j k h => rw [Gen.mat, star_twoLevel _ (ne_of_lt h), twoLevel_mul_twoLevel _ _ (ne_of_lt h),
        star_Xmat_mul, twoLevel_one (ne_of_lt h)]
    | K j k h => rw [Gen.mat, star_twoLevel _ (ne_of_lt h), twoLevel_mul_twoLevel _ _ (ne_of_lt h),
        star_Kmat_mul, twoLevel_one (ne_of_lt h)]
  · intro a b
    cases g with
    | i j => exact oneLevel_mem_Di I_mem_Di j a b
    | X j k h => exact twoLevel_mem_Di _ Xmat_mem_Di a b
    | K j k h => exact twoLevel_mem_Di _ Kmat_mem_Di a b

lemma eval_ofList (l : List (Gen n)) : eval (FreeMonoid.ofList l) = (l.map Gen.mat).prod := by
  simp [eval, FreeMonoid.lift_apply]

lemma eval_mem_U (w : FreeMonoid (Gen n)) : eval w ∈ U n := by
  rw [← FreeMonoid.ofList_toList w, eval_ofList]
  exact Submonoid.list_prod_mem _ (by simpa using fun g _ => g.mat_mem_U)

lemma eval_replicate (e : ℕ) (g : Gen n) :
    eval (FreeMonoid.ofList (List.replicate e g)) = g.mat ^ e := by
  simp [eval_ofList, List.map_replicate, List.prod_replicate]

lemma eval_append (l l' : List (Gen n)) :
    eval (FreeMonoid.ofList (l ++ l')) = eval (FreeMonoid.ofList l) * eval (FreeMonoid.ofList l') := by
  simp [eval_ofList]

/-! ### Inverse words -/

/-- A word for the inverse of a generator: `i³`, `X`, `K⁷`. -/
def Gen.inv : Gen n → List (Gen n)
  | .i j => List.replicate 3 (.i j)
  | .X j k h => [.X j k h]
  | .K j k h => List.replicate 7 (.K j k h)

lemma Gen.eval_inv_mul (g : Gen n) : eval (FreeMonoid.ofList g.inv) * g.mat = 1 := by
  cases g with
  | i j =>
    rw [Gen.inv, eval_replicate, Gen.mat, oneLevel_pow, oneLevel_mul_oneLevel,
      ← pow_succ, I_pow_four, oneLevel_one]
  | X j k h =>
    simp only [Gen.inv, eval_ofList, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Gen.mat]
    rw [twoLevel_mul_twoLevel _ _ (ne_of_lt h), ← twoLevel_one (ne_of_lt h)]
    congr 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [Xmat, Matrix.mul_apply, Fin.sum_univ_two]
  | K j k h =>
    rw [Gen.inv, eval_replicate, Gen.mat, twoLevel_pow _ (ne_of_lt h),
      twoLevel_mul_twoLevel _ _ (ne_of_lt h), ← pow_succ, Kmat_pow_eight, twoLevel_one (ne_of_lt h)]

/-- A word for the inverse of a word. -/
def wordInv (l : List (Gen n)) : List (Gen n) := (l.reverse.map Gen.inv).flatten

lemma eval_wordInv_mul (l : List (Gen n)) :
    eval (FreeMonoid.ofList (wordInv l)) * eval (FreeMonoid.ofList l) = 1 := by
  induction l with
  | nil => simp [wordInv, eval_ofList]
  | cons g t ih =>
    have h1 : wordInv (g :: t) = wordInv t ++ g.inv := by simp [wordInv]
    have h2 : eval (FreeMonoid.ofList (g :: t)) = g.mat * eval (FreeMonoid.ofList t) := by
      simp only [eval_ofList, List.map_cons, List.prod_cons]
    rw [h1, h2, eval_append, mul_assoc, ← mul_assoc (eval _) g.mat, g.eval_inv_mul, one_mul, ih]

end Gaussian

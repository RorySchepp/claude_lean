import Proof.Completeness.Quotient
import Proof.Synthesis.Basic

/-!
# Proof/Completeness/Vector

Unit vectors over `D[i]` (as columns of matrices in `U_n(D[i])`), the action of generators
on them, their measure `μ(v) = (lde v, #odd entries of γᵏ v)` (the vector part of the
paper's level, Definition 2.15), and the fact that the row operation of Lemma 2.10
decreases `μ`.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {N : ℕ}

/-! ### Unit vectors -/

/-- A unit vector over `D[i]`, presented as a column of a matrix in `U_N(D[i])`. -/
def IsUnitVec (v : Fin N → ℂ) : Prop := ∃ M ∈ U N, ∃ p, ∀ a, v a = M a p

lemma IsUnitVec.mem_Di {v : Fin N → ℂ} (hv : IsUnitVec v) (a : Fin N) : v a ∈ Di := by
  obtain ⟨M, hM, p, h⟩ := hv; rw [h]; exact hM.2 a p

lemma IsUnitVec.normSq_sum {v : Fin N → ℂ} (hv : IsUnitVec v) : ∑ a, normSq (v a) = 1 := by
  obtain ⟨M, hM, p, h⟩ := hv; simp only [h]; exact col_normSq_sum hM.1 p

lemma IsUnitVec.mulVec {v : Fin N → ℂ} (hv : IsUnitVec v) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ U N) : IsUnitVec (A *ᵥ v) := by
  obtain ⟨M, hM, p, h⟩ := hv
  refine ⟨A * M, mul_mem hA hM, p, fun a => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, h]

lemma IsUnitVec.gen {v : Fin N → ℂ} (hv : IsUnitVec v) (g : Gen N) :
    IsUnitVec (g.mat *ᵥ v) := hv.mulVec g.mat_mem_U

lemma IsUnitVec.eval {v : Fin N → ℂ} (hv : IsUnitVec v) (w : FreeMonoid (Gen N)) :
    IsUnitVec (eval w *ᵥ v) := hv.mulVec (eval_mem_U w)

/-! ### Action of one- and two-level matrices on vectors -/

lemma oneLevel_mulVec (z : ℂ) (j : Fin N) (v : Fin N → ℂ) (a : Fin N) :
    (oneLevel z j *ᵥ v) a = if a = j then z * v a else v a := by
  simp only [Matrix.mulVec, dotProduct, oneLevel_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  split_ifs <;> simp

lemma twoLevel_mulVec (U : Matrix (Fin 2) (Fin 2) ℂ) {j k : Fin N} (hjk : j ≠ k)
    (v : Fin N → ℂ) (a : Fin N) :
    (twoLevel U j k *ᵥ v) a =
      if a = j then U 0 0 * v j + U 0 1 * v k
      else if a = k then U 1 0 * v j + U 1 1 * v k
      else v a := by
  simp only [Matrix.mulVec, dotProduct, twoLevel_apply U hjk, ite_mul, add_mul, zero_mul,
    one_mul, Finset.sum_ite_irrel, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_eq]

lemma mulVec_mulVec' (A B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := (Matrix.mulVec_mulVec v A B).symm

/-! ### The measure -/

/-- `μ(v) = (lde v, number of odd entries of γ^(lde v) v)`, ordered lexicographically. -/
noncomputable def μ (v : Fin N → ℂ) : ℕ ×ₗ ℕ := toLex (lde v, (oddSet v (lde v)).card)

/-- If `γᵏ` clears all denominators of `v'`, some odd entry of `γᵏ v` becomes even and no
even entry becomes odd, then `μ v' < μ v`. -/
lemma μ_lt_of {v v' : Fin N → ℂ} (h1 : ∀ a, γ ^ lde v * v' a ∈ ZI)
    (h2 : ∃ j ∈ oddSet v (lde v), ¬ IsOdd (γ ^ lde v * v' j))
    (h3 : ∀ a, IsOdd (γ ^ lde v * v' a) → IsOdd (γ ^ lde v * v a)) : μ v' < μ v := by
  unfold μ
  rw [Prod.Lex.toLex_lt_toLex]
  rcases lt_or_eq_of_le (lde_le h1) with hlt | heq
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

/-- If `v'` and `v` have the same denominators and odd entries entrywise up to a
permutation-like correspondence, then `μ v' = μ v`. Stated via an equivalence of indices. -/
lemma μ_eq_of_equiv {v v' : Fin N → ℂ} (σ : Fin N ≃ Fin N)
    (h1 : ∀ k a, γ ^ k * v' a ∈ ZI ↔ γ ^ k * v (σ a) ∈ ZI)
    (h2 : ∀ k a, IsOdd (γ ^ k * v' a) ↔ IsOdd (γ ^ k * v (σ a))) : μ v' = μ v := by
  have hl : lde v' = lde v := by
    unfold lde
    congr 1
    ext k
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h a => by simpa using (h1 k (σ.symm a)).1 (h (σ.symm a)),
      fun h a => (h1 k a).2 (h (σ a))⟩
  unfold μ
  rw [hl]
  congr 2
  refine Finset.card_bij (fun a _ => σ a) (fun a ha => ?_) (fun a _ b _ h => σ.injective h)
    (fun b hb => ⟨σ.symm b, ?_, by simp⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h2 _ a).1 (Finset.mem_filter.1 ha).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (h2 _ _).2 (by simpa using
      (Finset.mem_filter.1 hb).2)⟩

lemma mem_ZI_I_mul_iff {x : ℂ} : I * x ∈ ZI ↔ x ∈ ZI := by
  constructor
  · intro h
    have := ZI.mul_mem (ZI.mul_mem I_mem_ZI I_mem_ZI) (ZI.mul_mem I_mem_ZI h)
    convert this using 1
    ring_nf; rw [show I ^ 4 = 1 from I_pow_four]; ring
  · exact fun h => ZI.mul_mem I_mem_ZI h

lemma isOdd_I_mul_iff {x : ℂ} : IsOdd (I * x) ↔ IsOdd x := by
  unfold IsOdd
  rw [mem_ZI_I_mul_iff, mul_div_assoc, mem_ZI_I_mul_iff]

lemma mem_ZI_I_pow_mul_iff {x : ℂ} (e : ℕ) : I ^ e * x ∈ ZI ↔ x ∈ ZI := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, mem_ZI_I_mul_iff, ih]

lemma isOdd_I_pow_mul_iff {x : ℂ} (e : ℕ) : IsOdd (I ^ e * x) ↔ IsOdd x := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', mul_assoc, isOdd_I_mul_iff, ih]

/-! ### Measure invariance under phases and swaps -/

lemma μ_oneLevel_I_pow (e : ℕ) (j : Fin N) (v : Fin N → ℂ) :
    μ (oneLevel (I ^ e) j *ᵥ v) = μ v := by
  refine μ_eq_of_equiv (Equiv.refl _) (fun k a => ?_) (fun k a => ?_) <;>
    rw [oneLevel_mulVec] <;> split_ifs <;> simp only [Equiv.refl_apply]
  · rw [mul_left_comm, mem_ZI_I_pow_mul_iff]
  · rw [mul_left_comm, isOdd_I_pow_mul_iff]

lemma Xmat_twoLevel_mulVec {j k : Fin N} (hjk : j ≠ k) (v : Fin N → ℂ) (a : Fin N) :
    (twoLevel Xmat j k *ᵥ v) a = v (Equiv.swap j k a) := by
  rw [twoLevel_mulVec _ hjk]
  simp only [Xmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, zero_mul, one_mul, zero_add,
    add_zero]
  by_cases h1 : a = j
  · subst h1; simp
  · by_cases h2 : a = k
    · subst h2; simp [h1]
    · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma μ_twoLevel_X {j k : Fin N} (hjk : j ≠ k) (v : Fin N → ℂ) :
    μ (twoLevel Xmat j k *ᵥ v) = μ v :=
  μ_eq_of_equiv (Equiv.swap j k) (fun k a => by rw [Xmat_twoLevel_mulVec hjk])
    (fun k a => by rw [Xmat_twoLevel_mulVec hjk])

lemma μ_gen_i (j : Fin N) (v : Fin N → ℂ) : μ ((Gen.i j).mat *ᵥ v) = μ v := by
  simpa [Gen.mat] using μ_oneLevel_I_pow 1 j v

lemma μ_gen_X (j k : Fin N) (h : j < k) (v : Fin N → ℂ) : μ ((Gen.X j k h).mat *ᵥ v) = μ v :=
  μ_twoLevel_X (ne_of_lt h) v

/-! ### The row operation decreases the measure (Lemma 2.10) -/

/-- The row-operation syllable `K†_[j,ℓ] i_[ℓ]ᵠ` as a matrix. -/
noncomputable def rowOpMat (j l : Fin N) (q : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  twoLevel (I • Kmat) j l * oneLevel (I ^ q) l

lemma rowOp_entries {v : Fin N → ℂ} {j l : Fin N} (hjl : j ≠ l) (q k : ℕ) (a : Fin N) :
    γ ^ k * (rowOpMat j l q *ᵥ v) a =
      if a = j then γ * ((γ ^ k * v j + I ^ q * (γ ^ k * v l)) / 2)
      else if a = l then γ * ((γ ^ k * v j - I ^ q * (γ ^ k * v l)) / 2)
      else γ ^ k * v a := by
  obtain ⟨c00, c01, c10, c11⟩ := IKmat_apply
  rw [rowOpMat, mulVec_mulVec', twoLevel_mulVec _ hjl, oneLevel_mulVec, oneLevel_mulVec,
    c00, c01, c10, c11]
  by_cases h1 : a = j
  · subst h1; simp only [hjl, ite_true, ite_false]; ring
  · by_cases h2 : a = l
    · subst h2; simp only [h1, hjl, Ne.symm hjl, ite_true, ite_false]; ring
    · simp [h1, h2, oneLevel_mulVec]

lemma μ_rowOp_lt {v : Fin N → ℂ} (hv : IsUnitVec v) {j l : Fin N} (hjl : j ≠ l)
    (hj : IsOdd (γ ^ lde v * v j)) (q : ℕ)
    (hq : (γ ^ lde v * v j + I ^ q * (γ ^ lde v * v l)) / 2 ∈ ZI ∧
      (γ ^ lde v * v j - I ^ q * (γ ^ lde v * v l)) / 2 ∈ ZI) :
    μ (rowOpMat j l q *ᵥ v) < μ v := by
  have he := fun a => rowOp_entries (v := v) hjl q (lde v) a
  refine μ_lt_of (fun a => ?_) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, ?_⟩
    (fun a ha => ?_)
  · rw [he a]; split_ifs
    · exact ZI.mul_mem γ_mem_ZI hq.1
    · exact ZI.mul_mem γ_mem_ZI hq.2
    · exact lde_spec hv.mem_Di a
  · rw [he j]; simp only [↓reduceIte]; exact not_isOdd_γ_mul hq.1
  · rw [he a] at ha; split_ifs at ha
    · exact absurd ha (not_isOdd_γ_mul hq.1)
    · exact absurd ha (not_isOdd_γ_mul hq.2)
    · exact ha

lemma rowOpMat_mem_U {j l : Fin N} (hjl : j < l) (q : ℕ) : rowOpMat j l q ∈ U N := by
  have : rowOpMat j l q =
      eval (FreeMonoid.ofList (List.replicate 7 (Gen.K j l hjl) ++ List.replicate q (Gen.i l))) := by
    rw [eval_append, eval_replicate, eval_replicate, Gen.mat, Gen.mat,
      twoLevel_pow _ (ne_of_lt hjl), Kmat_pow_seven, oneLevel_pow, rowOpMat]
  rw [this]; exact eval_mem_U _

end Gaussian

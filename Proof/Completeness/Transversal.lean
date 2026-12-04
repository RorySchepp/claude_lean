import Proof.Completeness.Quotient
import Proof.Synthesis.Basic

/-!
# Proof/Completeness/Transversal

Part 1. Unit vectors over `D[i]` (as columns of matrices in `U_n(D[i])`), the action of generators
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
    simp only [Set.mem_ofPred_eq]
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
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add,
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
    · subst h2; simp only [h1, hjl, ite_true, ite_false]; ring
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

/-!
## Part 2. The transversal

For each unit vector `v ∈ D[i]^(n+1)`, a fixed element `T v` of the presented group that
maps the last basis vector `e_L` to `v`. It is built from the syllables of Algorithm 2.14,
applied to the single vector `v` with target index `L = n`:
* if `lde v > 0`, with `j < ℓ` the first two odd entries of `γᵏ v` and `q` as in the
  algorithm, `T v = (K†_[j,ℓ] i_[ℓ]ᵠ)⁻¹ · T (K†_[j,ℓ] i_[ℓ]ᵠ v)`;
* if `lde v = 0`, then `v = iᵉ e_m`, and `T v = i_[m]ᵉ X_[m,L]` (or `i_[L]ᵉ` if `m = L`).
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {N : ℕ}

/-! ### Odd entries and syllables -/

/-- The odd entries of `γᵏ v`, with `k = lde v`. -/
noncomputable def oddIdx (v : Fin N → ℂ) : Finset (Fin N) := oddSet v (lde v)

lemma mem_oddIdx {v : Fin N → ℂ} {a : Fin N} : a ∈ oddIdx v ↔ IsOdd (γ ^ lde v * v a) := by
  simp [oddIdx, oddSet]

/-- The data of a row-operation syllable `K†_[j,ℓ] i_[ℓ]ᵠ`. -/
structure Syl (N : ℕ) where
  j : Fin N
  l : Fin N
  hjl : j < l
  q : ℕ

lemma Syl.ext' {s t : Syl N} (hj : s.j = t.j) (hl : s.l = t.l) (hq : s.q = t.q) : s = t := by
  cases s; cases t; simp only at hj hl hq; subst hj hl hq; rfl

/-- The choice of `q` in Algorithm 2.14, step 3(b). -/
noncomputable def qOf (v : Fin N → ℂ) (j l : Fin N) : ℕ :=
  if (γ ^ lde v * v j - γ ^ lde v * v l) / γ ^ 2 ∈ ZI then 0 else 1

/-- The syllable of `v` (step 3(b)), or `none` if `lde v = 0` (or the data is degenerate). -/
noncomputable def syl (v : Fin N → ℂ) : Option (Syl N) :=
  if h0 : 0 < lde v ∧ (oddIdx v).Nonempty then
    if h1 : ((oddIdx v).erase ((oddIdx v).min' h0.2)).Nonempty then
      if h2 : (oddIdx v).min' h0.2 < ((oddIdx v).erase ((oddIdx v).min' h0.2)).min' h1 then
        some ⟨_, _, h2, qOf v ((oddIdx v).min' h0.2) (((oddIdx v).erase ((oddIdx v).min' h0.2)).min' h1)⟩
      else none
    else none
  else none

/-- The word `K⁷ i_[ℓ]ᵠ` of a syllable. -/
def Syl.word (s : Syl N) : List (Gen N) :=
  List.replicate 7 (Gen.K s.j s.l s.hjl) ++ List.replicate s.q (Gen.i s.l)

/-- The word `i_[ℓ]^(3q) K` for the inverse of a syllable. -/
def Syl.invWord (s : Syl N) : List (Gen N) :=
  List.replicate (3 * s.q) (Gen.i s.l) ++ [Gen.K s.j s.l s.hjl]

/-- The matrix of a syllable. -/
noncomputable def Syl.mat (s : Syl N) : Matrix (Fin N) (Fin N) ℂ := rowOpMat s.j s.l s.q

lemma Syl.eval_word (s : Syl N) : eval (FreeMonoid.ofList s.word) = s.mat := by
  rw [Syl.word, eval_append, eval_replicate, eval_replicate, Gen.mat, Gen.mat,
    twoLevel_pow _ (ne_of_lt s.hjl), Kmat_pow_seven, oneLevel_pow, Syl.mat, rowOpMat]

lemma Syl.mat_mem_U (s : Syl N) : s.mat ∈ U N := rowOpMat_mem_U s.hjl s.q

/-- In `Q`, the inverse word is the inverse of the syllable word. -/
lemma Syl.q_invWord_mul (s : Syl N) :
    cls (FreeMonoid.ofList s.invWord) * cls (FreeMonoid.ofList s.word) = 1 := by
  have h1 := cls_eq_of_rel (Rel.r1 (n := N) s.l)
  have h3 := cls_eq_of_rel (Rel.r3 (n := N) s.j s.l s.hjl)
  simp only [map_pow, map_one, cls_of] at h1 h3
  simp only [Syl.invWord, Syl.word, cls_ofList, List.map_append, List.map_replicate,
    List.prod_append, List.prod_replicate, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  have hK : gq (Gen.K s.j s.l s.hjl) * gq (Gen.K s.j s.l s.hjl) ^ 7 = 1 := by
    rw [← pow_succ']; exact h3
  rw [mul_assoc, ← mul_assoc (gq _), hK, one_mul, ← pow_add,
    show 3 * s.q + s.q = 4 * s.q by ring, pow_mul, h1, one_pow]

lemma Syl.q_invWord (s : Syl N) :
    cls (FreeMonoid.ofList s.invWord) = (cls (FreeMonoid.ofList s.word))⁻¹ :=
  eq_inv_of_mul_eq_one_left s.q_invWord_mul

/-! ### The syllable of a unit vector with positive denominator exponent -/

lemma syl_spec {v : Fin N → ℂ} {s : Syl N} (h : syl v = some s) :
    0 < lde v ∧ s.j ∈ oddIdx v ∧ s.l ∈ oddIdx v ∧ (∀ a ∈ oddIdx v, a < s.l → a = s.j) ∧
      s.q = qOf v s.j s.l := by
  unfold syl at h
  split_ifs at h with h0 h1 h2
  obtain rfl := Option.some.inj h
  refine ⟨h0.1, Finset.min'_mem _ h0.2, Finset.mem_of_mem_erase (Finset.min'_mem _ h1),
    fun a ha hal => ?_, rfl⟩
  by_contra hne
  exact absurd (Finset.min'_le _ a (Finset.mem_erase.2 ⟨hne, ha⟩)) (not_le.2 hal)

/-- Conversely, the syllable is determined by these properties. -/
lemma syl_eq_some {v : Fin N → ℂ} {j l : Fin N} (hjl : j < l) (h0 : 0 < lde v)
    (hj : j ∈ oddIdx v) (hl : l ∈ oddIdx v) (hmin : ∀ a ∈ oddIdx v, a < l → a = j) :
    syl v = some ⟨j, l, hjl, qOf v j l⟩ := by
  have hne : (oddIdx v).Nonempty := ⟨j, hj⟩
  have hjmin : (oddIdx v).min' hne = j := by
    refine le_antisymm (Finset.min'_le _ _ hj) ?_
    by_contra hlt; push Not at hlt
    have := hmin _ (Finset.min'_mem _ hne) (hlt.trans hjl)
    exact absurd this (ne_of_lt hlt)
  have hlne : l ≠ (oddIdx v).min' hne := fun h => by
    rw [hjmin] at h; exact (ne_of_lt hjl).symm h
  have hne' : ((oddIdx v).erase ((oddIdx v).min' hne)).Nonempty :=
    ⟨l, Finset.mem_erase.2 ⟨hlne, hl⟩⟩
  have hlmin : ((oddIdx v).erase ((oddIdx v).min' hne)).min' hne' = l := by
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_erase.2 ⟨hlne, hl⟩)) ?_
    by_contra hlt; push Not at hlt
    have hm := Finset.mem_erase.1 (Finset.min'_mem _ hne')
    exact hm.1 ((hmin _ hm.2 hlt).trans hjmin.symm)
  unfold syl
  rw [dite_eq_left ⟨h0, hne⟩, dite_eq_left hne']
  have h2 : (oddIdx v).min' hne < ((oddIdx v).erase ((oddIdx v).min' hne)).min' hne' := by
    rw [hlmin, hjmin]; exact hjl
  rw [dite_eq_left h2]
  congr 1
  exact Syl.ext' hjmin hlmin (by simp only; rw [hlmin, hjmin])

lemma syl_isSome {v : Fin N → ℂ} (hv : IsUnitVec v) (h0 : 0 < lde v) : ∃ s, syl v = some s := by
  obtain ⟨a, ha⟩ := exists_odd_of_lde_pos hv.mem_Di h0
  have hev := even_card_odd hv.mem_Di hv.normSq_sum h0
  have hne : (oddIdx v).Nonempty := ⟨a, mem_oddIdx.2 ha⟩
  set j := (oddIdx v).min' hne
  have hne' : ((oddIdx v).erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem _ hne)]
    have hpos := Finset.card_pos.2 hne
    obtain ⟨r, hr⟩ := hev
    have : (oddIdx v).card = r + r := hr
    omega
  set l := ((oddIdx v).erase j).min' hne'
  have hl := Finset.min'_mem _ hne'
  rw [Finset.mem_erase] at hl
  have hjl : j < l := lt_of_le_of_ne (Finset.min'_le _ _ hl.2) (Ne.symm hl.1)
  refine ⟨_, syl_eq_some hjl h0 (Finset.min'_mem _ hne) hl.2 fun b hb hbl => ?_⟩
  by_contra hne2
  exact absurd (Finset.min'_le _ b (Finset.mem_erase.2 ⟨hne2, hb⟩)) (not_le.2 hbl)

lemma syl_eq_none {v : Fin N → ℂ} (h : lde v = 0) : syl v = none := by
  unfold syl; rw [dite_eq_right]; rintro ⟨h', -⟩; omega

lemma qOf_spec {v : Fin N → ℂ} {j l : Fin N} (hj : j ∈ oddIdx v) (hl : l ∈ oddIdx v) :
    (γ ^ lde v * v j + I ^ qOf v j l * (γ ^ lde v * v l)) / 2 ∈ ZI ∧
      (γ ^ lde v * v j - I ^ qOf v j l * (γ ^ lde v * v l)) / 2 ∈ ZI :=
  row_op_arith (mem_oddIdx.1 hj) (mem_oddIdx.1 hl)

lemma μ_syl_lt {v : Fin N → ℂ} (hv : IsUnitVec v) {s : Syl N} (h : syl v = some s) :
    μ (s.mat *ᵥ v) < μ v := by
  obtain ⟨-, hj, hl, -, hq⟩ := syl_spec h
  rw [Syl.mat, hq]
  exact μ_rowOp_lt hv (ne_of_lt s.hjl) (mem_oddIdx.1 hj) _ (qOf_spec hj hl)

/-! ### The transversal -/

variable {n : ℕ}

/-- The last basis vector `e_L`. -/
def eL (n : ℕ) : Fin (n + 1) → ℂ := fun a => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a (Fin.last n)

/-- The base case: for `v = iᵉ e_m`, the element `i_[m]ᵉ X_[m,L]` (or `i_[L]ᵉ`). -/
noncomputable def baseT (v : Fin (n + 1) → ℂ) : Q (n + 1) :=
  let nz := Finset.univ.filter fun a => v a ≠ 0
  let m := if h : nz.Nonempty then nz.min' h else Fin.last n
  let e := sInf {e : ℕ | I ^ e = v m}
  gq (Gen.i m) ^ e * (if h : m = Fin.last n then 1 else gq (Gen.X' m (Fin.last n) h))

/-- The transversal `T`. -/
noncomputable def T (v : Fin (n + 1) → ℂ) : Q (n + 1) :=
  if _hv : IsUnitVec v then
    match _hs : syl v with
    | some s => cls (FreeMonoid.ofList s.invWord) * T (s.mat *ᵥ v)
    | none => baseT v
  else 1
termination_by μ v
decreasing_by exact μ_syl_lt _hv _hs

lemma T_of_syl {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) {s : Syl (n + 1)} (hs : syl v = some s) :
    T v = cls (FreeMonoid.ofList s.invWord) * T (s.mat *ᵥ v) := by
  rw [T, dite_eq_left hv]
  split
  · rename_i s' hs'
    rw [hs] at hs'
    obtain rfl := Option.some.inj hs'
    rfl
  · rename_i hs'
    rw [hs] at hs'
    exact absurd hs' (by simp)

lemma T_of_lde_zero {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (h0 : lde v = 0) :
    T v = baseT v := by
  rw [T, dite_eq_left hv]
  split
  · rename_i s hs
    rw [syl_eq_none h0] at hs
    exact absurd hs (by simp)
  · rfl

lemma isUnitVec_eL : IsUnitVec (eL n) := ⟨1, one_mem _, Fin.last n, fun _ => rfl⟩

lemma lde_eL : lde (eL n) = 0 := by
  refine Nat.eq_zero_of_le_zero (lde_le fun a => ?_)
  simp only [eL, pow_zero, one_mul, Matrix.one_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

lemma T_eL : T (eL n) = 1 := by
  rw [T_of_lde_zero isUnitVec_eL lde_eL, baseT]
  have hnz : (Finset.univ.filter fun a => eL n a ≠ 0) = {Fin.last n} := by
    ext a; simp [eL, Matrix.one_apply]
  simp only [hnz, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
  have : sInf {e : ℕ | I ^ e = eL n (Fin.last n)} = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (by simp [eL])
  rw [this]; simp

end Gaussian

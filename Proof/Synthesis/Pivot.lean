import Proof.Matrices.Basic

/-!
# Proof/Synthesis/Pivot

Auxiliary facts for the exact synthesis algorithm (§2.3): fixed columns, pivots,
columns of unitary matrices, the even/odd lemma, and the row-operation arithmetic.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

/-! ### Fixed columns -/

/-- Column `q` of `A` is the standard basis vector `e_q`. -/
def FixesCol (A : Matrix (Fin n) (Fin n) ℂ) (q : Fin n) : Prop :=
  ∀ a, A a q = (1 : Matrix (Fin n) (Fin n) ℂ) a q

lemma FixesCol.mul {A B : Matrix (Fin n) (Fin n) ℂ} {q : Fin n} (hA : FixesCol A q)
    (hB : FixesCol B q) : FixesCol (A * B) q := by
  intro a
  have hB' : ∀ c, B c q = (1 : Matrix (Fin n) (Fin n) ℂ) c q := hB
  rw [Matrix.mul_apply]
  simp only [hB', Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hA a

lemma fixesCol_one (q : Fin n) : FixesCol (1 : Matrix (Fin n) (Fin n) ℂ) q := fun _ => rfl

lemma fixesCol_oneLevel (z : ℂ) {j q : Fin n} (h : q ≠ j) : FixesCol (oneLevel z j) q := by
  intro a; rw [oneLevel_apply, Matrix.one_apply]
  split_ifs <;> simp_all

lemma fixesCol_twoLevel (U : Matrix (Fin 2) (Fin 2) ℂ) {j k q : Fin n} (hjk : j ≠ k)
    (hj : q ≠ j) (hk : q ≠ k) : FixesCol (twoLevel U j k) q := by
  intro a; rw [twoLevel_apply U hjk, Matrix.one_apply]
  simp only [hj, hk, ite_false, add_zero]
  split_ifs <;> simp_all

lemma fixesCol_list_prod (l : List (Matrix (Fin n) (Fin n) ℂ)) (q : Fin n)
    (h : ∀ A ∈ l, FixesCol A q) : FixesCol l.prod q := by
  induction l with
  | nil => exact fixesCol_one q
  | cons A t ih =>
    rw [List.prod_cons]
    exact (h A (by simp)).mul (ih fun B hB => h B (by simp [hB]))

lemma fixesCol_pow {A : Matrix (Fin n) (Fin n) ℂ} {q : Fin n} (h : FixesCol A q) (e : ℕ) :
    FixesCol (A ^ e) q := by
  induction e with
  | zero => simpa using fixesCol_one q
  | succ e ih => rw [pow_succ]; exact ih.mul h

/-! ### Pivots -/

open scoped Classical in
lemma pivot_eq_none_iff (M : Matrix (Fin n) (Fin n) ℂ) : pivot M = none ↔ M = 1 := by
  unfold pivot
  simp only
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]
    rintro rfl
    obtain ⟨p, hp⟩ := h
    simp at hp
  · simp only [true_iff]
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    ext a b
    have := h (Finset.mem_univ b)
    push Not at this
    exact this a

open scoped Classical in
lemma pivot_eq_some {M : Matrix (Fin n) (Fin n) ℂ} {p : Fin n} (h : pivot M = some p) :
    ¬ FixesCol M p ∧ ∀ q, p < q → FixesCol M q := by
  unfold pivot at h
  simp only at h
  split_ifs at h with hne
  obtain rfl := Option.some.inj h
  refine ⟨fun hfix => ?_, fun q hq a => ?_⟩
  · have := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
    obtain ⟨a, ha⟩ := this
    exact ha (hfix a)
  · by_contra hcon
    have hmem : q ∈ Finset.univ.filter
        (fun p => ∃ a, M a p ≠ (1 : Matrix (Fin n) (Fin n) ℂ) a p) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hcon⟩
    exact absurd (Finset.le_max' _ q hmem) (not_le.2 hq)

open scoped Classical in
/-- If all columns beyond `p` are fixed, the pivot (if any) is at most `p`, and strictly
less if column `p` is fixed too. -/
lemma pivot_le {M : Matrix (Fin n) (Fin n) ℂ} {p : Fin n} (h : ∀ q, p < q → FixesCol M q) :
    pivot M = none ∨ ∃ p', pivot M = some p' ∧ p' ≤ p ∧ (FixesCol M p → p' < p) := by
  rcases hM : pivot M with _ | p'
  · exact Or.inl rfl
  · right
    refine ⟨p', rfl, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact (pivot_eq_some hM).1 (h p' hlt)
    · intro hp
      rcases lt_or_eq_of_le (show p' ≤ p by
        by_contra hlt; push Not at hlt; exact (pivot_eq_some hM).1 (h p' hlt)) with hlt | rfl
      · exact hlt
      · exact absurd hp (pivot_eq_some hM).1

/-! ### Columns of unitary matrices -/

lemma col_normSq_sum {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ unitaryGroup (Fin n) ℂ)
    (p : Fin n) : ∑ a, normSq (M a p) = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hM) p) p
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have : ((∑ a, normSq (M a p) : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  exact_mod_cast this

lemma entry_eq_zero_of_fixesCol {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ unitaryGroup (Fin n) ℂ) {q p : Fin n} (hq : FixesCol M q) (hqp : q ≠ p) :
    M q p = 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hM) q) p
  rw [Matrix.mul_apply, Matrix.one_apply_ne hqp] at h
  have hq' : ∀ a, M a q = (1 : Matrix (Fin n) (Fin n) ℂ) a q := hq
  simp only [Matrix.star_apply, hq', Matrix.one_apply] at h
  simpa [apply_ite star] using h

/-- In the pivot column of a unitary matrix, entries below the pivot vanish. -/
lemma pivot_col_below {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ unitaryGroup (Fin n) ℂ)
    {p : Fin n} (hp : pivot M = some p) {a : Fin n} (ha : p < a) : M a p = 0 :=
  entry_eq_zero_of_fixesCol hM ((pivot_eq_some hp).2 a ha) (ne_of_gt ha)

/-! ### Odd entries -/

lemma IsOdd.ne_zero {x : ℂ} (h : IsOdd x) : x ≠ 0 := by
  rintro rfl; exact h.2 (by simp)

lemma isOdd_iff_coord {x : ℂ} (hx : x ∈ ZI) :
    ∃ a b : ℤ, x = a + b * I ∧ (IsOdd x ↔ ¬ 2 ∣ a + b) := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 hx
  exact ⟨a, b, rfl, isOdd_intCoord a b⟩

lemma zmod2_sq_add_sq (X Y : ZMod 2) : X ^ 2 + Y ^ 2 = X + Y := by decide +revert

/-- **Lemma (even/odd).** If `v` is a unit vector over `D[i]` with `k = lde v > 0`, then
`γᵏ v` has an even number of odd entries. -/
lemma even_card_odd {v : Fin n → ℂ} (hv : ∀ a, v a ∈ Di) (hunit : ∑ a, normSq (v a) = 1)
    (hk : 0 < lde v) :
    Even (Finset.univ.filter fun a => IsOdd (γ ^ lde v * v a)).card := by
  set k := lde v
  have hw : ∀ a, γ ^ k * v a ∈ ZI := lde_spec hv
  choose x y hxy using fun a => mem_ZI.1 (hw a)
  have hsum : ∑ a, (x a ^ 2 + y a ^ 2) = (2 : ℤ) ^ k := by
    have : ∑ a, normSq (γ ^ k * v a) = (2 : ℝ) ^ k := by
      simp only [map_mul, map_pow, normSq_γ, ← Finset.mul_sum, hunit, mul_one]
    simp only [hxy, normSq_intCoord] at this
    exact_mod_cast this
  have hz : ∑ a, (((x a + y a : ℤ)) : ZMod 2) = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod 2)) hsum
    simp only [Int.cast_sum, Int.cast_add, Int.cast_pow, zmod2_sq_add_sq] at this
    simp only [Int.cast_add, this]
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_lt hk
    rw [hk', pow_succ]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, mul_zero]
  have hcard : ((Finset.univ.filter fun a => IsOdd (γ ^ k * v a)).card : ZMod 2) = 0 := by
    rw [← hz, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hxy a, isOdd_intCoord]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (x a + y a) 2)
    generalize ((x a + y a : ℤ) : ZMod 2) = Z at hd ⊢
    by_cases h2 : (2 : ℤ) ∣ x a + y a
    · simp [h2, hd.2 h2]
    · have : Z ≠ 0 := fun h => h2 (hd.1 h)
      simp only [h2, not_false_eq_true, ite_true, Nat.cast_one]
      have key : ∀ Z : ZMod 2, Z ≠ 0 → (1 : ZMod 2) = Z := by decide
      exact key Z this
  exact (ZMod.natCast_eq_zero_iff_even).1 hcard

/-! ### Row-operation arithmetic (Lemma "Row operation") -/

lemma div_two_mem_ZI {a b : ℤ} : (a + b * I : ℂ) / 2 ∈ ZI ↔ 2 ∣ a ∧ 2 ∣ b := by
  rw [mem_ZI]
  constructor
  · rintro ⟨c, d, h⟩
    rw [div_eq_iff (by norm_num)] at h
    have h' : (a + b * I : ℂ) = ((2 * c : ℤ) : ℂ) + ((2 * d : ℤ) : ℂ) * I := by
      rw [h]; push_cast; ring
    obtain ⟨h1, h2⟩ := intCoord_inj.1 h'
    exact ⟨⟨c, h1⟩, ⟨d, h2⟩⟩
  · rintro ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
    exact ⟨c, d, by push_cast; ring⟩

lemma div_γ_sq_mem_ZI_iff {x : ℂ} : x / γ ^ 2 ∈ ZI ↔ x / 2 ∈ ZI := by
  rw [γ_sq]
  have hI : ∀ y ∈ ZI, I * y ∈ ZI := fun y hy => ZI.mul_mem I_mem_ZI hy
  have e1 : x / 2 = I * (x / (2 * I)) := by field_simp
  have e2 : x / (2 * I) = I * (I * (I * (x / 2))) := by
    field_simp; ring_nf; rw [show I ^ 4 = 1 from I_pow_four]; ring
  constructor
  · intro h; rw [e1]; exact hI _ h
  · intro h; rw [e2]; exact hI _ (hI _ (hI _ h))

/-- With `q` chosen as in Algorithm 2.14, both `(wⱼ ± iᵠ w_ℓ)/2` are Gaussian integers. -/
lemma row_op_arith {wj wl : ℂ} (hj : IsOdd wj) (hl : IsOdd wl) :
    let q := if (wj - wl) / γ ^ 2 ∈ ZI then 0 else 1
    (wj + I ^ q * wl) / 2 ∈ ZI ∧ (wj - I ^ q * wl) / 2 ∈ ZI := by
  obtain ⟨a, b, rfl, ha⟩ := isOdd_iff_coord hj.1
  obtain ⟨c, d, rfl, hc⟩ := isOdd_iff_coord hl.1
  have ha' := ha.1 hj
  have hc' := hc.1 hl
  simp only [div_γ_sq_mem_ZI_iff]
  have e0 : (a + b * I : ℂ) - (c + d * I) = ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * I := by
    push_cast; ring
  rw [e0, div_two_mem_ZI]
  split_ifs with h
  · have e1 : (a + b * I : ℂ) + I ^ 0 * (c + d * I) = ((a + c : ℤ) : ℂ) + ((b + d : ℤ) : ℂ) * I := by
      push_cast; ring
    have e2 : (a + b * I : ℂ) - I ^ 0 * (c + d * I) = ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * I := by
      push_cast; ring
    rw [e1, e2, div_two_mem_ZI, div_two_mem_ZI]
    omega
  · have e1 : (a + b * I : ℂ) + I ^ 1 * (c + d * I) = ((a - d : ℤ) : ℂ) + ((b + c : ℤ) : ℂ) * I := by
      push_cast; ring_nf; rw [I_sq]; ring
    have e2 : (a + b * I : ℂ) - I ^ 1 * (c + d * I) = ((a + d : ℤ) : ℂ) + ((b - c : ℤ) : ℂ) * I := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [e1, e2, div_two_mem_ZI, div_two_mem_ZI]
    omega

end Gaussian

import Proof.CS3.Soundness

/-!
# Proof/CS3/Link

`CliffordCS(3)` inside `U_8(ℤ[½,i])`: each generator of `CliffordCS(3)` is the matrix of a word in
the generators of arXiv:2105.14047 (as in the translation `f` of `Theorem.agda`), once the basis
state `|x₀ x₁ x₂⟩` is numbered `4x₀ + 2x₁ + x₂`:

* `ι = i_[0] ⋯ i_[7]`, `S₀ = i_[4] i_[5] i_[6] i_[7]`, `S₁ = i_[2] i_[3] i_[6] i_[7]`,
  `S₂ = i_[1] i_[3] i_[5] i_[7]`, `CS₀₁ = i_[6] i_[7]`, `CS₁₂ = i_[3] i_[7]`;
* `K₀ = K_[0,4] K_[1,5] K_[2,6] K_[3,7]`, `K₁ = K_[0,2] K_[1,3] K_[4,6] K_[5,7]`,
  `K₂ = K_[0,1] K_[2,3] K_[4,5] K_[6,7]`.

The matrices are compared column by column by kernel evaluation. A vector is stored as
`(1+i)^{-e} v` with `v` over `ℤ[i]`, which makes the two-level `K_[j,k]` exact.
-/

namespace CS3

open Complex Matrix

local notation "φ" => GaussianInt.toComplex

/-! ### Numbering the basis states -/

/-- `|x₀ x₁ x₂⟩ ↦ 4x₀ + 2x₁ + x₂`. -/
def toFin8 (x : Q3) : Fin 8 := ⟨4 * x.1.val + 2 * x.2.1.val + x.2.2.val, by omega⟩

/-- The inverse numbering. -/
def ofFin8 (a : Fin 8) : Q3 :=
  (⟨a.val / 4, by omega⟩, ⟨a.val / 2 % 2, by omega⟩, ⟨a.val % 2, by omega⟩)

/-- The numbering as an equivalence. -/
def eQ : Q3 ≃ Fin 8 where
  toFun := toFin8
  invFun := ofFin8
  left_inv := by decide
  right_inv := by decide

/-- Renumbering the rows and columns, a ring isomorphism. -/
noncomputable def reidx : Matrix Q3 Q3 ℂ ≃ₐ[ℂ] Matrix (Fin 8) (Fin 8) ℂ := reindexAlgEquiv ℂ ℂ eQ

/-! ### Exact vectors and the action of the generators of arXiv:2105.14047 -/

/-- A vector `(1+i)^{-e} v`. -/
structure DV where
  e : ℕ
  v : Fin 8 → GaussianInt

/-- Its value. -/
noncomputable def DV.toC (d : DV) : Fin 8 → ℂ := fun a => ((1 + I)⁻¹) ^ d.e * φ (d.v a)

/-- The action of a generator. -/
def actG : Gaussian.Gen 8 → DV → DV
  | .i j, ⟨e, v⟩ => ⟨e, fun a => if a = j then iz * v a else v a⟩
  | .X j k _, ⟨e, v⟩ => ⟨e, fun a => if a = j then v k else if a = k then v j else v a⟩
  | .K j k _, ⟨e, v⟩ =>
    ⟨e + 1, fun a => if a = j then v j + v k else if a = k then v j - v k else γz * v a⟩

lemma φ_iz' : φ iz = I := by simp [iz, GaussianInt.toComplex_def]

lemma φ_γz' : φ γz = 1 + I := by simp [γz, GaussianInt.toComplex_def]

lemma actG_spec (g : Gaussian.Gen 8) (d : DV) : (actG g d).toC = g.mat *ᵥ d.toC := by
  obtain ⟨e, v⟩ := d
  have hγ : (1 + I : ℂ) ≠ 0 := Gaussian.one_add_I_ne_zero
  funext a
  cases g with
  | i j =>
    simp only [actG, DV.toC, Gaussian.Gen.mat, mulVec, dotProduct, Gaussian.oneLevel,
      Matrix.one_apply]
    rw [Finset.sum_eq_single a (fun b _ hb => by split_ifs <;> simp_all) (by simp)]
    split_ifs with h1 h2 h2 <;> simp_all [φ_iz']
    ring
  | X j k hjk =>
    have hne : j ≠ k := ne_of_lt hjk
    simp only [actG, DV.toC, Gaussian.Gen.mat, mulVec, dotProduct, Gaussian.twoLevel,
      Gaussian.Xmat, Matrix.one_apply]
    by_cases haj : a = j
    · subst haj
      rw [Finset.sum_eq_single k (fun b _ hb => by split_ifs <;> simp_all) (by simp)]
      simp [Ne.symm hne]
    · by_cases hak : a = k
      · subst hak
        rw [Finset.sum_eq_single j (fun b _ hb => by split_ifs <;> simp_all) (by simp)]
        simp [haj]
      · rw [Finset.sum_eq_single a (fun b _ hb => by split_ifs <;> simp_all) (by simp)]
        simp [haj, hak]
  | K j k hjk =>
    have hne : j ≠ k := ne_of_lt hjk
    simp only [actG, DV.toC, Gaussian.Gen.mat, mulVec, dotProduct, Gaussian.twoLevel,
      Gaussian.Kmat, Matrix.one_apply, Matrix.smul_apply]
    by_cases haj : a = j
    · subst haj
      rw [Fintype.sum_eq_add a k hne (fun b hb => by split_ifs <;> simp_all)]
      simp [map_add, pow_succ]; ring
    · by_cases hak : a = k
      · subst hak
        rw [Fintype.sum_eq_add j a (Ne.symm haj) (fun b hb => by split_ifs <;> simp_all)]
        simp [haj, map_sub, pow_succ]; ring
      · rw [Finset.sum_eq_single a (fun b _ hb => by split_ifs <;> simp_all) (by simp)]
        simp [haj, hak, φ_γz', pow_succ]
        field_simp

/-- Apply a word. -/
def applyG (l : List (Gaussian.Gen 8)) (d : DV) : DV := l.foldr actG d

lemma applyG_spec (l : List (Gaussian.Gen 8)) (d : DV) :
    (applyG l d).toC = Gaussian.eval (FreeMonoid.ofList l) *ᵥ d.toC := by
  induction l with
  | nil => simp [applyG]
  | cons g l ih =>
    rw [applyG, List.foldr_cons, ← applyG, actG_spec, ih, FreeMonoid.ofList_cons, map_mul,
      Gaussian.eval, FreeMonoid.lift_eval_of, ← Gaussian.eval, mulVec_mulVec]

/-! ### The translation and the comparison -/

/-- The generators of `CliffordCS(3)` as words in those of arXiv:2105.14047. -/
def fB : Gen → List (Gaussian.Gen 8)
  | .i => [.i 0, .i 1, .i 2, .i 3, .i 4, .i 5, .i 6, .i 7]
  | .S 0 => [.i 4, .i 5, .i 6, .i 7]
  | .S 1 => [.i 2, .i 3, .i 6, .i 7]
  | .S 2 => [.i 1, .i 3, .i 5, .i 7]
  | .CS01 => [.i 6, .i 7]
  | .CS12 => [.i 3, .i 7]
  | .K 0 => [.K 0 4 (by decide), .K 1 5 (by decide), .K 2 6 (by decide), .K 3 7 (by decide)]
  | .K 1 => [.K 0 2 (by decide), .K 1 3 (by decide), .K 4 6 (by decide), .K 5 7 (by decide)]
  | .K 2 => [.K 0 1 (by decide), .K 2 3 (by decide), .K 4 5 (by decide), .K 6 7 (by decide)]

/-- The basis vector `e_y`. -/
def eB (y : Fin 8) : DV := ⟨0, fun a => if a = y then 1 else 0⟩

/-- Column `y` of the two sides agree (cross-multiplied by powers of `1 + i`). -/
def colCheck (g : Gen) (y : Fin 8) : Bool :=
  let d := applyG (fB g) (eB y)
  (List.finRange 8).all fun a =>
    γz ^ g.nK * d.v a == γz ^ d.e * g.matZ (ofFin8 a) (ofFin8 y)

lemma colCheck_all (g : Gen) (y : Fin 8) : colCheck g y = true := by
  cases g with
  | K q => revert q y; decide +kernel
  | S q => revert q y; decide +kernel
  | _ => revert y; decide +kernel

lemma eB_toC (y : Fin 8) : (eB y).toC = Pi.single y 1 := by
  funext a
  simp only [DV.toC, eB, pow_zero, one_mul, Pi.single_apply]
  split_ifs <;> simp

/-- **Each generator of `CliffordCS(3)` is the matrix of its translation.** -/
lemma eval_fB (g : Gen) : Gaussian.eval (FreeMonoid.ofList (fB g)) = reidx g.mat := by
  have hγ : (1 + I : ℂ) ≠ 0 := Gaussian.one_add_I_ne_zero
  ext a y
  have hcol := applyG_spec (fB g) (eB y)
  rw [eB_toC, mulVec_single_one] at hcol
  have h := congrFun hcol a
  rw [Matrix.col_apply] at h
  rw [← h]
  have hc := List.all_eq_true.1 (colCheck_all g y) a (List.mem_finRange a)
  simp only [beq_iff_eq] at hc
  have hc' := congrArg φ hc
  simp only [map_mul, map_pow, φ_γz'] at hc'
  simp only [reidx, coe_reindexAlgEquiv, reindex_apply, submatrix_apply, eQ, Equiv.coe_fn_symm_mk,
    Gen.mat_eq, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, DV.toC]
  set d := applyG (fB g) (eB y)
  -- `(1+i)^{nK} φ(d.v a) = (1+i)^{d.e} φ(Z)` gives `(1+i)^{-d.e} φ(d.v a) = (1+i)^{-nK} φ(Z)`.
  have hk := pow_ne_zero g.nK hγ
  have he := pow_ne_zero d.e hγ
  rw [inv_pow, inv_pow]
  field_simp
  linear_combination hc'

/-- **`CliffordCS(3)` in `U_8`.** Evaluation commutes with the translation. -/
theorem eval_lift_fB (w : FreeMonoid Gen) :
    Gaussian.eval (FreeMonoid.lift (fun g => FreeMonoid.ofList (fB g)) w) = reidx (eval w) := by
  have : Gaussian.eval.comp (FreeMonoid.lift fun g => FreeMonoid.ofList (fB g)) =
      (reidx : Matrix Q3 Q3 ℂ →* Matrix (Fin 8) (Fin 8) ℂ).comp eval :=
    FreeMonoid.hom_eq fun g => by
      simp only [MonoidHom.comp_apply, FreeMonoid.lift_eval_of, eval_fB]
      rfl
  exact DFunLike.congr_fun this w

end CS3

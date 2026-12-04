import Proof.Soundness.Basic

/-!
# Proof/Completeness/Quotient

The monoid `Q n = 𝒢* / ∼_ℛ` presented by the generators and the relations of Figure 1,
the images of the generators in it, and the embedding `Q n →* Q (n+1)` induced by
`Fin.castSucc` on indices. Also: the embedding of `n × n` matrices into `(n+1) × (n+1)`
matrices as the upper-left block, and its compatibility with evaluation.
-/

namespace Gaussian

open Complex Matrix

variable {n : ℕ}

/-! ### The presented monoid -/

/-- The monoid presented by `𝒢` and `ℛ`. -/
abbrev Q (n : ℕ) := (RelEquiv n).Quotient

/-- The class of a word. -/
def cls : FreeMonoid (Gen n) →* Q n := (RelEquiv n).mk'

/-- The class of a generator. -/
def gq (g : Gen n) : Q n := cls (FreeMonoid.of g)

lemma cls_eq_iff {w v : FreeMonoid (Gen n)} : cls w = cls v ↔ RelEquiv n w v := Con.eq _

lemma cls_eq_of_rel {w v : FreeMonoid (Gen n)} (h : Rel w v) : cls w = cls v :=
  cls_eq_iff.2 (ConGen.Rel.of _ _ h)

lemma cls_of (g : Gen n) : cls (FreeMonoid.of g) = gq g := rfl

lemma cls_ofList (l : List (Gen n)) : cls (FreeMonoid.ofList l) = (l.map gq).prod := by
  induction l with
  | nil => simp
  | cons g t ih =>
    rw [show FreeMonoid.ofList (g :: t) = FreeMonoid.of g * FreeMonoid.ofList t from rfl,
      map_mul, ih, cls_of, List.map_cons, List.prod_cons]

lemma cls_surjective : Function.Surjective (cls : FreeMonoid (Gen n) → Q n) :=
  Con.mk'_surjective

/-- Evaluation is well defined on `Q n`, by soundness. -/
noncomputable def evalQ (n : ℕ) : Q n →* Matrix (Fin n) (Fin n) ℂ :=
  (RelEquiv n).lift eval (Con.conGen_le.2 fun _ _ h => (Con.ker_rel eval).2 (Rel.eval_eq h))

@[simp] lemma evalQ_q (w : FreeMonoid (Gen n)) : evalQ n (cls w) = eval w := rfl

@[simp] lemma evalQ_gq (g : Gen n) : evalQ n (gq g) = g.mat := by
  simp [gq, eval, FreeMonoid.lift_eval_of]

/-! ### Generators are invertible in `Q n` -/

lemma gq_inv_mul (g : Gen n) : cls (FreeMonoid.ofList g.inv) * gq g = 1 := by
  cases g with
  | i j =>
    have h := cls_eq_of_rel (Rel.r1 (n := n) j)
    simp only [map_pow, map_one] at h
    simp only [Gen.inv, cls_ofList, List.map_replicate, List.prod_replicate, gq]
    rw [← pow_succ, h]
  | X j k hjk =>
    have h := cls_eq_of_rel (Rel.r2 (n := n) j k hjk)
    simp only [map_pow, map_one] at h
    simp only [Gen.inv, cls_ofList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, gq]
    rw [← sq, h]
  | K j k hjk =>
    have h := cls_eq_of_rel (Rel.r3 (n := n) j k hjk)
    simp only [map_pow, map_one] at h
    simp only [Gen.inv, cls_ofList, List.map_replicate, List.prod_replicate, gq]
    rw [← pow_succ, h]

lemma gq_mul_inv (g : Gen n) : gq g * cls (FreeMonoid.ofList g.inv) = 1 := by
  cases g with
  | i j =>
    have h := cls_eq_of_rel (Rel.r1 (n := n) j)
    simp only [map_pow, map_one] at h
    simp only [Gen.inv, cls_ofList, List.map_replicate, List.prod_replicate, gq]
    rw [← pow_succ', h]
  | X j k hjk =>
    have h := cls_eq_of_rel (Rel.r2 (n := n) j k hjk)
    simp only [map_pow, map_one] at h
    simp only [Gen.inv, cls_ofList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, gq]
    rw [← sq, h]
  | K j k hjk =>
    have h := cls_eq_of_rel (Rel.r3 (n := n) j k hjk)
    simp only [map_pow, map_one] at h
    simp only [Gen.inv, cls_ofList, List.map_replicate, List.prod_replicate, gq]
    rw [← pow_succ', h]

lemma isUnit_gq (g : Gen n) : IsUnit (gq g) :=
  isUnit_iff_exists.2 ⟨_, gq_mul_inv g, gq_inv_mul g⟩

lemma isUnit_Q (x : Q n) : IsUnit x := by
  obtain ⟨w, rfl⟩ := cls_surjective x
  rw [← FreeMonoid.ofList_toList w, cls_ofList]
  induction w.toList with
  | nil => simp
  | cons g t ih => rw [List.map_cons, List.prod_cons]; exact (isUnit_gq g).mul ih

/-- `Q n` is a group. -/
noncomputable instance (n : ℕ) : Group (Q n) where
  inv x := ((isUnit_Q x).unit⁻¹ : (Q n)ˣ)
  inv_mul_cancel x := (isUnit_Q x).val_inv_mul

/-! ### Changing the dimension -/

/-- A generator for `n` regarded as a generator for `n + 1` (indices via `castSucc`). -/
def Gen.lift : Gen n → Gen (n + 1)
  | .i j => .i j.castSucc
  | .X j k h => .X j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.2 h)
  | .K j k h => .K j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.2 h)

lemma Rel.lift {w v : FreeMonoid (Gen n)} (h : Rel w v) :
    Rel (FreeMonoid.map Gen.lift w) (FreeMonoid.map Gen.lift v) := by
  have lt : ∀ {a b : Fin n}, a < b → a.castSucc < b.castSucc :=
    fun h => Fin.castSucc_lt_castSucc_iff.2 h
  have ne : ∀ {a b : Fin n}, a ≠ b → a.castSucc ≠ b.castSucc :=
    fun h e => h (Fin.castSucc_injective _ e)
  cases h <;> simp only [map_mul, map_pow, map_one, FreeMonoid.map_of, Gen.lift]
  · exact Rel.r1 _
  · exact Rel.r2 _ _ (lt ‹_›)
  · exact Rel.r3 _ _ (lt ‹_›)
  · exact Rel.r4 _ _ (ne ‹_›)
  · exact Rel.r5 _ _ _ (lt ‹_›) (ne ‹_›) (ne ‹_›)
  · exact Rel.r6 _ _ _ (lt ‹_›) (ne ‹_›) (ne ‹_›)
  · rename_i h1 h2 h3 h4 h5 h6
    exact Rel.r7 _ _ _ _ (lt h1) (lt h2) (ne h3) (ne h4) (ne h5) (ne h6)
  · rename_i h1 h2 h3 h4 h5 h6
    exact Rel.r8 _ _ _ _ (lt h1) (lt h2) (ne h3) (ne h4) (ne h5) (ne h6)
  · rename_i h1 h2 h3 h4 h5 h6
    exact Rel.r9 _ _ _ _ (lt h1) (lt h2) (ne h3) (ne h4) (ne h5) (ne h6)
  · exact Rel.r10 _ _ (lt ‹_›)
  · rename_i h1 h2 h3; exact Rel.r11 _ _ _ (lt h1) (lt h2) (lt h3)
  · rename_i h1 h2 h3; exact Rel.r11' _ _ _ (lt h1) (lt h2) (lt h3)
  · rename_i h1 h2 h3; exact Rel.r12 _ _ _ (lt h1) (lt h2) (lt h3)
  · rename_i h1 h2 h3; exact Rel.r12' _ _ _ (lt h1) (lt h2) (lt h3)
  · exact Rel.r13 _ _ (lt ‹_›)
  · exact Rel.r14 _ _ (lt ‹_›)
  · exact Rel.r15 _ _ (lt ‹_›)
  · exact Rel.r16 _ _ (lt ‹_›)
  · rename_i h1 h2 h3 h4 h5
    exact Rel.r17 _ _ _ _ (lt h1) (lt h2) (lt h3) (lt h4) (ne h5)

/-- The embedding `ι : Q n →* Q (n+1)`. -/
def ι (n : ℕ) : Q n →* Q (n + 1) :=
  (RelEquiv n).lift (cls.comp (FreeMonoid.map Gen.lift))
    (Con.conGen_le.2 fun _ _ h => (Con.ker_rel _).2 (cls_eq_of_rel h.lift))

@[simp] lemma ι_q (w : FreeMonoid (Gen n)) : ι n (cls w) = cls (FreeMonoid.map Gen.lift w) := rfl

@[simp] lemma ι_gq (g : Gen n) : ι n (gq g) = gq g.lift := by
  simp [gq, FreeMonoid.map_of]

/-! ### Embedding matrices as the upper-left block -/

/-- `M ↦ [[M, 0], [0, 1]]`, indexed by `Fin (n+1)` with the new index last. -/
def embedMat (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun a b =>
    if h : a = Fin.last n ∨ b = Fin.last n then (if a = b then 1 else 0)
    else M (a.castPred fun h' => h (Or.inl h')) (b.castPred fun h' => h (Or.inr h'))

@[simp] lemma embedMat_castSucc (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    embedMat M a.castSucc b.castSucc = M a b := by
  simp [embedMat, Fin.castSucc_ne_last]

@[simp] lemma embedMat_last_left (M : Matrix (Fin n) (Fin n) ℂ) (b : Fin (n + 1)) :
    embedMat M (Fin.last n) b = if Fin.last n = b then 1 else 0 := by
  simp [embedMat]

@[simp] lemma embedMat_last_right (M : Matrix (Fin n) (Fin n) ℂ) (a : Fin (n + 1)) :
    embedMat M a (Fin.last n) = if a = Fin.last n then 1 else 0 := by
  simp [embedMat]

lemma embedMat_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    embedMat (A * B) = embedMat A * embedMat B := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

lemma embedMat_one : embedMat (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

lemma embedMat_injective : Function.Injective (embedMat (n := n)) := by
  intro A B h
  ext a b
  have := congrFun (congrFun h a.castSucc) b.castSucc
  simpa using this

/-- `embedMat` as a monoid homomorphism. -/
def embedHom (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ where
  toFun := embedMat
  map_one' := embedMat_one
  map_mul' := embedMat_mul

lemma Gen.lift_mat (g : Gen n) : g.lift.mat = embedMat g.mat := by
  ext a b
  cases g with
  | i j =>
    simp only [Gen.lift, Gen.mat]
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [oneLevel_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj]
  | X j k h =>
    have hjk : j ≠ k := ne_of_lt h
    simp only [Gen.lift, Gen.mat]
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [twoLevel_apply _ hjk, twoLevel_apply _ (Fin.castSucc_inj.not.2 hjk),
        Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj]
  | K j k h =>
    have hjk : j ≠ k := ne_of_lt h
    simp only [Gen.lift, Gen.mat]
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [twoLevel_apply _ hjk, twoLevel_apply _ (Fin.castSucc_inj.not.2 hjk),
        Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Fin.castSucc_inj]

lemma eval_map_lift (w : FreeMonoid (Gen n)) :
    eval (FreeMonoid.map Gen.lift w) = embedMat (eval w) := by
  have : eval.comp (FreeMonoid.map (Gen.lift (n := n))) = (embedHom n).comp eval :=
    FreeMonoid.hom_eq fun g => by
      simp [eval, FreeMonoid.lift_eval_of, FreeMonoid.map_of, embedHom, Gen.lift_mat]
  exact DFunLike.congr_fun this w

lemma evalQ_ι (x : Q n) : evalQ (n + 1) (ι n x) = embedMat (evalQ n x) := by
  obtain ⟨w, rfl⟩ := cls_surjective x
  simp [eval_map_lift]

end Gaussian

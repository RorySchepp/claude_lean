import StatementCS3
import Proof.Matrices.Basic

/-!
# Proof/CS3/Soundness

Theorem 3.2 of the Clifford+CS paper, soundness: every relation of Figure 2 holds.

Each generator is `(1+i)^{-e}` times a matrix with Gaussian-integer entries (`e = 1` for `K_q`,
`e = 0` otherwise), so a relation `w ∼ v` holds iff `(1+i)^{#K(v)} ⟦w⟧_ℤ = (1+i)^{#K(w)} ⟦v⟧_ℤ`
for the Gaussian-integer matrices `⟦-⟧_ℤ`. That equation is decided by evaluation in the
kernel (`decide +kernel`; no `native_decide`, no axioms).
-/

namespace CS3

open Complex Matrix
open scoped Kronecker

/-! ### The Gaussian-integer model -/

/-- The scalar `i` in `ℤ[i]`. -/
def iz : GaussianInt := ⟨0, 1⟩

/-- `1 + i` in `ℤ[i]`. -/
def γz : GaussianInt := ⟨1, 1⟩

/-- `(1+i) K` on one qubit, with entries in `ℤ[i]`. -/
def K2 : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 1; 1, -1]

/-- `(1+i) K_q`, with entries in `ℤ[i]`. -/
def Kz : Fin 3 → Matrix Q3 Q3 GaussianInt
  | 0 => K2 ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) GaussianInt) ⊗ₖ 1)
  | 1 => 1 ⊗ₖ (K2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) GaussianInt))
  | 2 => 1 ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) GaussianInt) ⊗ₖ K2)

/-- The diagonal matrix with `i` where `f` holds and `1` elsewhere. -/
def dz (f : Q3 → Bool) : Matrix Q3 Q3 GaussianInt := fun x y =>
  if x = y then (if f x then iz else 1) else 0

/-- The Gaussian-integer matrix of a generator. -/
def Gen.matZ : Gen → Matrix Q3 Q3 GaussianInt
  | .i => dz fun _ => true
  | .K q => Kz q
  | .S q => dz fun x => bit q x = 1
  | .CS01 => dz fun x => x.1 = 1 && x.2.1 = 1
  | .CS12 => dz fun x => x.2.1 = 1 && x.2.2 = 1

/-- The number of `K`s in a generator. -/
def Gen.nK : Gen → ℕ
  | .K _ => 1
  | _ => 0

/-- Evaluation in the Gaussian-integer model. -/
def evalZ : FreeMonoid Gen →* Matrix Q3 Q3 GaussianInt := FreeMonoid.lift Gen.matZ

/-- The number of `K`s in a word. -/
def cnt (w : FreeMonoid Gen) : ℕ := (w.toList.map Gen.nK).sum

/-- The decidable criterion for `⟦w⟧ = ⟦v⟧`. -/
def Check (w v : FreeMonoid Gen) : Prop := γz ^ cnt v • evalZ w = γz ^ cnt w • evalZ v

instance (w v : FreeMonoid Gen) : Decidable (Check w v) := by unfold Check; infer_instance

/-! ### The model is faithful -/

local notation "φ" => GaussianInt.toComplex

lemma φ_iz : φ iz = I := by simp [iz, GaussianInt.toComplex_def]

lemma φ_γz : φ γz = 1 + I := by simp [γz, GaussianInt.toComplex_def]

lemma dz_map (f : Q3 → Bool) (g : Q3 → ℂ) (hg : ∀ x, g x = if f x then I else 1) :
    (dz f).map φ = diagonal g := by
  ext x y
  simp only [dz, map_apply, diagonal_apply, hg]
  split_ifs <;> simp [φ_iz]

lemma map_kron {l m n p : Type*} (A : Matrix l m GaussianInt) (B : Matrix n p GaussianInt) :
    (A ⊗ₖ B).map φ = A.map φ ⊗ₖ B.map φ := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]

lemma K2_map : (1 + I : ℂ)⁻¹ • K2.map φ = Gaussian.Kmat := by
  rw [Gaussian.Kmat]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [K2]

lemma Kz_map (q : Fin 3) : (1 + I)⁻¹ • (Kz q).map φ = Kmat3 q := by
  fin_cases q <;>
    simp only [Kz, Kmat3, map_kron, Matrix.map_one _ (map_zero φ) (map_one φ), ← K2_map,
      smul_kronecker, kronecker_smul]

lemma Gen.mat_eq (g : Gen) : g.mat = ((1 + I)⁻¹) ^ g.nK • g.matZ.map φ := by
  cases g with
  | i =>
    simp only [Gen.mat, Gen.nK, pow_zero, one_smul, Gen.matZ]
    rw [dz_map _ (fun _ => I) (by simp)]
    ext x y; simp only [iMat, Matrix.smul_apply, Matrix.one_apply, diagonal_apply]
    split_ifs <;> simp
  | K q => simp only [Gen.mat, Gen.nK, pow_one, Gen.matZ, Kz_map]
  | S q =>
    simp only [Gen.mat, Gen.nK, pow_zero, one_smul, Gen.matZ]
    rw [dz_map _ (fun x => if bit q x = 1 then I else 1) (fun x => by simp)]; rfl
  | CS01 =>
    simp only [Gen.mat, Gen.nK, pow_zero, one_smul, Gen.matZ]
    rw [dz_map _ (fun x => if x.1 = 1 ∧ x.2.1 = 1 then I else 1) (fun x => by simp)]; rfl
  | CS12 =>
    simp only [Gen.mat, Gen.nK, pow_zero, one_smul, Gen.matZ]
    rw [dz_map _ (fun x => if x.2.1 = 1 ∧ x.2.2 = 1 then I else 1) (fun x => by simp)]; rfl

lemma cnt_mul (w v : FreeMonoid Gen) : cnt (w * v) = cnt w + cnt v := by
  simp [cnt, FreeMonoid.toList_mul]

lemma eval_eq (w : FreeMonoid Gen) : eval w = ((1 + I)⁻¹) ^ cnt w • (evalZ w).map φ := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [cnt]
  | of_mul g w ih =>
    rw [map_mul, map_mul, eval, FreeMonoid.lift_eval_of, ← eval, ih, Gen.mat_eq, evalZ,
      FreeMonoid.lift_eval_of, ← evalZ, cnt_mul, Matrix.map_mul, smul_mul_smul_comm, pow_add]
    simp [cnt]

lemma eval_eq_of_check {w v : FreeMonoid Gen} (h : Check w v) : eval w = eval v := by
  have h' := congrArg (Matrix.map · φ) h
  rw [Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_smul' _ _ _ (map_mul φ), map_pow, map_pow,
    φ_γz] at h'
  have hγ : (1 + I : ℂ) ≠ 0 := Gaussian.one_add_I_ne_zero
  rw [eval_eq, eval_eq]
  calc ((1 + I)⁻¹) ^ cnt w • (evalZ w).map φ
      = ((1 + I)⁻¹) ^ (cnt w + cnt v) • ((1 + I) ^ cnt v • (evalZ w).map φ) := by
        rw [smul_smul]; congr 1
        rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ, one_pow, mul_one]
    _ = ((1 + I)⁻¹) ^ (cnt w + cnt v) • ((1 + I) ^ cnt w • (evalZ v).map φ) := by rw [h']
    _ = ((1 + I)⁻¹) ^ cnt v • (evalZ v).map φ := by
        rw [smul_smul]; congr 1
        rw [pow_add, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hγ, one_pow, one_mul]


/-! ### A fast decision procedure: applying words to basis vectors -/

/-- Flip qubit `q` of a basis state. -/
def flipQ : Fin 3 → Q3 → Q3
  | 0, x => (if x.1 = 0 then 1 else 0, x.2)
  | 1, x => (x.1, if x.2.1 = 0 then 1 else 0, x.2.2)
  | 2, x => (x.1, x.2.1, if x.2.2 = 0 then 1 else 0)

/-- The action of a generator's Gaussian-integer matrix on a vector. -/
def actZ : Gen → (Q3 → GaussianInt) → (Q3 → GaussianInt)
  | .i, v => fun x => iz * v x
  | .K q, v => fun x => if bit q x = 0 then v x + v (flipQ q x) else v (flipQ q x) - v x
  | .S q, v => fun x => if bit q x = 1 then iz * v x else v x
  | .CS01, v => fun x => if x.1 = 1 ∧ x.2.1 = 1 then iz * v x else v x
  | .CS12, v => fun x => if x.2.1 = 1 ∧ x.2.2 = 1 then iz * v x else v x

lemma actZ_eq (g : Gen) (v : Q3 → GaussianInt) : actZ g v = g.matZ *ᵥ v := by
  funext ⟨a, b, c⟩
  cases g with
  | K q =>
    fin_cases q <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [actZ, Gen.matZ, Kz, K2, kroneckerMap_apply, bit, flipQ, mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  | _ =>
    simp [actZ, Gen.matZ, dz, mulVec, dotProduct, ite_mul]

/-- Apply a word to a vector, one generator at a time. -/
def applyW (w : FreeMonoid Gen) (v : Q3 → GaussianInt) : Q3 → GaussianInt :=
  w.toList.foldr actZ v

lemma applyW_eq (w : FreeMonoid Gen) (v : Q3 → GaussianInt) : applyW w v = evalZ w *ᵥ v := by
  induction w using FreeMonoid.inductionOn' generalizing v with
  | one => simp [applyW]
  | of_mul g w ih =>
    simp only [applyW, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.foldr_cons] at ih ⊢
    rw [ih, actZ_eq, map_mul, evalZ, FreeMonoid.lift_eval_of, ← evalZ, Matrix.mulVec_mulVec]

/-- The basis vector `e_y`. -/
def basisZ (y : Q3) : Q3 → GaussianInt := fun x => if x = y then 1 else 0

lemma mulVec_basisZ (M : Matrix Q3 Q3 GaussianInt) (x y : Q3) : (M *ᵥ basisZ y) x = M x y := by
  simp [mulVec, dotProduct, basisZ]

/-- The column-by-column criterion. -/
def CheckV (w v : FreeMonoid Gen) : Prop :=
  ∀ y x : Q3, γz ^ cnt v * applyW w (basisZ y) x = γz ^ cnt w * applyW v (basisZ y) x

lemma check_of_checkV {w v : FreeMonoid Gen} (h : CheckV w v) : Check w v := by
  unfold Check
  refine Matrix.ext fun x y => ?_
  have := h y x
  rw [applyW_eq, applyW_eq, mulVec_basisZ, mulVec_basisZ] at this
  simpa [Matrix.smul_apply] using this

/-! The kernel evaluates `CheckV` fastest with vectors stored as eight explicit entries, so
that each entry is computed once per generator. -/

/-- A vector in `ℤ[i]^8`, with one field per basis state. -/
structure V8 where
  (e0 e1 e2 e3 e4 e5 e6 e7 : GaussianInt)
deriving DecidableEq

/-- The entries of a `V8`. -/
def V8.get (v : V8) : Q3 → GaussianInt
  | (0, 0, 0) => v.e0 | (0, 0, 1) => v.e1 | (0, 1, 0) => v.e2 | (0, 1, 1) => v.e3
  | (1, 0, 0) => v.e4 | (1, 0, 1) => v.e5 | (1, 1, 0) => v.e6 | (1, 1, 1) => v.e7

/-- Tabulate a vector. -/
def V8.ofFun (f : Q3 → GaussianInt) : V8 :=
  ⟨f (0, 0, 0), f (0, 0, 1), f (0, 1, 0), f (0, 1, 1), f (1, 0, 0), f (1, 0, 1), f (1, 1, 0),
    f (1, 1, 1)⟩

lemma V8.get_ofFun (f : Q3 → GaussianInt) : (V8.ofFun f).get = f := by
  funext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Apply a list of generators to a tabulated vector. -/
def applyV (l : List Gen) (v : V8) : V8 := l.foldr (fun g u => V8.ofFun (actZ g u.get)) v

lemma applyV_get (l : List Gen) (v : V8) : (applyV l v).get = l.foldr actZ v.get := by
  induction l with
  | nil => rfl
  | cons g l ih => simp only [applyV, List.foldr_cons, V8.get_ofFun] at ih ⊢; rw [ih]

/-- The eight basis states. -/
def allQ3 : List Q3 :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

lemma mem_allQ3 (y : Q3) : y ∈ allQ3 := by
  rcases y with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The criterion as a boolean, evaluated by the kernel. -/
def checkB (w v : FreeMonoid Gen) : Bool :=
  allQ3.all fun y =>
    V8.ofFun (fun x => γz ^ cnt v * (applyV w.toList (V8.ofFun (basisZ y))).get x) ==
      V8.ofFun (fun x => γz ^ cnt w * (applyV v.toList (V8.ofFun (basisZ y))).get x)

lemma checkV_of_checkB {w v : FreeMonoid Gen} (h : checkB w v = true) : CheckV w v := by
  intro y x
  have h1 := congrArg (fun u => V8.get u x)
    (beq_iff_eq.1 (List.all_eq_true.1 h y (mem_allQ3 y)))
  simpa only [V8.get_ofFun, applyV_get, applyW] using h1

/-! ### Every relation passes the check -/

section Relations

local notation "ε" => (1 : FreeMonoid Gen)
local notation "ι" => FreeMonoid.of Gen.i
local notation "K_" q => FreeMonoid.of (Gen.K q)
local notation "S_" q => FreeMonoid.of (Gen.S q)
local notation "CS₀₁" => FreeMonoid.of Gen.CS01
local notation "CS₁₂" => FreeMonoid.of Gen.CS12

lemma check_c1 : checkB (ι ^ 4) ε = true := by decide +kernel

lemma check_c2 : ∀ q : Fin 3, checkB ((K_ q) * (K_ q)) (ι ^ 3) = true := by decide +kernel

lemma check_c3 : ∀ q : Fin 3, checkB ((S_ q) ^ 4) ε = true := by decide +kernel

lemma check_c4 : ∀ q : Fin 3, checkB ((S_ q) * (K_ q) * (S_ q) * (K_ q) * (S_ q) * (K_ q))
    (ι ^ 3) = true := by
  decide +kernel

lemma check_c5_01 : checkB (CS₀₁ ^ 4) ε = true := by decide +kernel

lemma check_c5_12 : checkB (CS₁₂ ^ 4) ε = true := by decide +kernel

lemma check_c6_01 : checkB (CS₀₁ * (S_ 0)) ((S_ 0) * CS₀₁) = true := by decide +kernel

lemma check_c6_12 : checkB (CS₁₂ * (S_ 1)) ((S_ 1) * CS₁₂) = true := by decide +kernel

lemma check_c7_01 : checkB (CS₀₁ * (S_ 1)) ((S_ 1) * CS₀₁) = true := by decide +kernel

lemma check_c7_12 : checkB (CS₁₂ * (S_ 2)) ((S_ 2) * CS₁₂) = true := by decide +kernel

lemma check_c8_01 : checkB (Xw 0 * CS₀₁) (CS₀₁ * CS₀₁ * CS₀₁ * Xw 0 * (S_ 1)) = true := by decide +kernel

lemma check_c8_12 : checkB (Xw 1 * CS₁₂) (CS₁₂ * CS₁₂ * CS₁₂ * Xw 1 * (S_ 2)) = true := by decide +kernel

lemma check_c9_01 : checkB (Xw 1 * CS₀₁) (CS₀₁ * CS₀₁ * CS₀₁ * Xw 1 * (S_ 0)) = true := by decide +kernel

lemma check_c9_12 : checkB (Xw 2 * CS₁₂) (CS₁₂ * CS₁₂ * CS₁₂ * Xw 2 * (S_ 1)) = true := by decide +kernel

lemma check_c10_01 : checkB (CS₀₁ * (K_ 0) * CS₀₁ * (K_ 0) * (S_ 0))
    ((S_ 0) * (K_ 0) * CS₀₁ * (K_ 0) * CS₀₁) = true := by
  decide +kernel

lemma check_c10_12 : checkB (CS₁₂ * (K_ 1) * CS₁₂ * (K_ 1) * (S_ 1))
    ((S_ 1) * (K_ 1) * CS₁₂ * (K_ 1) * CS₁₂) = true := by
  decide +kernel

lemma check_c11_01 : checkB (CS₀₁ * (K_ 1) * CS₀₁ * (K_ 1) * (S_ 1))
    ((S_ 1) * (K_ 1) * CS₀₁ * (K_ 1) * CS₀₁) = true := by
  decide +kernel

lemma check_c11_12 : checkB (CS₁₂ * (K_ 2) * CS₁₂ * (K_ 2) * (S_ 2))
    ((S_ 2) * (K_ 2) * CS₁₂ * (K_ 2) * CS₁₂) = true := by
  decide +kernel

lemma check_c12 : checkB (CS₁₂ * CS₀₁) (CS₀₁ * CS₁₂) = true := by decide +kernel

lemma check_c13 : checkB (CX10 * CX01 * CS₁₂ * CX01 * CX10)
    (CX12 * CX21 * CS₀₁ * CX21 * CX12) = true := by
  decide +kernel

lemma check_c14 : checkB (CS₁₂ * CX01 * CS₁₂ * CS₁₂ * CS₁₂ * CX01)
    (CS₀₁ * CX21 * CS₀₁ * CS₀₁ * CS₀₁ * CX21) = true := by
  decide +kernel

lemma check_c15 : checkB (CX10 * CX01 * CS₁₂ * CS₁₂ * CX01 * CX10)
    (CX01 * CS₁₂ * CS₁₂ * CX01 * CS₁₂ * CS₁₂) = true := by
  decide +kernel

lemma check_c16 : checkB (CS₁₂ * (K_ 1) * CS₁₂ * (K_ 1) * CS₀₁ * (K_ 1) * CS₀₁)
    (CS₀₁ * (K_ 1) * CS₀₁ * (K_ 1) * CS₁₂ * (K_ 1) * CS₁₂) = true := by
  decide +kernel

lemma check_c17 : checkB (CS₁₂ * (K_ 1) * CS₁₂ * CS₁₂ * CS₁₂ * (K_ 1) * CS₀₁ * (K_ 1) * CS₁₂)
    (CS₀₁ * (K_ 1) * CS₀₁ * CS₀₁ * CS₀₁ * (K_ 1) * CS₁₂ * (K_ 1) * CS₀₁) = true := by
  decide +kernel

lemma check_i_comm (g : Gen) : checkB (ι * FreeMonoid.of g) (FreeMonoid.of g * ι) = true := by
  cases g with
  | K q => revert q; decide +kernel
  | S q => revert q; decide +kernel
  | _ => decide +kernel

lemma check_SS : ∀ q r : Fin 3, q ≠ r → checkB ((S_ r) * (S_ q))
    ((S_ q) * (S_ r)) = true := by
  decide +kernel

lemma check_KK : ∀ q r : Fin 3, q ≠ r → checkB ((K_ r) * (K_ q))
    ((K_ q) * (K_ r)) = true := by
  decide +kernel

lemma check_SK : ∀ q r : Fin 3, q ≠ r → checkB ((S_ r) * (K_ q))
    ((K_ q) * (S_ r)) = true := by
  decide +kernel

lemma check_CS01_S2 : checkB (CS₀₁ * (S_ 2)) ((S_ 2) * CS₀₁) = true := by decide +kernel

lemma check_CS12_S0 : checkB (CS₁₂ * (S_ 0)) ((S_ 0) * CS₁₂) = true := by decide +kernel

lemma check_CS01_K2 : checkB (CS₀₁ * (K_ 2)) ((K_ 2) * CS₀₁) = true := by decide +kernel

lemma check_CS12_K0 : checkB (CS₁₂ * (K_ 0)) ((K_ 0) * CS₁₂) = true := by decide +kernel

lemma Rel.check {w v : FreeMonoid Gen} (h : Rel w v) : checkB w v = true := by
  cases h with
  | c1 => exact check_c1
  | c2 q => exact check_c2 q
  | c3 q => exact check_c3 q
  | c4 q => exact check_c4 q
  | c5_01 => exact check_c5_01
  | c5_12 => exact check_c5_12
  | c6_01 => exact check_c6_01
  | c6_12 => exact check_c6_12
  | c7_01 => exact check_c7_01
  | c7_12 => exact check_c7_12
  | c8_01 => exact check_c8_01
  | c8_12 => exact check_c8_12
  | c9_01 => exact check_c9_01
  | c9_12 => exact check_c9_12
  | c10_01 => exact check_c10_01
  | c10_12 => exact check_c10_12
  | c11_01 => exact check_c11_01
  | c11_12 => exact check_c11_12
  | c12 => exact check_c12
  | c13 => exact check_c13
  | c14 => exact check_c14
  | c15 => exact check_c15
  | c16 => exact check_c16
  | c17 => exact check_c17
  | i_comm g => exact check_i_comm g
  | SS q r h => exact check_SS q r h
  | KK q r h => exact check_KK q r h
  | SK q r h => exact check_SK q r h
  | CS01_S2 => exact check_CS01_S2
  | CS12_S0 => exact check_CS12_S0
  | CS01_K2 => exact check_CS01_K2
  | CS12_K0 => exact check_CS12_K0

end Relations

/-- **Theorem 3.2, soundness.** -/
theorem soundness_rel {w v : FreeMonoid Gen} (h : RelEquiv w v) : eval w = eval v := by
  have : RelEquiv ≤ Con.ker eval :=
    Con.conGen_le.2 fun x y hxy => (Con.ker_rel eval).2 (eval_eq_of_check (check_of_checkV (checkV_of_checkB hxy.check)))
  exact (Con.ker_rel eval).1 (this h)

end CS3

namespace CS3.Proof

theorem soundness : CS3.Soundness := fun _ _ h => soundness_rel h

end CS3.Proof

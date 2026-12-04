import Proof.Completeness.Transversal
import Proof.MainLemma.Relations

/-!
# Proof/MainLemma/Good

The Schreier condition `Good x v`: `x · T(v) ∈ T(x v) · ι(Q n)`. It is closed under
products and inverses, it holds for the syllable of `v`, and so it can be checked one
generator at a time. This replaces the paper's diagrams `N' G ∼ G' N` (Lemma 3.7).
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

/-- The Schreier condition. -/
def Good (x : Q (n + 1)) (v : Fin (n + 1) → ℂ) : Prop :=
  ∃ y : Q n, x * T v = T (evalQ (n + 1) x *ᵥ v) * ι n y

lemma evalQ_mem_U {N : ℕ} (x : Q N) : evalQ N x ∈ U N := by
  obtain ⟨w, rfl⟩ := cls_surjective x; exact eval_mem_U w

lemma IsUnitVec.evalQ {N : ℕ} {v : Fin N → ℂ} (hv : IsUnitVec v) (x : Q N) :
    IsUnitVec (evalQ N x *ᵥ v) := hv.mulVec (evalQ_mem_U x)

lemma good_one (v : Fin (n + 1) → ℂ) : Good 1 v := ⟨1, by simp⟩

lemma good_mul {x y : Q (n + 1)} {v : Fin (n + 1) → ℂ} (hx : Good x (evalQ (n + 1) y *ᵥ v))
    (hy : Good y v) : Good (x * y) v := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hx
  refine ⟨b * a, ?_⟩
  rw [mul_assoc, ha, ← mul_assoc, hb, mul_assoc, ← map_mul (ι n), map_mul (evalQ (n + 1)),
    Matrix.mulVec_mulVec]

lemma evalQ_inv_mulVec (x : Q (n + 1)) (v : Fin (n + 1) → ℂ) :
    evalQ (n + 1) x⁻¹ *ᵥ (evalQ (n + 1) x *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

lemma evalQ_mulVec_inv (x : Q (n + 1)) (v : Fin (n + 1) → ℂ) :
    evalQ (n + 1) x *ᵥ (evalQ (n + 1) x⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]

lemma good_inv {x : Q (n + 1)} {v : Fin (n + 1) → ℂ} (h : Good x v) :
    Good x⁻¹ (evalQ (n + 1) x *ᵥ v) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a⁻¹, ?_⟩
  rw [evalQ_inv_mulVec, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul, ha]

lemma good_of_inv {x : Q (n + 1)} {v : Fin (n + 1) → ℂ}
    (h : Good x⁻¹ (evalQ (n + 1) x *ᵥ v)) : Good x v := by
  have := good_inv h
  rwa [inv_inv, evalQ_inv_mulVec] at this

lemma good_cancel {x y : Q (n + 1)} {v : Fin (n + 1) → ℂ} (h1 : Good (y * x) v)
    (h2 : Good y (evalQ (n + 1) x *ᵥ v)) : Good x v := by
  have h3 := good_inv h2
  rw [Matrix.mulVec_mulVec, ← map_mul] at h3
  have := good_mul h3 h1
  rwa [inv_mul_cancel_left] at this

lemma good_congr {x x' : Q (n + 1)} {v : Fin (n + 1) → ℂ} (h : x = x') (hx : Good x v) :
    Good x' v := h ▸ hx

lemma good_mul3 {x y z : Q (n + 1)} {v : Fin (n + 1) → ℂ}
    (hz : Good z v) (hy : Good y (evalQ (n + 1) z *ᵥ v))
    (hx : Good x (evalQ (n + 1) y *ᵥ (evalQ (n + 1) z *ᵥ v))) : Good (x * y * z) v :=
  good_mul (good_mul hx hy) hz


/-- The syllable of `v` satisfies the Schreier condition at `v`. -/
lemma good_normal {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) {s : Syl (n + 1)}
    (hs : syl v = some s) : Good (cls (FreeMonoid.ofList s.word)) v := by
  refine ⟨1, ?_⟩
  rw [T_of_syl hv hs, Syl.q_invWord, ← mul_assoc, mul_inv_cancel, one_mul, map_one, mul_one,
    evalQ_q, Syl.eval_word]

/-- The square: if `S` and `S'` are the syllables at `v` and `x₀ v`, and `S' x₀ = x S` in `Q`,
it suffices to check `x` at `S v`. -/
lemma good_square {x₀ x : Q (n + 1)} {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v)
    (hv' : IsUnitVec (evalQ (n + 1) x₀ *ᵥ v)) {s s' : Syl (n + 1)}
    (hs : syl v = some s) (hs' : syl (evalQ (n + 1) x₀ *ᵥ v) = some s')
    (hrel : cls (FreeMonoid.ofList s'.word) * x₀ = x * cls (FreeMonoid.ofList s.word))
    (hx : Good x (s.mat *ᵥ v)) : Good x₀ v := by
  refine good_cancel (y := cls (FreeMonoid.ofList s'.word)) ?_ (good_normal hv' hs')
  rw [hrel]
  refine good_mul ?_ (good_normal hv hs)
  rwa [evalQ_q, Syl.eval_word]

/-! ### Closure under the generated subgroup -/

/-- Unit vectors of measure `c`. -/
def Lev {n : ℕ} (c : ℕ ×ₗ ℕ) (u : Fin (n + 1) → ℂ) : Prop := IsUnitVec u ∧ μ u = c

lemma isUnitVec_gen_iff (g : Gen (n + 1)) (u : Fin (n + 1) → ℂ) :
    IsUnitVec (g.mat *ᵥ u) ↔ IsUnitVec u := by
  refine ⟨fun h => ?_, fun h => h.gen g⟩
  have := h.eval (FreeMonoid.ofList g.inv)
  rwa [Matrix.mulVec_mulVec, Gen.eval_inv_mul, Matrix.one_mulVec] at this

lemma lev_gen_i_iff (c : ℕ ×ₗ ℕ) (a : Fin (n + 1)) (u : Fin (n + 1) → ℂ) :
    Lev c u ↔ Lev c (evalQ (n + 1) (qi a) *ᵥ u) := by
  rw [evalQ_gq, Lev, Lev, isUnitVec_gen_iff, μ_gen_i]

lemma lev_gen_X_iff (c : ℕ ×ₗ ℕ) {a b : Fin (n + 1)} (h : a < b) (u : Fin (n + 1) → ℂ) :
    Lev c u ↔ Lev c (evalQ (n + 1) (qX a b h) *ᵥ u) := by
  rw [evalQ_gq, Lev, Lev, isUnitVec_gen_iff, μ_gen_X]

lemma good_closure (c : ℕ ×ₗ ℕ) (S : Set (Q (n + 1)))
    (hS : ∀ s ∈ S, ∀ u, (Lev c u → Good s u) ∧ (Lev c u ↔ Lev c (evalQ (n + 1) s *ᵥ u))) :
    ∀ x ∈ Subgroup.closure S, ∀ u,
      (Lev c u → Good x u) ∧ (Lev c u ↔ Lev c (evalQ (n + 1) x *ᵥ u)) := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact hS s hs
  | one => intro u; simp [good_one]
  | mul x y _ _ ihx ihy =>
    intro u
    refine ⟨fun hu => good_mul ((ihx _).1 ((ihy u).2.1 hu)) ((ihy u).1 hu), ?_⟩
    rw [(ihy u).2, (ihx _).2, map_mul, Matrix.mulVec_mulVec]
  | inv x _ ihx =>
    intro u
    have key : Lev c (evalQ (n + 1) x⁻¹ *ᵥ u) ↔ Lev c u := by
      have := (ihx (evalQ (n + 1) x⁻¹ *ᵥ u)).2
      rwa [evalQ_mulVec_inv] at this
    refine ⟨fun hu => ?_, key.symm⟩
    have := good_inv ((ihx _).1 (key.2 hu))
    rwa [evalQ_mulVec_inv] at this

/-- The phases. -/
def SI (n : ℕ) : Set (Q (n + 1)) := Set.range qi

/-- The phases and the `X`'s. -/
def SIX (n : ℕ) : Set (Q (n + 1)) := Set.range qi ∪ {x | ∃ a b h, x = qX a b h}

lemma qi_mem_SI (a : Fin (n + 1)) : qi a ∈ Subgroup.closure (SI n) :=
  Subgroup.subset_closure ⟨a, rfl⟩

lemma qi_mem_SIX (a : Fin (n + 1)) : qi a ∈ Subgroup.closure (SIX n) :=
  Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)

lemma qX_mem_SIX {a b : Fin (n + 1)} (h : a < b) : qX a b h ∈ Subgroup.closure (SIX n) :=
  Subgroup.subset_closure (Or.inr ⟨a, b, h, rfl⟩)

lemma SI_le_SIX : Subgroup.closure (SI n) ≤ Subgroup.closure (SIX n) :=
  Subgroup.closure_mono Set.subset_union_left

/-- Elements of `⟨i⟩` satisfy the Schreier condition on a level where all phases do. -/
lemma good_SI {c : ℕ ×ₗ ℕ} (h : ∀ u : Fin (n + 1) → ℂ, Lev c u → ∀ a, Good (qi a) u) {x : Q (n + 1)}
    (hx : x ∈ Subgroup.closure (SI n)) {u : Fin (n + 1) → ℂ} (hu : Lev c u) : Good x u :=
  (good_closure c (SI n) (by
    rintro s ⟨a, rfl⟩ u
    exact ⟨fun hu => h u hu a, lev_gen_i_iff c a u⟩) x hx u).1 hu

/-- Elements of `⟨i, X⟩` satisfy the Schreier condition on a level where all phases and
all `X` do. -/
lemma good_SIX {c : ℕ ×ₗ ℕ} (h : ∀ u : Fin (n + 1) → ℂ, Lev c u → (∀ a, Good (qi a) u) ∧
      ∀ a b (hab : a < b), Good (qX a b hab) u) {x : Q (n + 1)}
    (hx : x ∈ Subgroup.closure (SIX n)) {u : Fin (n + 1) → ℂ} (hu : Lev c u) : Good x u :=
  (good_closure c (SIX n) (by
    rintro s (⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩) u
    · exact ⟨fun hu => (h u hu).1 a, lev_gen_i_iff c a u⟩
    · exact ⟨fun hu => (h u hu).2 a b hab, lev_gen_X_iff c hab u⟩) x hx u).1 hu

lemma lev_SIX {c : ℕ ×ₗ ℕ} {x : Q (n + 1)} (hx : x ∈ Subgroup.closure (SIX n))
    (u : Fin (n + 1) → ℂ) : Lev c u ↔ Lev c (evalQ (n + 1) x *ᵥ u) := by
  induction hx using Subgroup.closure_induction generalizing u with
  | mem s hs =>
    rcases hs with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact lev_gen_i_iff c a u
    · exact lev_gen_X_iff c hab u
  | one => simp
  | mul x y _ _ ihx ihy => rw [ihy u, ihx, map_mul, Matrix.mulVec_mulVec]
  | inv x _ ihx =>
    have := ihx (evalQ (n + 1) x⁻¹ *ᵥ u)
    rw [evalQ_mulVec_inv] at this
    exact this.symm

end Gaussian

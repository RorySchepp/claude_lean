import Proof.MainLemma.Good

/-!
# Proof/MainLemma/Lower

The induction hypothesis of the Schreier step and what it gives. `B v` says that the
basic generators (all `i_[a]`, `K_[0,1]` and the `X_[α,α+1]`) satisfy the Schreier condition
at `v`. If `B` holds below measure `m`, then so does the condition for every `X`, for every
`K_[a,b]` whose two ends lie below `m`, and for `K_[0,1]` whenever its target lies below `m`
(retrograde edges). This corresponds to the paper's Lemma 3.4 (basic generators) and the
remark after it that the conversion to basic generators does not increase the level.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

/-- The basic generators satisfy the Schreier condition at `v`. -/
def B (v : Fin (n + 1) → ℂ) : Prop :=
  (∀ a, Good (qi a) v) ∧ (∀ h : (0 : Fin (n + 1)) < 1, Good (qK 0 1 h) v) ∧
    ∀ α β (h : α < β), β.val = α.val + 1 → Good (qX α β h) v

lemma fin_eq_one {b : Fin (n + 1)} (hb : b.val = 1) : b = 1 :=
  Fin.ext (by rw [hb, Fin.val_one', Nat.mod_eq_of_lt (by omega)])

lemma good_X_of {c : ℕ ×ₗ ℕ} (hB : ∀ u : Fin (n + 1) → ℂ, Lev c u → B u) :
    ∀ (a b : Fin (n + 1)) (h : a < b) u, Lev c u → Good (qX a b h) u := by
  intro a b h
  induction hd : b.val - a.val using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
  intro u hu
  by_cases hadj : b.val = a.val + 1
  · exact (hB u hu).2.2 a b h hadj
  have hab : a.val < b.val := h
  let a1 : Fin (n + 1) := ⟨a.val + 1, by omega⟩
  have h1 : a < a1 := by rw [Fin.lt_def]; simp [a1]
  have h2 : a1 < b := by rw [Fin.lt_def]; simp only [a1]; omega
  have hrel : qX a b h = qX a a1 h1 * qX a1 b h2 * qX a a1 h1 := by
    rw [mul_assoc, q_r11 h1 h2 h, ← mul_assoc, qX_mul_self, one_mul]
  rw [hrel]
  have hX1 : ∀ u, Lev c u → Good (qX a a1 h1) u := fun u hu => (hB u hu).2.2 a a1 h1 rfl
  refine good_mul3 (hX1 u hu) ?_ (hX1 _ ?_)
  · exact ih (b.val - a1.val) (by simp only [a1]; omega) a1 b h2 rfl _
      ((lev_gen_X_iff c h1 u).1 hu)
  · rw [← lev_gen_X_iff, ← lev_gen_X_iff]; exact hu

section IH

variable {m : ℕ ×ₗ ℕ} (IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u)
include IH

lemma B_lev_of_lt {c : ℕ ×ₗ ℕ} (hc : c < m) : ∀ u : Fin (n + 1) → ℂ, Lev c u → B u :=
  fun u hu => IH u hu.1 (hu.2 ▸ hc)

lemma good_SIX_of_lt {x : Q (n + 1)} (hx : x ∈ Subgroup.closure (SIX n))
    {u : Fin (n + 1) → ℂ} (hu : IsUnitVec u) (hlt : μ u < m) : Good x u :=
  good_SIX (c := μ u) (fun u' hu' => ⟨(B_lev_of_lt IH hlt u' hu').1,
    fun a b hab => good_X_of (B_lev_of_lt IH hlt) a b hab u' hu'⟩) hx ⟨hu, rfl⟩

lemma good_X_of_lt {a b : Fin (n + 1)} (h : a < b) {u : Fin (n + 1) → ℂ} (hu : IsUnitVec u)
    (hlt : μ u < m) : Good (qX a b h) u :=
  good_SIX_of_lt IH (qX_mem_SIX h) hu hlt

lemma good_K0b_of_lt {b : Fin (n + 1)} (h : 0 < b) {u : Fin (n + 1) → ℂ} (hu : IsUnitVec u)
    (hlt : μ u < m) (hlt' : μ (evalQ (n + 1) (qK 0 b h) *ᵥ u) < m) : Good (qK 0 b h) u := by
  by_cases hb1 : b.val = 1
  · obtain rfl := fin_eq_one hb1
    exact (IH u hu hlt).2.1 h
  have h01 : (0 : Fin (n + 1)) < 1 := by
    rw [Fin.lt_def, Fin.val_one', Nat.mod_eq_of_lt (by have := b.isLt; have : (0:ℕ) < b.val := h; omega)]
    simp
  have h1b : (1 : Fin (n + 1)) < b := by
    rw [Fin.lt_def, Fin.val_one', Nat.mod_eq_of_lt (by have := b.isLt; have : (0:ℕ) < b.val := h; omega)]
    have : (0:ℕ) < b.val := h; omega
  have hrel : qK 0 b h = qX 1 b h1b * qK 0 1 h01 * qX 1 b h1b := by
    rw [← q_r12' h01 h1b h, mul_assoc, qX_mul_self, mul_one]
  have hXu : μ (evalQ (n + 1) (qX 1 b h1b) *ᵥ u) = μ u := by rw [evalQ_gq, μ_gen_X]
  have hX := hu.evalQ (qX 1 b h1b)
  rw [hrel]
  refine good_mul3 (good_X_of_lt IH h1b hu hlt) ((IH _ hX (hXu ▸ hlt)).2.1 h01)
    (good_X_of_lt IH h1b ?_ ?_)
  · exact (hX.evalQ _)
  · have e : evalQ (n + 1) (qK 0 b h) *ᵥ u =
        evalQ (n + 1) (qX 1 b h1b) *ᵥ (evalQ (n + 1) (qK 0 1 h01) *ᵥ
          (evalQ (n + 1) (qX 1 b h1b) *ᵥ u)) := by
      rw [hrel, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [e, evalQ_gq (Gen.X _ _ _), μ_gen_X] at hlt'
    exact hlt'

lemma good_K_of_lt {a b : Fin (n + 1)} (h : a < b) {u : Fin (n + 1) → ℂ} (hu : IsUnitVec u)
    (hlt : μ u < m) (hlt' : μ (evalQ (n + 1) (qK a b h) *ᵥ u) < m) : Good (qK a b h) u := by
  by_cases ha : a.val = 0
  · obtain rfl : a = 0 := Fin.ext ha
    exact good_K0b_of_lt IH h hu hlt hlt'
  have h0a : (0 : Fin (n + 1)) < a := by rw [Fin.lt_def, Fin.val_zero]; omega
  have h0b : (0 : Fin (n + 1)) < b := h0a.trans h
  have hrel : qK a b h = qX 0 a h0a * qK 0 b h0b * qX 0 a h0a := by
    rw [← q_r12 h0a h h0b, mul_assoc, qX_mul_self, mul_one]
  have hXu : μ (evalQ (n + 1) (qX 0 a h0a) *ᵥ u) = μ u := by rw [evalQ_gq, μ_gen_X]
  have hX := hu.evalQ (qX 0 a h0a)
  have e : evalQ (n + 1) (qK a b h) *ᵥ u =
      evalQ (n + 1) (qX 0 a h0a) *ᵥ (evalQ (n + 1) (qK 0 b h0b) *ᵥ
        (evalQ (n + 1) (qX 0 a h0a) *ᵥ u)) := by
    rw [hrel, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [e, evalQ_gq (Gen.X _ _ _), μ_gen_X] at hlt'
  rw [hrel]
  refine good_mul3 (good_X_of_lt IH h0a hu hlt) (good_K0b_of_lt IH h0b hX (hXu ▸ hlt) ?_)
    (good_X_of_lt IH h0a ?_ hlt')
  · rwa [evalQ_gq (Gen.X _ _ _)]
  · exact hX.evalQ _

/-- `K⁷ = K i i` satisfies the Schreier condition when both ends lie below `m`. -/
lemma good_K7_of_lt {a b : Fin (n + 1)} (h : a < b) {u : Fin (n + 1) → ℂ} (hu : IsUnitVec u)
    (hlt : μ u < m) (hlt' : μ (evalQ (n + 1) (qK a b h ^ 7) *ᵥ u) < m) :
    Good (qK a b h ^ 7) u := by
  have e7 := qK7_eq h
  have hb := hu.evalQ (qi b)
  have hab := hb.evalQ (qi a)
  have hμ : μ (evalQ (n + 1) (qi a) *ᵥ (evalQ (n + 1) (qi b) *ᵥ u)) = μ u := by
    rw [evalQ_gq, μ_gen_i, evalQ_gq, μ_gen_i]
  rw [e7]
  refine good_mul3 ((IH u hu hlt).1 b) ((IH _ hb (by rwa [evalQ_gq, μ_gen_i])).1 a)
    (good_K_of_lt IH h hab (hμ ▸ hlt) ?_)
  rwa [e7, map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hlt'

/-- Retrograde `K_[0,1]`: the condition holds when the target lies below `m`. -/
lemma good_K01_retro (h : (0 : Fin (n + 1)) < 1) {u : Fin (n + 1) → ℂ} (hu : IsUnitVec u)
    (hlt : μ (evalQ (n + 1) (qK 0 1 h) *ᵥ u) < m) : Good (qK 0 1 h) u := by
  refine good_of_inv ?_
  rw [qK_inv, qK7_eq]
  set w := evalQ (n + 1) (qK 0 1 h) *ᵥ u
  have hw : IsUnitVec w := hu.evalQ _
  have h1 := hw.evalQ (qi 1)
  have h01 := h1.evalQ (qi 0)
  refine good_mul3 ((IH w hw hlt).1 1) ((IH _ h1 (by rwa [evalQ_gq, μ_gen_i])).1 0)
    ((IH _ h01 (by rwa [evalQ_gq, μ_gen_i, evalQ_gq, μ_gen_i])).2.1 h)

end IH

end Gaussian

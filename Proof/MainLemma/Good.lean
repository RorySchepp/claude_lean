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

/-- Retrograde edges: if `S' x₀ = 1` for the syllable `S'` of `x₀ v`, then `x₀` satisfies
the Schreier condition at `v`. -/
lemma good_retro_syl {x₀ : Q (n + 1)} {v : Fin (n + 1) → ℂ}
    (hv' : IsUnitVec (evalQ (n + 1) x₀ *ᵥ v)) {s' : Syl (n + 1)}
    (hs' : syl (evalQ (n + 1) x₀ *ᵥ v) = some s')
    (hrel : cls (FreeMonoid.ofList s'.word) * x₀ = 1) : Good x₀ v :=
  good_cancel (y := cls (FreeMonoid.ofList s'.word)) (hrel ▸ good_one v) (good_normal hv' hs')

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

/-!
## Lower levels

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

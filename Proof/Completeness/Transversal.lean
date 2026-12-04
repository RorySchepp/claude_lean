import Proof.Completeness.Vector

/-!
# Proof/Completeness/Transversal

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

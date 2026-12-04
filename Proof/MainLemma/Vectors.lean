import Proof.MainLemma.Lower
import Proof.MainLemma.Arith

/-!
# Proof/MainLemma/Vectors

How the generators act on vectors, and how this changes `lde`, the odd entries and the
syllable.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {N : ℕ}

/-! ### Actions of the generators -/

lemma evalQ_qi_apply (a : Fin N) (v : Fin N → ℂ) (x : Fin N) :
    (evalQ N (qi a) *ᵥ v) x = if x = a then I * v x else v x := by
  rw [evalQ_gq, Gen.mat, oneLevel_mulVec]

lemma evalQ_qi_pow_apply (a : Fin N) (e : ℕ) (v : Fin N → ℂ) (x : Fin N) :
    (evalQ N (qi a ^ e) *ᵥ v) x = if x = a then I ^ e * v x else v x := by
  rw [map_pow, evalQ_gq, Gen.mat, oneLevel_pow, oneLevel_mulVec]

lemma evalQ_qX_apply {a b : Fin N} (h : a < b) (v : Fin N → ℂ) (x : Fin N) :
    (evalQ N (qX a b h) *ᵥ v) x = v (Equiv.swap a b x) := by
  rw [evalQ_gq, Gen.mat, Xmat_twoLevel_mulVec (ne_of_lt h)]

lemma γ_inv : γ⁻¹ = (1 - I) / 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  simp only [γ]; ring_nf; rw [I_sq]; ring

lemma evalQ_qK_apply {a b : Fin N} (h : a < b) (v : Fin N → ℂ) (x : Fin N) :
    (evalQ N (qK a b h) *ᵥ v) x =
      if x = a then (v a + v b) / γ else if x = b then (v a - v b) / γ else v x := by
  obtain ⟨c00, c01, c10, c11⟩ := Kmat_apply'
  rw [evalQ_gq, Gen.mat, twoLevel_mulVec _ (ne_of_lt h), c00, c01, c10, c11]
  split_ifs <;> simp only [div_eq_mul_inv (_ + _), div_eq_mul_inv (_ - _), γ_inv] <;> ring

lemma evalQ_qK7_apply {a b : Fin N} (h : a < b) (v : Fin N → ℂ) (x : Fin N) :
    (evalQ N (qK a b h ^ 7) *ᵥ v) x =
      if x = a then γ / 2 * (v a + v b) else if x = b then γ / 2 * (v a - v b) else v x := by
  obtain ⟨c00, c01, c10, c11⟩ := IKmat_apply
  rw [map_pow, evalQ_gq, Gen.mat, twoLevel_pow _ (ne_of_lt h), Kmat_pow_seven,
    twoLevel_mulVec _ (ne_of_lt h), c00, c01, c10, c11]
  split_ifs <;> ring

lemma Syl.mat_apply (s : Syl N) (v : Fin N → ℂ) (x : Fin N) :
    (s.mat *ᵥ v) x = if x = s.j then γ / 2 * (v s.j + I ^ s.q * v s.l)
      else if x = s.l then γ / 2 * (v s.j - I ^ s.q * v s.l) else v x := by
  obtain ⟨c00, c01, c10, c11⟩ := IKmat_apply
  have hjl := ne_of_lt s.hjl
  rw [Syl.mat, rowOpMat, mulVec_mulVec', twoLevel_mulVec _ hjl, oneLevel_mulVec,
    oneLevel_mulVec, c00, c01, c10, c11]
  by_cases h1 : x = s.j
  · simp [h1, hjl]; ring
  · by_cases h2 : x = s.l
    · simp [h2, hjl, Ne.symm hjl]; ring
    · simp [h1, h2, oneLevel_mulVec]

lemma cls_word_eq (s : Syl N) :
    cls (FreeMonoid.ofList s.word) = qK s.j s.l s.hjl ^ 7 * qi s.l ^ s.q := by
  simp only [Syl.word, cls_ofList, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate]

/-! ### `lde` and odd entries -/

lemma lde_mem {v : Fin N → ℂ} {k : ℕ} (h : ∀ a, γ ^ k * v a ∈ ZI) (a : Fin N) :
    γ ^ lde v * v a ∈ ZI :=
  (Nat.sInf_mem (s := {k : ℕ | ∀ a, γ ^ k * v a ∈ ZI}) ⟨k, h⟩) a

/-- If `γᵏ u` is integral and has an odd entry, then `lde u = k`. -/
lemma lde_eq_of_odd {u : Fin N → ℂ} {k : ℕ} (h : ∀ a, γ ^ k * u a ∈ ZI) {b : Fin N}
    (hb : IsOdd (γ ^ k * u b)) : lde u = k := by
  refine le_antisymm (lde_le h) (not_lt.1 fun hlt => hb.2 ?_)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have := pow_γ_mul_mem (lde_mem h b) (show lde u ≤ lde u + k' by omega)
  rw [show γ ^ (lde u + k' + 1) * u b / γ = γ ^ (lde u + k') * u b by
    field_simp [γ_ne_zero]; ring]
  exact this

/-- Vectors related by a permutation of entries and phases. -/
def PhPerm (u v : Fin N → ℂ) (σ : Fin N ≃ Fin N) : Prop := ∀ a, ∃ e : ℕ, u a = I ^ e * v (σ a)

lemma PhPerm.mem_iff {u v : Fin N → ℂ} {σ : Fin N ≃ Fin N} (h : PhPerm u v σ) (k : ℕ) (a : Fin N) :
    γ ^ k * u a ∈ ZI ↔ γ ^ k * v (σ a) ∈ ZI := by
  obtain ⟨e, he⟩ := h a; rw [he, mul_left_comm, mem_ZI_I_pow_mul_iff]

lemma PhPerm.odd_iff {u v : Fin N → ℂ} {σ : Fin N ≃ Fin N} (h : PhPerm u v σ) (k : ℕ) (a : Fin N) :
    IsOdd (γ ^ k * u a) ↔ IsOdd (γ ^ k * v (σ a)) := by
  obtain ⟨e, he⟩ := h a; rw [he, mul_left_comm, isOdd_I_pow_mul_iff]

lemma PhPerm.lde_eq {u v : Fin N → ℂ} {σ : Fin N ≃ Fin N} (h : PhPerm u v σ) : lde u = lde v := by
  unfold lde
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h' a => by simpa using (h.mem_iff k (σ.symm a)).1 (h' (σ.symm a)),
    fun h' a => (h.mem_iff k a).2 (h' (σ a))⟩

lemma PhPerm.mem_oddIdx {u v : Fin N → ℂ} {σ : Fin N ≃ Fin N} (h : PhPerm u v σ) (a : Fin N) :
    a ∈ oddIdx u ↔ σ a ∈ oddIdx v := by
  rw [Gaussian.mem_oddIdx, Gaussian.mem_oddIdx, h.lde_eq, h.odd_iff]

lemma PhPerm.μ_eq {u v : Fin N → ℂ} {σ : Fin N ≃ Fin N} (h : PhPerm u v σ) : μ u = μ v :=
  μ_eq_of_equiv σ h.mem_iff h.odd_iff

lemma phPerm_qi (a : Fin N) (v : Fin N → ℂ) : PhPerm (evalQ N (qi a) *ᵥ v) v (Equiv.refl _) := by
  intro x; rw [evalQ_qi_apply]; split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

lemma phPerm_qi_pow (a : Fin N) (e : ℕ) (v : Fin N → ℂ) :
    PhPerm (evalQ N (qi a ^ e) *ᵥ v) v (Equiv.refl _) := by
  intro x; rw [evalQ_qi_pow_apply]; split_ifs
  · exact ⟨e, by simp⟩
  · exact ⟨0, by simp⟩

lemma phPerm_qX {a b : Fin N} (h : a < b) (v : Fin N → ℂ) :
    PhPerm (evalQ N (qX a b h) *ᵥ v) v (Equiv.swap a b) := by
  intro x; rw [evalQ_qX_apply]; exact ⟨0, by simp⟩

/-! ### Syllables -/

/-- `qOf` in terms of `Cong`. -/
lemma qOf_eq_zero_iff (v : Fin N → ℂ) (j l : Fin N) :
    qOf v j l = 0 ↔ Cong (γ ^ lde v * v j) (γ ^ lde v * v l) := by
  unfold qOf Cong; split_ifs with h <;> simp [h]

lemma qOf_eq_one_iff (v : Fin N → ℂ) (j l : Fin N) :
    qOf v j l = 1 ↔ ¬ Cong (γ ^ lde v * v j) (γ ^ lde v * v l) := by
  unfold qOf Cong; split_ifs with h <;> simp [h]

lemma qOf_le_one (v : Fin N → ℂ) (j l : Fin N) : qOf v j l = 0 ∨ qOf v j l = 1 := by
  unfold qOf; split_ifs <;> simp

lemma syl_unique {v : Fin N → ℂ} {s : Syl N} (hs : syl v = some s) {j l : Fin N} (hjl : j < l)
    (hj : j ∈ oddIdx v) (hl : l ∈ oddIdx v) (hmin : ∀ a ∈ oddIdx v, a < l → a = j) :
    s.j = j ∧ s.l = l := by
  have h0 := (syl_spec hs).1
  rw [syl_eq_some hjl h0 hj hl hmin] at hs
  obtain rfl := Option.some.inj hs
  exact ⟨rfl, rfl⟩

end Gaussian

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {N : ℕ}

/-- The syllable of a vector obtained by permuting entries and multiplying them by phases. -/
lemma syl_of_phPerm {u v : Fin N → ℂ} {σ : Fin N ≃ Fin N} (hP : PhPerm u v σ) (h0 : 0 < lde v)
    {j' l' : Fin N} (hjl' : j' < l') (hj' : σ j' ∈ oddIdx v) (hl' : σ l' ∈ oddIdx v)
    (hmin' : ∀ a, σ a ∈ oddIdx v → a < l' → a = j') :
    syl u = some ⟨j', l', hjl', qOf u j' l'⟩ :=
  syl_eq_some hjl' (hP.lde_eq ▸ h0) ((hP.mem_oddIdx j').2 hj') ((hP.mem_oddIdx l').2 hl')
    fun a ha hal => hmin' a ((hP.mem_oddIdx a).1 ha) hal

lemma SIX_mem_tac_helper : True := trivial

end Gaussian

import Proof.MainLemma.Hard
import Proof.MainLemma.Phase

/-!
# Proof/MainLemma/XStep

The Schreier step for `X_[α,α+1]` at a unit vector with `lde v > 0`, assuming the step below
the measure of `v` (case 3 of the appendix, subcase `k > 0`). In all cases but one, `X` maps
the syllable of `v` to the syllable of `X v` up to a relation in `⟨i, X⟩`; the remaining case
(`ℓ = α` with entry `α + 1` odd) is handled with relation 17 as in the paper.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

lemma qOf_X {N : ℕ} {α β : Fin N} (h : α < β) (v : Fin N → ℂ) (a b : Fin N) :
    qOf (evalQ N (qX α β h) *ᵥ v) a b = qOf v (Equiv.swap α β a) (Equiv.swap α β b) := by
  unfold qOf; rw [(phPerm_qX h v).lde_eq, evalQ_qX_apply, evalQ_qX_apply]

lemma qOf_comm {N : ℕ} (v : Fin N → ℂ) (a b : Fin N) : qOf v a b = qOf v b a := by
  unfold qOf
  rw [show γ ^ lde v * v b - γ ^ lde v * v a = -(γ ^ lde v * v a - γ ^ lde v * v b) by ring,
    neg_div, neg_mem_iff]

/-- The commuting square for `X` with `x = X`. -/
lemma good_X_square {m : ℕ ×ₗ ℕ} (IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u)
    {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (hm : μ v = m) {α β : Fin (n + 1)} (h : α < β)
    {s s' : Syl (n + 1)} (hs : syl v = some s)
    (hs' : syl (evalQ (n + 1) (qX α β h) *ᵥ v) = some s')
    (hrel : cls (FreeMonoid.ofList s'.word) * qX α β h = qX α β h * cls (FreeMonoid.ofList s.word)) :
    Good (qX α β h) v :=
  good_square hv (hv.evalQ _) hs hs' hrel
    (good_X_of_lt IH h (hv.mulVec s.mat_mem_U) (hm ▸ μ_syl_lt hv hs))

lemma evalQ_D_apply (a b c d : Fin (n + 1)) (e1 e2 e3 e4 : ℕ) (v : Fin (n + 1) → ℂ)
    (x : Fin (n + 1)) :
    (evalQ (n + 1) (qi a ^ e1 * qi b ^ e2 * qi c ^ e3 * qi d ^ e4) *ᵥ v) x =
      I ^ ((if x = a then e1 else 0) + (if x = b then e2 else 0) + (if x = c then e3 else 0) +
        (if x = d then e4 else 0)) * v x := by
  simp only [map_mul, ← Matrix.mulVec_mulVec, evalQ_qi_pow_apply, pow_add]
  split_ifs <;> ring

lemma lde_eq_of_μ_eq {u v : Fin (n + 1) → ℂ} (h : μ u = μ v) : lde u = lde v := by
  have := congrArg (fun p => (ofLex p).1) h
  simpa [μ] using this

/-- The hard case. -/
lemma good_X_hard {m : ℕ ×ₗ ℕ} (IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u)
    {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (hm : μ v = m) (h0 : 0 < lde v)
    {j α β l : Fin (n + 1)} (hjα : j < α) (h : α < β) (hβl : β < l)
    (hs : syl v = some ⟨j, α, hjα, qOf v j α⟩) (hβ : β ∈ oddIdx v) (hl : l ∈ oddIdx v) :
    Good (qX α β h) v := by
  obtain ⟨-, hj, hα, hmin, -⟩ := syl_spec hs
  simp only at hj hα hmin
  have hjβ := hjα.trans h
  have hαl := h.trans hβl
  have hjl := hjβ.trans hβl
  have d1 := ne_of_lt hjα; have d2 := ne_of_lt hjβ; have d3 := ne_of_lt hjl
  have d4 := ne_of_lt h; have d5 := ne_of_lt hαl; have d6 := ne_of_lt hβl
  set k := lde v with hk
  obtain ⟨ej, hej⟩ := exists_I_pow_mul_cong_one (mem_oddIdx.1 hj)
  obtain ⟨eα, heα⟩ := exists_I_pow_mul_cong_one (mem_oddIdx.1 hα)
  obtain ⟨eβ, heβ⟩ := exists_I_pow_mul_cong_one (mem_oddIdx.1 hβ)
  obtain ⟨el, hel⟩ := exists_I_pow_mul_cong_one (mem_oddIdx.1 hl)
  set D := qi j ^ ej * qi α ^ eα * qi β ^ eβ * qi l ^ el with hD
  set D' := qi j ^ ej * qi α ^ eβ * qi β ^ eα * qi l ^ el with hD'
  have hXD : qX α β h * D = D' * qX α β h := by
    have s1 : SemiconjBy (qX α β h) (qi j ^ ej) (qi j ^ ej) := by
      have := conjX_i_pow h j ej; rwa [Equiv.swap_apply_of_ne_of_ne d1 d2] at this
    have s2 : SemiconjBy (qX α β h) (qi α ^ eα) (qi β ^ eα) := by
      have := conjX_i_pow h α eα; rwa [Equiv.swap_apply_left] at this
    have s3 : SemiconjBy (qX α β h) (qi β ^ eβ) (qi α ^ eβ) := by
      have := conjX_i_pow h β eβ; rwa [Equiv.swap_apply_right] at this
    have s4 : SemiconjBy (qX α β h) (qi l ^ el) (qi l ^ el) := by
      have := conjX_i_pow h l el; rwa [Equiv.swap_apply_of_ne_of_ne (Ne.symm d5) (Ne.symm d6)] at this
    have := ((s1.mul_right s2).mul_right s3).mul_right s4
    rw [hD, hD', this.eq]
    simp only [mul_assoc, ((comm_ii α β).pow_pow eβ eα).eq]
  -- the vector `v' = D v`
  set v' := evalQ (n + 1) D *ᵥ v with hv'_def
  have hv' : IsUnitVec v' := hv.evalQ _
  have hP : PhPerm v' v (Equiv.refl _) := fun x => ⟨_, by rw [hv'_def, evalQ_D_apply]; rfl⟩
  have hlde' : lde v' = k := hP.lde_eq
  have hm' : μ v' = m := hP.μ_eq.trans hm
  have v'j : v' j = I ^ ej * v j := by rw [hv'_def, evalQ_D_apply]; simp [d1, d2, d3]
  have v'α : v' α = I ^ eα * v α := by
    rw [hv'_def, evalQ_D_apply]; simp [Ne.symm d1, d4, d5]
  have v'β : v' β = I ^ eβ * v β := by
    rw [hv'_def, evalQ_D_apply]; simp [Ne.symm d2, Ne.symm d4, d6]
  have v'l : v' l = I ^ el * v l := by
    rw [hv'_def, evalQ_D_apply]; simp [Ne.symm d3, Ne.symm d5, Ne.symm d6]
  have hc' : ∀ x, x = j ∨ x = α ∨ x = β ∨ x = l → (γ ^ lde v' * v' x - 1) / γ ^ 3 ∈ ZI := by
    intro x hx
    rw [hlde']
    rcases hx with e | e | e | e <;> rw [e]
    · rw [v'j, mul_left_comm]; exact hej
    · rw [v'α, mul_left_comm]; exact heα
    · rw [v'β, mul_left_comm]; exact heβ
    · rw [v'l, mul_left_comm]; exact hel
  have hodd' : ∀ x, x ∈ oddIdx v' ↔ x ∈ oddIdx v := fun x => hP.mem_oddIdx x
  have hs' : syl v' = some ⟨j, α, hjα, 0⟩ := by
    have := syl_of_phPerm hP h0 hjα hj hα hmin
    rw [this, show qOf v' j α = 0 from (qOf_eq_zero_iff _ _ _).2
      (cong_of_cong_one (hc' j (Or.inl rfl)) (hc' α (Or.inr (Or.inl rfl))))]
  -- the vector `u' = X v'`
  set u' := evalQ (n + 1) (qX α β h) *ᵥ v' with hu'_def
  have hu' : IsUnitVec u' := hv'.evalQ _
  have hPu := phPerm_qX h v'
  have hmu' : μ u' = m := hPu.μ_eq.trans hm'
  have hcu : ∀ x, x = j ∨ x = α ∨ x = β ∨ x = l → (γ ^ lde u' * u' x - 1) / γ ^ 3 ∈ ZI := by
    intro x hx
    rw [hPu.lde_eq, hu'_def, evalQ_qX_apply]
    refine hc' _ ?_
    rcases hx with e | e | e | e <;> rw [e]
    · left; exact Equiv.swap_apply_of_ne_of_ne d1 d2
    · right; right; left; exact Equiv.swap_apply_left _ _
    · right; left; exact Equiv.swap_apply_right _ _
    · right; right; right; exact Equiv.swap_apply_of_ne_of_ne (Ne.symm d5) (Ne.symm d6)
  have hsu : syl u' = some ⟨j, α, hjα, 0⟩ := by
    have := syl_of_phPerm hPu (hlde' ▸ h0) hjα
      (by rw [Equiv.swap_apply_of_ne_of_ne d1 d2, hodd']; exact hj)
      (by rw [Equiv.swap_apply_left, hodd']; exact hβ)
      (by
        intro a ha hal
        have haα : a ≠ α := ne_of_lt hal
        have haβ : a ≠ β := ne_of_lt (hal.trans h)
        rw [Equiv.swap_apply_of_ne_of_ne haα haβ, hodd'] at ha
        exact hmin a ha hal)
    rw [this, show qOf u' j α = 0 from (qOf_eq_zero_iff _ _ _).2
      (cong_of_cong_one (hcu j (Or.inl rfl)) (hcu α (Or.inr (Or.inl rfl))))]
  -- `X` at `v'`, through `W`
  have gW := good_W IH hv' hm' hjα h hβl hs' hc'
  have gW' := good_W IH hu' hmu' hjα h hβl hsu hcu
  have hcomm : qX α β h * Wq hjα h hβl = Wq hjα h hβl * qX α β h := W_comm hjα h hβl
  have gX' : Good (qX α β h) v' := by
    refine good_congr (x := (Wq hjα h hβl)⁻¹ * qX α β h * Wq hjα h hβl)
      (by rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul])
      (good_mul3 gW.1 (good_X_of_lt IH h (hv'.evalQ _) gW.2) ?_)
    have := good_inv gW'.1
    rwa [hu'_def, Matrix.mulVec_mulVec, ← map_mul, ← hcomm, map_mul, ← Matrix.mulVec_mulVec]
      at this
  -- conjugating by the phases
  have hph : ∀ u : Fin (n + 1) → ℂ, Lev m u → ∀ a, Good (qi a) u := fun u hu a =>
    good_phase IH hu.1 hu.2 (by rw [lde_eq_of_μ_eq (hu.2.trans hm.symm)]; exact h0) a
  have hDS : D ∈ Subgroup.closure (SI n) := by
    rw [hD]; apply_rules [Subgroup.mul_mem, Subgroup.pow_mem, qi_mem_SI]
  have hDS' : D' ∈ Subgroup.closure (SI n) := by
    rw [hD']; apply_rules [Subgroup.mul_mem, Subgroup.pow_mem, qi_mem_SI]
  have hXv : Lev m (evalQ (n + 1) (qX α β h) *ᵥ v) :=
    ⟨hv.evalQ _, by rw [evalQ_gq, μ_gen_X, hm]⟩
  refine good_congr (x := D'⁻¹ * qX α β h * D)
    (by rw [mul_assoc, hXD, ← mul_assoc, inv_mul_cancel, one_mul])
    (good_mul3 (good_SI hph hDS ⟨hv, hm⟩) gX' ?_)
  have := good_inv (good_SI hph hDS' hXv)
  rwa [Matrix.mulVec_mulVec, ← map_mul, ← hXD, map_mul, ← Matrix.mulVec_mulVec] at this

theorem good_Xadj {m : ℕ ×ₗ ℕ} (IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u)
    {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (hm : μ v = m) (h0 : 0 < lde v)
    {α β : Fin (n + 1)} (h : α < β) (hab : β.val = α.val + 1) : Good (qX α β h) v := by
  obtain ⟨⟨j, l, hjl, q⟩, hs⟩ := syl_isSome hv h0
  obtain ⟨-, hj, hl, hmin, hq⟩ := syl_spec hs
  simp only at hj hl hmin hq
  have hP := phPerm_qX h v
  have hadj : ∀ x : Fin (n + 1), α < x → β ≤ x := fun x hx => by
    rw [Fin.lt_def] at hx; rw [Fin.le_def]; omega
  have hadj' : ∀ x : Fin (n + 1), x < β → x ≤ α := fun x hx => by
    rw [Fin.lt_def] at hx; rw [Fin.le_def]; omega
  have hαβ : α ≠ β := ne_of_lt h
  by_cases hαj : α = j
  · subst hαj
    by_cases hβl : β = l
    · -- `(j, ℓ) = (α, β)`: the same syllable at `X v`
      subst hβl
      have hs' := syl_of_phPerm hP h0 h
        (by rw [Equiv.swap_apply_left]; exact hl) (by rw [Equiv.swap_apply_right]; exact hj)
        (by
          intro a ha hal
          by_contra haα
          have haβ : a ≠ β := ne_of_lt hal
          rw [Equiv.swap_apply_of_ne_of_ne haα haβ] at ha
          exact haα (hmin a ha hal))
      have hq' : qOf (evalQ (n + 1) (qX α β h) *ᵥ v) α β = q := by
        rw [qOf_X, Equiv.swap_apply_left, Equiv.swap_apply_right, qOf_comm, hq]
      rw [hq'] at hs'
      have hSv := hv.mulVec (Syl.mat_mem_U ⟨α, β, hjl, q⟩)
      have hlt := hm ▸ μ_syl_lt hv hs
      rcases qOf_le_one v α β with hq0 | hq1
      · rw [← hq] at hq0; subst hq0
        refine good_square hv (hv.evalQ _) hs hs' ?_
          (good_SIX_of_lt IH (x := qi β ^ 2) (by six_mem) hSv hlt)
        simp only [cls_word_eq]
        simp only [pow_zero, mul_one]
        exact qK7_X h
      · rw [← hq] at hq1; subst hq1
        refine good_square hv (hv.evalQ _) hs hs' ?_
          (good_SIX_of_lt IH (x := qi β ^ 2 * qi α * qi β * qX α β h) (by six_mem) hSv hlt)
        simp only [cls_word_eq]
        simp only [pow_one]
        exact qK7_i_X h
    · -- `j = α`, `β < ℓ`
      have hβl' : β < l := lt_of_le_of_ne (hadj l hjl) hβl
      have hβo : β ∉ oddIdx v := fun ho => hαβ (hmin β ho hβl').symm
      have hlα : l ≠ α := ne_of_gt hjl
      have hlβ : l ≠ β := Ne.symm hβl
      have hs' := syl_of_phPerm hP h0 hβl'
        (by rw [Equiv.swap_apply_right]; exact hj)
        (by rw [Equiv.swap_apply_of_ne_of_ne hlα hlβ]; exact hl)
        (by
          intro a ha hal
          rcases eq_or_ne a α with rfl | haα
          · rw [Equiv.swap_apply_left] at ha; exact absurd ha hβo
          rcases eq_or_ne a β with rfl | haβ
          · rfl
          rw [Equiv.swap_apply_of_ne_of_ne haα haβ] at ha
          exact absurd (hmin a ha hal) haα)
      have hq' : qOf (evalQ (n + 1) (qX α β h) *ᵥ v) β l = q := by
        rw [qOf_X, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hlα hlβ, hq]
      rw [hq'] at hs'
      refine good_X_square IH hv hm h hs hs' ?_
      simp only [cls_word_eq]
      have c1 := SemiconjBy.pow_right (conjX_K_αb h hβl') 7
      have c2 : SemiconjBy (qX α β h) (qi l ^ q) (qi l ^ q) :=
        ((comm_iX h hlα hlβ).symm.pow_right q)
      exact ((c1.mul_right c2).eq).symm
  by_cases hβj : β = j
  · -- `j = β`
    subst hβj
    have hαo : α ∉ oddIdx v := fun ho => hαβ (hmin α ho (h.trans hjl))
    have hlα : l ≠ α := ne_of_gt (h.trans hjl)
    have hlβ : l ≠ β := ne_of_gt hjl
    have hs' := syl_of_phPerm hP h0 (h.trans hjl)
      (by rw [Equiv.swap_apply_left]; exact hj)
      (by rw [Equiv.swap_apply_of_ne_of_ne hlα hlβ]; exact hl)
      (by
        intro a ha hal
        rcases eq_or_ne a α with rfl | haα
        · rfl
        rcases eq_or_ne a β with rfl | haβ
        · rw [Equiv.swap_apply_right] at ha; exact absurd ha hαo
        rw [Equiv.swap_apply_of_ne_of_ne haα haβ] at ha
        exact absurd (hmin a ha hal) haβ)
    have hq' : qOf (evalQ (n + 1) (qX α β h) *ᵥ v) α l = q := by
      rw [qOf_X, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hlα hlβ, hq]
    rw [hq'] at hs'
    refine good_X_square IH hv hm h hs hs' ?_
    simp only [cls_word_eq]
    have c1 := SemiconjBy.pow_right (conjX_K_βb h hjl) 7
    have c2 : SemiconjBy (qX α β h) (qi l ^ q) (qi l ^ q) :=
      ((comm_iX h hlα hlβ).symm.pow_right q)
    exact ((c1.mul_right c2).eq).symm
  by_cases hαl : α = l
  · subst hαl
    have hjα : j < α := hjl
    have hjα' : j ≠ α := ne_of_lt hjl
    have hjβ' : j ≠ β := ne_of_lt (hjl.trans h)
    by_cases hβo : β ∈ oddIdx v
    · -- the hard case
      have hev := even_card_odd hv.mem_Di hv.normSq_sum h0
      obtain ⟨l', hl', hl'j, hl'α, hl'β⟩ : ∃ x ∈ oddIdx v, x ≠ j ∧ x ≠ α ∧ x ≠ β := by
        by_contra hno
        push Not at hno
        have hsub : oddIdx v = {j, α, β} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases e1 : x = j
            · exact Or.inl e1
            by_cases e2 : x = α
            · exact Or.inr (Or.inl e2)
            exact Or.inr (Or.inr (hno x hx e1 e2))
          · rintro (rfl | rfl | rfl)
            · exact hj
            · exact hl
            · exact hβo
        have hcard : (oddIdx v).card = 3 := by
          rw [hsub, Finset.card_insert_of_notMem (by simp [hjα', hjβ']),
            Finset.card_pair hαβ]
        obtain ⟨r, hr⟩ := hev
        have : (oddIdx v).card = r + r := hr
        omega
      have hβl' : β < l' := by
        rcases lt_or_gt_of_ne hl'β with hlt | hgt
        · exact absurd (hmin l' hl' (lt_of_le_of_ne (hadj' l' hlt) hl'α)) hl'j
        · exact hgt
      have hs2 : syl v = some ⟨j, α, hjα, qOf v j α⟩ := by rw [hs, hq]
      exact good_X_hard IH hv hm h0 hjα h hβl' hs2 hβo hl'
    · -- `ℓ = α`, entry `β` even
      have hs' := syl_of_phPerm hP h0 (hjα.trans h)
        (by rw [Equiv.swap_apply_of_ne_of_ne hjα' hjβ']; exact hj)
        (by rw [Equiv.swap_apply_right]; exact hl)
        (by
          intro a ha hal
          rcases eq_or_ne a α with rfl | haα
          · rw [Equiv.swap_apply_left] at ha; exact absurd ha hβo
          have haβ : a ≠ β := ne_of_lt hal
          rw [Equiv.swap_apply_of_ne_of_ne haα haβ] at ha
          exact hmin a ha (lt_of_le_of_ne (hadj' a hal) haα))
      have hq' : qOf (evalQ (n + 1) (qX α β h) *ᵥ v) j β = q := by
        rw [qOf_X, Equiv.swap_apply_of_ne_of_ne hjα' hjβ', Equiv.swap_apply_right, hq]
      rw [hq'] at hs'
      refine good_X_square IH hv hm h hs hs' ?_
      simp only [cls_word_eq]
      have c1 := SemiconjBy.pow_right (conjX_K_aα h hjα) 7
      have c2 : SemiconjBy (qX α β h) (qi α ^ q) (qi β ^ q) := by
        have := conjX_i_pow h α q; rwa [Equiv.swap_apply_left] at this
      exact ((c1.mul_right c2).eq).symm
  by_cases hβl : β = l
  · -- `ℓ = β`, `j < α`
    subst hβl
    have hjα : j < α := lt_of_le_of_ne (hadj' j hjl) (Ne.symm hαj)
    have hαo : α ∉ oddIdx v := fun ho => hαj (hmin α ho h)
    have hjα' : j ≠ α := ne_of_lt hjα
    have hjβ' : j ≠ β := ne_of_lt hjl
    have hs' := syl_of_phPerm hP h0 hjα
      (by rw [Equiv.swap_apply_of_ne_of_ne hjα' hjβ']; exact hj)
      (by rw [Equiv.swap_apply_left]; exact hl)
      (by
        intro a ha hal
        have haα : a ≠ α := ne_of_lt hal
        have haβ : a ≠ β := ne_of_lt (hal.trans h)
        rw [Equiv.swap_apply_of_ne_of_ne haα haβ] at ha
        exact hmin a ha (hal.trans h))
    have hq' : qOf (evalQ (n + 1) (qX α β h) *ᵥ v) j α = q := by
      rw [qOf_X, Equiv.swap_apply_of_ne_of_ne hjα' hjβ', Equiv.swap_apply_left, hq]
    rw [hq'] at hs'
    refine good_X_square IH hv hm h hs hs' ?_
    simp only [cls_word_eq]
    have c1 := SemiconjBy.pow_right (conjX_K_aβ h hjα) 7
    have c2 : SemiconjBy (qX α β h) (qi β ^ q) (qi α ^ q) := by
      have := conjX_i_pow h β q; rwa [Equiv.swap_apply_right] at this
    exact ((c1.mul_right c2).eq).symm
  · -- disjoint
    have hjα' : j ≠ α := Ne.symm hαj
    have hjβ' : j ≠ β := Ne.symm hβj
    have hlα : l ≠ α := Ne.symm hαl
    have hlβ : l ≠ β := Ne.symm hβl
    have hs' := syl_of_phPerm hP h0 hjl
      (by rw [Equiv.swap_apply_of_ne_of_ne hjα' hjβ']; exact hj)
      (by rw [Equiv.swap_apply_of_ne_of_ne hlα hlβ]; exact hl)
      (by
        intro a ha hal
        rcases eq_or_ne a α with rfl | haα
        · rw [Equiv.swap_apply_left] at ha
          rcases lt_or_gt_of_ne hlβ with hlt | hgt
          · exact absurd (hadj l hal) (not_le.2 hlt)
          · exact absurd (hmin β ha hgt).symm hjβ'
        rcases eq_or_ne a β with rfl | haβ
        · rw [Equiv.swap_apply_right] at ha
          exact absurd (hmin α ha (h.trans hal)).symm hjα'
        rw [Equiv.swap_apply_of_ne_of_ne haα haβ] at ha
        exact hmin a ha hal)
    have hq' : qOf (evalQ (n + 1) (qX α β h) *ᵥ v) j l = q := by
      rw [qOf_X, Equiv.swap_apply_of_ne_of_ne hjα' hjβ', Equiv.swap_apply_of_ne_of_ne hlα hlβ, hq]
    rw [hq'] at hs'
    refine good_X_square IH hv hm h hs hs' ?_
    simp only [cls_word_eq]
    have c1 : SemiconjBy (qX α β h) (qK j l hjl ^ 7) (qK j l hjl ^ 7) :=
      (comm_XK h hjl hjα'.symm hlα.symm hjβ'.symm hlβ.symm).pow_right 7
    have c2 : SemiconjBy (qX α β h) (qi l ^ q) (qi l ^ q) :=
      ((comm_iX h hlα hlβ).symm.pow_right q)
    exact ((c1.mul_right c2).eq).symm

end Gaussian

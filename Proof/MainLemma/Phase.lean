import Proof.MainLemma.Vectors

/-!
# Proof/MainLemma/Phase

The Schreier step for the phases `i_[a]` at a unit vector with `lde v > 0`, assuming the
step below the measure of `v`. This generalizes case 1 of the appendix (`G = i_[0]`) to all
`i_[a]`.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

macro "six_mem" : tactic => `(tactic| apply_rules [Subgroup.mul_mem, Subgroup.pow_mem,
  qi_mem_SIX, qX_mem_SIX, Subgroup.one_mem])

theorem good_phase {m : ℕ ×ₗ ℕ} (IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u)
    {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (hm : μ v = m) (h0 : 0 < lde v) (a : Fin (n + 1)) :
    Good (qi a) v := by
  obtain ⟨s, hs⟩ := syl_isSome hv h0
  obtain ⟨-, hj, hl, hmin, hq⟩ := syl_spec hs
  set u := evalQ (n + 1) (qi a) *ᵥ v with hu_def
  have hP := phPerm_qi a v
  have hu : IsUnitVec u := hv.evalQ _
  have hs' := syl_of_phPerm hP h0 s.hjl hj hl hmin
  have hlt : μ (s.mat *ᵥ v) < m := hm ▸ μ_syl_lt hv hs
  have hSv : IsUnitVec (s.mat *ᵥ v) := hv.mulVec s.mat_mem_U
  have hw : ∀ x, γ ^ lde u * u x = if x = a then I * (γ ^ lde v * v x) else γ ^ lde v * v x := by
    intro x; rw [hP.lde_eq, hu_def, evalQ_qi_apply]; split_ifs <;> ring
  have hoj := mem_oddIdx.1 hj
  have hol := mem_oddIdx.1 hl
  have hjl := ne_of_lt s.hjl
  refine good_square hv hu hs hs' ?_ ?_ (x := if a = s.j then
      (if s.q = 0 then qi s.j * qi s.l else qi s.j * qi s.l * qX s.j s.l s.hjl)
    else if a = s.l then (if s.q = 0 then qX s.j s.l s.hjl else 1) else qi a)
  · -- the relation
    simp only [cls_word_eq]
    by_cases haj : a = s.j
    · subst haj
      simp only [↓reduceIte]
      rcases qOf_le_one v s.j s.l with hq0 | hq1
      · have hq' : qOf u s.j s.l = 1 := by
          rw [qOf_eq_one_iff, hw, hw, ite_eq_left rfl, ite_eq_right (Ne.symm hjl), cong_I_left_iff hoj hol,
            ← qOf_eq_zero_iff]
          simp [hq0]
        rw [hq, hq0, hq', ite_eq_left rfl, pow_one, pow_zero, mul_one, mul_assoc,
          (comm_ii s.l s.j).eq, ((comm_K_ii s.hjl).pow_left 7).eq]
      · have hq' : qOf u s.j s.l = 0 := by
          rw [qOf_eq_zero_iff, hw, hw, ite_eq_left rfl, ite_eq_right (Ne.symm hjl), cong_I_left_iff hoj hol,
            ← qOf_eq_one_iff]
          simp [hq1]
        rw [hq, hq1, hq', ite_eq_right one_ne_zero, pow_zero, mul_one, pow_one]
        exact qK7_i_j s.hjl
    by_cases hal : a = s.l
    · subst hal
      simp only [haj, ↓reduceIte]
      rcases qOf_le_one v s.j s.l with hq0 | hq1
      · have hq' : qOf u s.j s.l = 1 := by
          rw [qOf_eq_one_iff, hw, hw, ite_eq_left rfl, ite_eq_right hjl, cong_I_right_iff hoj hol,
            ← qOf_eq_zero_iff]
          simp [hq0]
        rw [hq, hq0, hq', ite_eq_left rfl, pow_one, pow_zero, mul_one, mul_assoc, ← sq]
        exact qK7_i2 s.hjl
      · have hq' : qOf u s.j s.l = 0 := by
          rw [qOf_eq_zero_iff, hw, hw, ite_eq_left rfl, ite_eq_right hjl, cong_I_right_iff hoj hol,
            ← qOf_eq_one_iff]
          simp [hq1]
        rw [hq, hq1, hq', ite_eq_right one_ne_zero, pow_zero, mul_one, pow_one, one_mul]
    · simp only [haj, hal, ↓reduceIte]
      have hq' : qOf u s.j s.l = s.q := by
        rw [hq]; unfold qOf; rw [hw, hw, ite_eq_right (Ne.symm haj), ite_eq_right (Ne.symm hal)]
      rw [hq', mul_assoc, ← ((comm_ii a s.l).pow_right s.q).eq, ← mul_assoc,
        ← ((comm_iK s.hjl haj hal).pow_right 7).eq, mul_assoc]
  · -- the lower-level condition
    split_ifs
    · exact good_SIX_of_lt IH (by six_mem) hSv hlt
    · exact good_SIX_of_lt IH (by six_mem) hSv hlt
    · exact good_SIX_of_lt IH (by six_mem) hSv hlt
    · exact good_one _
    · exact (IH _ hSv hlt).1 a

end Gaussian

import Proof.MainLemma.Phase
import Proof.MainLemma.Base

/-!
# Proof/MainLemma/KStep

The Schreier step for `K_[0,1]` at a unit vector with `lde v > 0`, assuming the step below
the measure of `v`. This is case 2 of the appendix (subcase `k > 0`).
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

lemma I_cube_mul_γ_half : I ^ 3 * (γ / 2) = γ⁻¹ := by
  rw [γ_inv, γ, I_pow_three]; ring_nf; rw [I_sq]; ring

theorem good_K01 {m : ℕ ×ₗ ℕ} (IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u)
    {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (hm : μ v = m) (h0 : 0 < lde v)
    (h : (0 : Fin (n + 1)) < 1) : Good (qK 0 1 h) v := by
  obtain ⟨⟨j, l, hjl, q⟩, hs⟩ := syl_isSome hv h0
  obtain ⟨-, hj, hl, hmin, hq⟩ := syl_spec hs
  simp only at hj hl hmin hq
  set k := lde v with hk
  set w : Fin (n + 1) → ℂ := fun x => γ ^ k * v x with hw_def
  set u := evalQ (n + 1) (qK 0 1 h) *ᵥ v with hu_def
  have hu : IsUnitVec u := hv.evalQ _
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd h (by decide)
  have h1v : (1 : Fin (n + 1)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h10 : (1 : Fin (n + 1)) ≠ 0 := ne_of_gt h
  have hlt1 : ∀ a : Fin (n + 1), a < 1 → a = 0 := fun a ha => by
    rw [Fin.lt_def, h1v] at ha; exact Fin.ext (by simp; omega)
  have huk : ∀ x, γ ^ k * u x =
      if x = 0 then (w 0 + w 1) / γ else if x = 1 then (w 0 - w 1) / γ else w x := by
    intro x; simp only [hu_def, hw_def, evalQ_qK_apply]; split_ifs <;> ring
  have huk1 : ∀ x, γ ^ (k + 1) * u x =
      if x = 0 then w 0 + w 1 else if x = 1 then w 0 - w 1 else γ * w x := by
    intro x; simp only [hu_def, hw_def, evalQ_qK_apply]
    split_ifs <;> field_simp [γ_ne_zero] <;> ring
  have hwZ : ∀ x, w x ∈ ZI := lde_spec hv.mem_Di
  have hSv := hv.mulVec (Syl.mat_mem_U ⟨j, l, hjl, q⟩)
  have hlt := hm ▸ μ_syl_lt hv hs
  have hodd : ∀ x, x ∈ oddIdx v ↔ IsOdd (w x) := fun x => mem_oddIdx
  -- retrograde case: `K_[0,1]` is undone by the syllable of `u`
  have retro : syl u = some ⟨0, 1, h, 0⟩ → Good (qK 0 1 h) v := fun hs' =>
    good_retro_syl hu hs' (by rw [cls_word_eq]; simp only [pow_zero, mul_one]
                              rw [← pow_succ, qK_pow_eight])
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hl1 : l = 1
    · -- (j, ℓ) = (0, 1)
      subst hl1
      have hw0 : IsOdd (w 0) := (hodd 0).1 hj
      have hw1 : IsOdd (w 1) := (hodd 1).1 hl
      rcases qOf_le_one v 0 1 with hq0 | hq1
      · -- `q = 0`: `K v` is a phase multiple of the syllable image, so it lies lower
        refine good_K01_retro IH h hv ?_
        have hP : PhPerm u (Syl.mat ⟨0, 1, hjl, q⟩ *ᵥ v) (Equiv.refl _) := by
          intro x
          rw [Syl.mat_apply]
          simp only [hu_def, evalQ_qK_apply, Equiv.refl_apply, hq, hq0, pow_zero, one_mul]
          split_ifs
          · exact ⟨3, by rw [← mul_assoc, I_cube_mul_γ_half, div_eq_inv_mul]⟩
          · exact ⟨3, by rw [← mul_assoc, I_cube_mul_γ_half, div_eq_inv_mul]⟩
          · exact ⟨0, by simp⟩
        rw [hP.μ_eq]; exact hlt
      · -- `q = 1`: same syllable at `u`
        have hnc : ¬ Cong (w 0) (w 1) := (qOf_eq_one_iff v 0 1).1 hq1
        obtain ⟨o0, o1, nc⟩ := K_odd_odd hw0 hw1 hnc
        have hmemu : ∀ x, γ ^ k * u x ∈ ZI := by
          intro x; rw [huk]; split_ifs
          · exact o0.1
          · exact o1.1
          · exact hwZ x
        have hlde : lde u = k := lde_eq_of_odd hmemu (b := 0) (by rw [huk, ite_eq_left rfl]; exact o0)
        have hs' : syl u = some ⟨0, 1, h, qOf u 0 1⟩ :=
          syl_eq_some h (by omega) (mem_oddIdx.2 (by rw [hlde, huk, ite_eq_left rfl]; exact o0))
            (mem_oddIdx.2 (by rw [hlde, huk, ite_eq_right h10, ite_eq_left rfl]; exact o1))
            (fun a _ ha => hlt1 a ha)
        have hq' : qOf u 0 1 = 1 := by
          rw [qOf_eq_one_iff, hlde, huk, huk, ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]; exact nc
        refine good_square hv hu hs hs' ?_
          (good_SIX_of_lt IH (x := qi 1 ^ 3 * qX 0 1 h) (by six_mem) hSv hlt)
        rw [cls_word_eq, cls_word_eq]
        simp only [hq', hq, hq1, pow_one]
        exact qK7_i_K h
    · -- `j = 0`, `ℓ > 1`: retrograde
      have hw0 : IsOdd (w 0) := (hodd 0).1 hj
      have hw1 : ¬ IsOdd (w 1) := fun h1 => by
        have h1l : (1 : Fin (n + 1)) < l := by
          rw [Fin.lt_def, h1v]
          have : l.val ≠ 1 := fun e => hl1 (Fin.ext (by rw [e, h1v]))
          have : (0 : ℕ) < l.val := hjl
          omega
        exact h10 (hmin 1 ((hodd 1).2 h1) h1l)
      obtain ⟨o0, o1, c⟩ := K_odd_even hw0 (hwZ 1) ((not_isOdd_iff (hwZ 1)).1 hw1)
      have hmemu : ∀ x, γ ^ (k + 1) * u x ∈ ZI := by
        intro x; rw [huk1]; split_ifs
        · exact o0.1
        · exact o1.1
        · exact ZI.mul_mem γ_mem_ZI (hwZ x)
      have hlde : lde u = k + 1 := lde_eq_of_odd hmemu (b := 0) (by rw [huk1, ite_eq_left rfl]; exact o0)
      refine retro ?_
      have := syl_eq_some (v := u) h (by omega) (mem_oddIdx.2 (by rw [hlde, huk1, ite_eq_left rfl]; exact o0))
        (mem_oddIdx.2 (by rw [hlde, huk1, ite_eq_right h10, ite_eq_left rfl]; exact o1))
        (fun a _ ha => hlt1 a ha)
      rw [this, show qOf u 0 1 = 0 by
        rw [qOf_eq_zero_iff, hlde, huk1, huk1, ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]; exact c]
  by_cases hj1 : j = 1
  · -- `j = 1`: retrograde
    subst hj1
    have hw1 : IsOdd (w 1) := (hodd 1).1 hj
    have hw0 : ¬ IsOdd (w 0) := fun h0' => h10 (hmin 0 ((hodd 0).2 h0') (h.trans hjl)).symm
    obtain ⟨o0, o1, c⟩ := K_even_odd (hwZ 0) ((not_isOdd_iff (hwZ 0)).1 hw0) hw1
    have hmemu : ∀ x, γ ^ (k + 1) * u x ∈ ZI := by
      intro x; rw [huk1]; split_ifs
      · exact o0.1
      · exact o1.1
      · exact ZI.mul_mem γ_mem_ZI (hwZ x)
    have hlde : lde u = k + 1 := lde_eq_of_odd hmemu (b := 0) (by rw [huk1, ite_eq_left rfl]; exact o0)
    refine retro ?_
    have := syl_eq_some (v := u) h (by omega) (mem_oddIdx.2 (by rw [hlde, huk1, ite_eq_left rfl]; exact o0))
      (mem_oddIdx.2 (by rw [hlde, huk1, ite_eq_right h10, ite_eq_left rfl]; exact o1))
      (fun a _ ha => hlt1 a ha)
    rw [this, show qOf u 0 1 = 0 by
      rw [qOf_eq_zero_iff, hlde, huk1, huk1, ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]; exact c]
  · -- `j > 1`: entries `0, 1` are even
    have h1j : (1 : Fin (n + 1)) < j := by
      rw [Fin.lt_def, h1v]
      have : j.val ≠ 1 := fun e => hj1 (Fin.ext (by rw [e, h1v]))
      have : j.val ≠ 0 := fun e => hj0 (Fin.ext e)
      omega
    have hev : ∀ a : Fin (n + 1), a = 0 ∨ a = 1 → ¬ IsOdd (w a) := by
      rintro a ha ho
      have hal : a < l := by
        rcases ha with rfl | rfl
        · exact (h.trans h1j).trans hjl
        · exact h1j.trans hjl
      have := hmin a ((hodd a).2 ho) hal
      rcases ha with rfl | rfl
      · exact hj0 this.symm
      · exact hj1 this.symm
    obtain ⟨p0, p1, hiff, hc⟩ := K_even_even (hwZ 0) ((not_isOdd_iff (hwZ 0)).1 (hev 0 (Or.inl rfl)))
      (hwZ 1) ((not_isOdd_iff (hwZ 1)).1 (hev 1 (Or.inr rfl)))
    have hmemu : ∀ x, γ ^ k * u x ∈ ZI := by
      intro x; rw [huk]; split_ifs
      · exact p0
      · exact p1
      · exact hwZ x
    have hj0' : j ≠ 0 := hj0
    have hl0 : l ≠ 0 := ne_of_gt ((h.trans h1j).trans hjl)
    have hl1 : l ≠ 1 := ne_of_gt (h1j.trans hjl)
    have hlde : lde u = k := lde_eq_of_odd hmemu (b := j) (by
      rw [huk, ite_eq_right hj0', ite_eq_right hj1]; exact (hodd j).1 hj)
    by_cases ho : IsOdd ((w 0 + w 1) / γ)
    · -- both new entries odd: retrograde
      refine retro ?_
      have := syl_eq_some (v := u) h (by omega) (mem_oddIdx.2 (by rw [hlde, huk, ite_eq_left rfl]; exact ho))
        (mem_oddIdx.2 (by rw [hlde, huk, ite_eq_right h10, ite_eq_left rfl]; exact hiff.1 ho))
        (fun a _ ha => hlt1 a ha)
      rw [this, show qOf u 0 1 = 0 by
        rw [qOf_eq_zero_iff, hlde, huk, huk, ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl]; exact hc]
    · -- both new entries even: disjoint
      have hoddu : ∀ x, x ∈ oddIdx u ↔ x ∈ oddIdx v := by
        intro x
        rw [mem_oddIdx, hlde, huk, hodd]
        split_ifs with hx0 hx1
        · subst hx0; exact ⟨fun h' => absurd h' ho, fun h' => absurd h' (hev 0 (Or.inl rfl))⟩
        · subst hx1
          exact ⟨fun h' => absurd (hiff.2 h') ho, fun h' => absurd h' (hev 1 (Or.inr rfl))⟩
        · exact Iff.rfl
      have hs' : syl u = some ⟨j, l, hjl, qOf u j l⟩ :=
        syl_eq_some hjl (by omega) ((hoddu j).2 hj) ((hoddu l).2 hl)
          (fun a ha hal => hmin a ((hoddu a).1 ha) hal)
      have hq' : qOf u j l = q := by
        rw [hq]; unfold qOf; rw [hlde, huk, huk, ite_eq_right hj0', ite_eq_right hj1, ite_eq_right hl0, ite_eq_right hl1]
      refine good_square hv hu hs hs' ?_ ((IH _ hSv hlt).2.1 h)
      rw [cls_word_eq, cls_word_eq]
      simp only [hq']
      have hc1 : Commute (qK 0 1 h) (qK j l hjl ^ 7) :=
        (comm_KK h hjl (Ne.symm hj0') (Ne.symm hl0) (Ne.symm hj1) (Ne.symm hl1)).pow_right 7
      have hc2 : Commute (qK 0 1 h) (qi l ^ q) :=
        ((comm_iK h hl0 hl1).symm).pow_right q
      exact (hc1.mul_right hc2).eq.symm

end Gaussian

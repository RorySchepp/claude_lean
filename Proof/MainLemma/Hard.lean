import Proof.MainLemma.Vectors

/-!
# Proof/MainLemma/Hard

The hardest case of the appendix (case 3, `k > 0`, `ℓ = α`, `w_{α+1}` odd): the first four odd
entries of `γᵏ v` are at `j < α < β < ℓ'` with `β = α + 1`, and `X_[α,β]` swaps two of them.
As in the paper, we first multiply the four entries by phases so that they become `≡ 1`
(mod `γ³`) (Lemma 2.3), and then use `W = K†_[α,ℓ'] K†_[j,β] K†_[β,ℓ'] K†_[j,α]`, which commutes
with `X_[α,β]` by relation 17 (`W_comm`), and whose intermediate vectors all lie lower.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

/-! ### Arithmetic of the four entries -/

lemma γ_pow_four : γ ^ 4 = -4 := by
  rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, γ_sq]; ring_nf; rw [I_sq]; ring

section four

variable {Wa Wb Wc Wd ca cb cc cd : ℂ} (ha : Wa = 1 + γ ^ 3 * ca) (hb : Wb = 1 + γ ^ 3 * cb)
  (hc : Wc = 1 + γ ^ 3 * cc) (hd : Wd = 1 + γ ^ 3 * cd)
  (hca : ca ∈ ZI) (hcb : cb ∈ ZI) (hcc : cc ∈ ZI) (hcd : cd ∈ ZI)
include ha hb hca hcb

lemma four_p : (γ / 2 * (Wa + Wb)) / γ ∈ ZI := by
  have e : (γ / 2 * (Wa + Wb)) / γ = 1 + γ * I * (ca + cb) := by
    rw [div_eq_iff γ_ne_zero, ha, hb]; linear_combination ((ca + cb) * γ ^ 2 / 2) * γ_sq
  rw [e]
  exact Subring.add_mem _ (Subring.one_mem _)
    (ZI.mul_mem (ZI.mul_mem γ_mem_ZI I_mem_ZI) (Subring.add_mem _ hca hcb))

lemma four_m : (γ / 2 * (Wa - Wb)) / γ ∈ ZI := by
  have e : (γ / 2 * (Wa - Wb)) / γ = γ * I * (ca - cb) := by
    rw [div_eq_iff γ_ne_zero, ha, hb]; linear_combination ((ca - cb) * γ ^ 2 / 2) * γ_sq
  rw [e]
  exact ZI.mul_mem (ZI.mul_mem γ_mem_ZI I_mem_ZI) (Subring.sub_mem _ hca hcb)

include hc hd hcc hcd

lemma four_pp : (γ / 2 * (γ / 2 * (Wa + Wb) + γ / 2 * (Wc + Wd))) / γ ∈ ZI := by
  have e : (γ / 2 * (γ / 2 * (Wa + Wb) + γ / 2 * (Wc + Wd))) / γ = γ - (ca + cb + cc + cd) := by
    rw [div_eq_iff γ_ne_zero, ha, hb, hc, hd]
    linear_combination (γ * (ca + cb + cc + cd) / 4) * γ_pow_four
  rw [e]
  exact Subring.sub_mem _ γ_mem_ZI
    (Subring.add_mem _ (Subring.add_mem _ (Subring.add_mem _ hca hcb) hcc) hcd)

lemma four_pm : (γ / 2 * (γ / 2 * (Wa + Wb) - γ / 2 * (Wc + Wd))) / γ ∈ ZI := by
  have e : (γ / 2 * (γ / 2 * (Wa + Wb) - γ / 2 * (Wc + Wd))) / γ = -(ca + cb - cc - cd) := by
    rw [div_eq_iff γ_ne_zero, ha, hb, hc, hd]
    linear_combination (γ * (ca + cb - cc - cd) / 4) * γ_pow_four
  rw [e]
  exact Subring.neg_mem _
    (Subring.sub_mem _ (Subring.sub_mem _ (Subring.add_mem _ hca hcb) hcc) hcd)

lemma four_mp : (γ / 2 * (γ / 2 * (Wa - Wb) + γ / 2 * (Wc - Wd))) / γ ∈ ZI := by
  have e : (γ / 2 * (γ / 2 * (Wa - Wb) + γ / 2 * (Wc - Wd))) / γ = -(ca - cb + cc - cd) := by
    rw [div_eq_iff γ_ne_zero, ha, hb, hc, hd]
    linear_combination (γ * (ca - cb + cc - cd) / 4) * γ_pow_four
  rw [e]
  exact Subring.neg_mem _
    (Subring.sub_mem _ (Subring.add_mem _ (Subring.sub_mem _ hca hcb) hcc) hcd)

lemma four_mm : (γ / 2 * (γ / 2 * (Wa - Wb) - γ / 2 * (Wc - Wd))) / γ ∈ ZI := by
  have e : (γ / 2 * (γ / 2 * (Wa - Wb) - γ / 2 * (Wc - Wd))) / γ = -(ca - cb - cc + cd) := by
    rw [div_eq_iff γ_ne_zero, ha, hb, hc, hd]
    linear_combination (γ * (ca - cb - cc + cd) / 4) * γ_pow_four
  rw [e]
  exact Subring.neg_mem _
    (Subring.add_mem _ (Subring.sub_mem _ (Subring.sub_mem _ hca hcb) hcc) hcd)

end four

/-- If `t` agrees with `u` outside a set `P` of indices, and `γᵏ t` is even on `P`, where
`P` contains an odd entry of `γᵏ u`, then `μ t < μ u`. -/
lemma μ_lt_of_even_on {N : ℕ} {u t : Fin N → ℂ} (hu : ∀ a, u a ∈ Di) {P : Fin N → Prop}
    {j : Fin N} (hPj : P j) (hj : IsOdd (γ ^ lde u * u j))
    (hin : ∀ x, P x → (γ ^ lde u * t x) / γ ∈ ZI) (hout : ∀ x, ¬ P x → t x = u x) :
    μ t < μ u := by
  refine μ_lt_of (fun a => ?_) ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, fun ho => ho.2 (hin j hPj)⟩
    (fun a ha => ?_)
  · by_cases hP : P a
    · rw [← mul_div_cancel₀ (γ ^ lde u * t a) γ_ne_zero]; exact ZI.mul_mem γ_mem_ZI (hin a hP)
    · rw [hout a hP]; exact lde_spec hu a
  · by_cases hP : P a
    · exact absurd (hin a hP) ha.2
    · rwa [hout a hP] at ha

/-! ### The element `W` -/

/-- `W = K†_[α,ℓ] K†_[j,β] K†_[β,ℓ] K†_[j,α]`. -/
noncomputable def Wq {j α β l : Fin (n + 1)} (hjα : j < α) (h : α < β) (hβl : β < l) :
    Q (n + 1) :=
  qK α l (h.trans hβl) ^ 7 * qK j β (hjα.trans h) ^ 7 * qK β l hβl ^ 7 * qK j α hjα ^ 7

lemma good_W {m : ℕ ×ₗ ℕ} (IH : ∀ u : Fin (n + 1) → ℂ, IsUnitVec u → μ u < m → B u)
    {u : Fin (n + 1) → ℂ} (hu : IsUnitVec u) (hm : μ u = m)
    {j α β l : Fin (n + 1)} (hjα : j < α) (h : α < β) (hβl : β < l)
    (hs : syl u = some ⟨j, α, hjα, 0⟩)
    (hc : ∀ x, x = j ∨ x = α ∨ x = β ∨ x = l → (γ ^ lde u * u x - 1) / γ ^ 3 ∈ ZI) :
    Good (Wq hjα h hβl) u ∧ μ (evalQ (n + 1) (Wq hjα h hβl) *ᵥ u) < m := by
  have hjβ := hjα.trans h
  have hαl := h.trans hβl
  have hjl := hjβ.trans hβl
  have d1 := ne_of_lt hjα; have d2 := ne_of_lt hjβ; have d3 := ne_of_lt hjl
  have d4 := ne_of_lt h; have d5 := ne_of_lt hαl; have d6 := ne_of_lt hβl
  set k := lde u
  set W : Fin (n + 1) → ℂ := fun x => γ ^ k * u x with hW
  obtain ⟨cj, hcj⟩ : ∃ c ∈ ZI, W j = 1 + γ ^ 3 * c :=
    ⟨_, hc j (Or.inl rfl), by field_simp [γ_ne_zero]; ring⟩
  obtain ⟨cα, hcα⟩ : ∃ c ∈ ZI, W α = 1 + γ ^ 3 * c :=
    ⟨_, hc α (Or.inr (Or.inl rfl)), by field_simp [γ_ne_zero]; ring⟩
  obtain ⟨cβ, hcβ⟩ : ∃ c ∈ ZI, W β = 1 + γ ^ 3 * c :=
    ⟨_, hc β (Or.inr (Or.inr (Or.inl rfl))), by field_simp [γ_ne_zero]; ring⟩
  obtain ⟨cl, hcl⟩ : ∃ c ∈ ZI, W l = 1 + γ ^ 3 * c :=
    ⟨_, hc l (Or.inr (Or.inr (Or.inr rfl))), by field_simp [γ_ne_zero]; ring⟩
  set t1 := evalQ (n + 1) (qK j α hjα ^ 7) *ᵥ u with ht1
  set t2 := evalQ (n + 1) (qK β l hβl ^ 7) *ᵥ t1 with ht2
  set t3 := evalQ (n + 1) (qK j β hjβ ^ 7) *ᵥ t2 with ht3
  set t4 := evalQ (n + 1) (qK α l hαl ^ 7) *ᵥ t3 with ht4
  have hWu : evalQ (n + 1) (Wq hjα h hβl) *ᵥ u = t4 := by
    simp only [Wq, map_mul, ← Matrix.mulVec_mulVec, ht1, ht2, ht3, ht4]
  have hS : cls (FreeMonoid.ofList (Syl.word ⟨j, α, hjα, 0⟩)) = qK j α hjα ^ 7 := by
    rw [cls_word_eq]; simp
  have hu1 : IsUnitVec t1 := hu.evalQ _
  have hu2 : IsUnitVec t2 := hu1.evalQ _
  have hu3 : IsUnitVec t3 := hu2.evalQ _
  have hlt1 : μ t1 < m := by
    have := μ_syl_lt hu hs
    rwa [← Syl.eval_word, ← evalQ_q, hS, hm] at this
  -- the entries
  have e1 : ∀ x, t1 x = if x = j then γ / 2 * (u j + u α) else if x = α then
      γ / 2 * (u j - u α) else u x := fun x => by rw [ht1, evalQ_qK7_apply]
  have e2 : ∀ x, t2 x = if x = β then γ / 2 * (t1 β + t1 l) else if x = l then
      γ / 2 * (t1 β - t1 l) else t1 x := fun x => by rw [ht2, evalQ_qK7_apply]
  have e3 : ∀ x, t3 x = if x = j then γ / 2 * (t2 j + t2 β) else if x = β then
      γ / 2 * (t2 j - t2 β) else t2 x := fun x => by rw [ht3, evalQ_qK7_apply]
  have e4 : ∀ x, t4 x = if x = α then γ / 2 * (t3 α + t3 l) else if x = l then
      γ / 2 * (t3 α - t3 l) else t3 x := fun x => by rw [ht4, evalQ_qK7_apply]
  have f1j : t1 j = γ / 2 * (u j + u α) := by rw [e1, ite_eq_left rfl]
  have f1α : t1 α = γ / 2 * (u j - u α) := by rw [e1, ite_eq_right (Ne.symm d1), ite_eq_left rfl]
  have f1β : t1 β = u β := by rw [e1, ite_eq_right (Ne.symm d2), ite_eq_right (Ne.symm d4)]
  have f1l : t1 l = u l := by rw [e1, ite_eq_right (Ne.symm d3), ite_eq_right (Ne.symm d5)]
  have f2j : t2 j = t1 j := by rw [e2, ite_eq_right d2, ite_eq_right d3]
  have f2α : t2 α = t1 α := by rw [e2, ite_eq_right d4, ite_eq_right d5]
  have f2β : t2 β = γ / 2 * (t1 β + t1 l) := by rw [e2, ite_eq_left rfl]
  have f2l : t2 l = γ / 2 * (t1 β - t1 l) := by rw [e2, ite_eq_right (Ne.symm d6), ite_eq_left rfl]
  have f3j : t3 j = γ / 2 * (t2 j + t2 β) := by rw [e3, ite_eq_left rfl]
  have f3α : t3 α = t2 α := by rw [e3, ite_eq_right (Ne.symm d1), ite_eq_right d4]
  have f3β : t3 β = γ / 2 * (t2 j - t2 β) := by rw [e3, ite_eq_right (Ne.symm d2), ite_eq_left rfl]
  have f3l : t3 l = t2 l := by rw [e3, ite_eq_right (Ne.symm d3), ite_eq_right (Ne.symm d6)]
  have f4j : t4 j = t3 j := by rw [e4, ite_eq_right d1, ite_eq_right d3]
  have f4α : t4 α = γ / 2 * (t3 α + t3 l) := by rw [e4, ite_eq_left rfl]
  have f4β : t4 β = t3 β := by rw [e4, ite_eq_right (Ne.symm d4), ite_eq_right d6]
  have f4l : t4 l = γ / 2 * (t3 α - t3 l) := by rw [e4, ite_eq_right (Ne.symm d5), ite_eq_left rfl]
  have out : ∀ x, ¬ (x = j ∨ x = α ∨ x = β ∨ x = l) → t4 x = u x ∧ t3 x = u x ∧ t2 x = u x := by
    intro x hx
    push Not at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have g1 : t1 x = u x := by rw [e1, ite_eq_right h1, ite_eq_right h2]
    have g2 : t2 x = u x := by rw [e2, ite_eq_right h3, ite_eq_right h4, g1]
    have g3 : t3 x = u x := by rw [e3, ite_eq_right h1, ite_eq_right h3, g2]
    exact ⟨by rw [e4, ite_eq_right h2, ite_eq_right h4, g3], g3, g2⟩
  -- the values at level `k`
  have hkey : ∀ x y : Fin (n + 1), γ ^ k * (γ / 2 * (u x + u y)) = γ / 2 * (W x + W y) ∧
      γ ^ k * (γ / 2 * (u x - u y)) = γ / 2 * (W x - W y) := fun x y => ⟨by ring, by ring⟩
  have hodd_j : IsOdd (γ ^ k * u j) := mem_oddIdx.1 (syl_spec hs).2.1
  have hP : (fun x => x = j ∨ x = α ∨ x = β ∨ x = l) j := Or.inl rfl
  have hlt2 : μ t2 < m := by
    rw [← hm]
    refine μ_lt_of_even_on hu.mem_Di hP hodd_j (fun x hx => ?_) (fun x hx => (out x hx).2.2)
    rcases hx with rfl | rfl | rfl | rfl
    · rw [f2j, f1j, (hkey _ _).1]; exact four_p hcj.2 hcα.2 hcj.1 hcα.1
    · rw [f2α, f1α, (hkey _ _).2]; exact four_m hcj.2 hcα.2 hcj.1 hcα.1
    · rw [f2β, f1β, f1l, (hkey _ _).1]; exact four_p hcβ.2 hcl.2 hcβ.1 hcl.1
    · rw [f2l, f1β, f1l, (hkey _ _).2]; exact four_m hcβ.2 hcl.2 hcβ.1 hcl.1
  have hlt3 : μ t3 < m := by
    rw [← hm]
    refine μ_lt_of_even_on hu.mem_Di hP hodd_j (fun x hx => ?_) (fun x hx => (out x hx).2.1)
    rcases hx with rfl | rfl | rfl | rfl
    · rw [f3j, f2j, f2β, f1j, f1β, f1l,
        show γ ^ k * (γ / 2 * (γ / 2 * (u x + u α) + γ / 2 * (u β + u l))) =
          γ / 2 * (γ / 2 * (W x + W α) + γ / 2 * (W β + W l)) by ring]
      exact four_pp hcj.2 hcα.2 hcβ.2 hcl.2 hcj.1 hcα.1 hcβ.1 hcl.1
    · rw [f3α, f2α, f1α, (hkey _ _).2]; exact four_m hcj.2 hcα.2 hcj.1 hcα.1
    · rw [f3β, f2j, f2β, f1j, f1β, f1l,
        show γ ^ k * (γ / 2 * (γ / 2 * (u j + u α) - γ / 2 * (u x + u l))) =
          γ / 2 * (γ / 2 * (W j + W α) - γ / 2 * (W x + W l)) by ring]
      exact four_pm hcj.2 hcα.2 hcβ.2 hcl.2 hcj.1 hcα.1 hcβ.1 hcl.1
    · rw [f3l, f2l, f1β, f1l, (hkey _ _).2]; exact four_m hcβ.2 hcl.2 hcβ.1 hcl.1
  have hlt4 : μ t4 < m := by
    rw [← hm]
    refine μ_lt_of_even_on hu.mem_Di hP hodd_j (fun x hx => ?_) (fun x hx => (out x hx).1)
    rcases hx with rfl | rfl | rfl | rfl
    · rw [f4j, f3j, f2j, f2β, f1j, f1β, f1l,
        show γ ^ k * (γ / 2 * (γ / 2 * (u x + u α) + γ / 2 * (u β + u l))) =
          γ / 2 * (γ / 2 * (W x + W α) + γ / 2 * (W β + W l)) by ring]
      exact four_pp hcj.2 hcα.2 hcβ.2 hcl.2 hcj.1 hcα.1 hcβ.1 hcl.1
    · rw [f4α, f3α, f3l, f2α, f2l, f1α, f1β, f1l,
        show γ ^ k * (γ / 2 * (γ / 2 * (u j - u x) + γ / 2 * (u β - u l))) =
          γ / 2 * (γ / 2 * (W j - W x) + γ / 2 * (W β - W l)) by ring]
      exact four_mp hcj.2 hcα.2 hcβ.2 hcl.2 hcj.1 hcα.1 hcβ.1 hcl.1
    · rw [f4β, f3β, f2j, f2β, f1j, f1β, f1l,
        show γ ^ k * (γ / 2 * (γ / 2 * (u j + u α) - γ / 2 * (u x + u l))) =
          γ / 2 * (γ / 2 * (W j + W α) - γ / 2 * (W x + W l)) by ring]
      exact four_pm hcj.2 hcα.2 hcβ.2 hcl.2 hcj.1 hcα.1 hcβ.1 hcl.1
    · rw [f4l, f3α, f3l, f2α, f2l, f1α, f1β, f1l,
        show γ ^ k * (γ / 2 * (γ / 2 * (u j - u α) - γ / 2 * (u β - u x))) =
          γ / 2 * (γ / 2 * (W j - W α) - γ / 2 * (W β - W x)) by ring]
      exact four_mm hcj.2 hcα.2 hcβ.2 hcl.2 hcj.1 hcα.1 hcβ.1 hcl.1
  refine ⟨?_, hWu ▸ hlt4⟩
  unfold Wq
  refine good_mul (good_mul (good_mul ?_ ?_) ?_) ?_
  · have := good_K7_of_lt IH hαl hu3 hlt3 hlt4
    simpa only [map_mul, ← Matrix.mulVec_mulVec] using this
  · have := good_K7_of_lt IH hjβ hu2 hlt2 hlt3
    simpa only [map_mul, ← Matrix.mulVec_mulVec] using this
  · exact good_K7_of_lt IH hβl hu1 hlt1 hlt2
  · rw [← hS]; exact good_normal hu hs

end Gaussian

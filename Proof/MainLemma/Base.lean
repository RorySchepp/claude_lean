import Proof.MainLemma.Vectors

/-!
# Proof/MainLemma/Base

The Schreier step for unit vectors with `lde v = 0`, i.e. `v = iᵉ e_m` (Lemma 2.7). This
corresponds to the cases `k = 0` of the appendix.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

/-- `iᵉ e_m`. -/
def baseVec (m : Fin (n + 1)) (e : ℕ) : Fin (n + 1) → ℂ := fun a => if a = m then I ^ e else 0

/-- The `X` part of `T (iᵉ e_m)`. -/
def xp (m : Fin (n + 1)) : Q (n + 1) :=
  if h : m = Fin.last n then 1 else qX m (Fin.last n) (lt_of_le_of_ne (Fin.le_last m) h)

lemma isUnitVec_baseVec (m : Fin (n + 1)) (e : ℕ) : IsUnitVec (baseVec m e) := by
  refine ⟨evalQ (n + 1) (qi m ^ e), evalQ_mem_U _, m, fun a => ?_⟩
  rw [map_pow, evalQ_gq, Gen.mat, oneLevel_pow, oneLevel_apply]
  by_cases h : a = m <;> simp [baseVec, h]

lemma I_pow_mem_ZI (e : ℕ) : I ^ e ∈ ZI := Subring.pow_mem _ I_mem_ZI e

lemma lde_baseVec (m : Fin (n + 1)) (e : ℕ) : lde (baseVec m e) = 0 :=
  Nat.eq_zero_of_le_zero (lde_le fun a => by
    simp only [baseVec, pow_zero, one_mul]; split_ifs
    · exact I_pow_mem_ZI e
    · exact Subring.zero_mem _)

lemma baseVec_of {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (h0 : lde v = 0) :
    ∃ m e, v = baseVec m e := by
  have hZ : ∀ a, v a ∈ ZI := fun a => by simpa [h0] using lde_spec hv.mem_Di a
  obtain ⟨m, hm⟩ : ∃ m, v m ≠ 0 := by
    by_contra hc; push Not at hc
    have := hv.normSq_sum; simp [hc] at this
  obtain ⟨hz, e, he⟩ := unit_ZI_vector hZ hv.normSq_sum hm
  refine ⟨m, 3 * e, funext fun a => ?_⟩
  simp only [baseVec]
  split_ifs with h
  · subst h
    have h4 : I ^ (3 * e) * I ^ e = 1 := by
      rw [← pow_add, show 3 * e + e = 4 * e by ring, pow_mul, I_pow_four, one_pow]
    calc v a = I ^ (3 * e) * I ^ e * v a := by rw [h4, one_mul]
      _ = I ^ (3 * e) := by rw [mul_assoc, he, mul_one]
  · exact hz a h

lemma I_pow_mod (a : ℕ) : I ^ a = I ^ (a % 4) := by
  conv_lhs => rw [← Nat.mod_add_div a 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]

lemma qi_pow_mod (m : Fin (n + 1)) (a : ℕ) : qi m ^ a = qi m ^ (a % 4) := by
  conv_lhs => rw [← Nat.mod_add_div a 4, pow_add, pow_mul, qi_pow_four, one_pow, mul_one]

lemma I_pow_inj {a b : ℕ} (h : I ^ a = I ^ b) : a % 4 = b % 4 := by
  rw [I_pow_mod a, I_pow_mod b] at h
  have ha := Nat.mod_lt a (show 4 > 0 by norm_num)
  have hb := Nat.mod_lt b (show 4 > 0 by norm_num)
  generalize a % 4 = x at h ha ⊢
  generalize b % 4 = y at h hb ⊢
  interval_cases x <;> interval_cases y <;> simp_all [pow_succ, Complex.ext_iff] <;>
    norm_num at h

lemma Gen.X'_of_lt {a b : Fin (n + 1)} (hab : a < b) (h : a ≠ b) : Gen.X' a b h = Gen.X a b hab :=
  dite_eq_left hab

lemma T_baseVec (m : Fin (n + 1)) (e : ℕ) : T (baseVec m e) = qi m ^ e * xp m := by
  rw [T_of_lde_zero (isUnitVec_baseVec m e) (lde_baseVec m e)]
  unfold baseT
  have hnz : (Finset.univ.filter fun a => baseVec m e a ≠ 0) = {m} := by
    ext a; by_cases h : a = m <;> simp [baseVec, h]
  simp only [hnz]
  simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
  have hb : baseVec m e m = I ^ e := by simp [baseVec]
  rw [hb]
  have hsInf := Nat.sInf_mem (s := {e' : ℕ | I ^ e' = I ^ e}) ⟨e, rfl⟩
  have hmod := I_pow_inj hsInf
  congr 1
  · rw [qi_pow_mod, hmod, ← qi_pow_mod]
  · unfold xp
    by_cases h : m = Fin.last n
    · simp only [h, dite_eq_left]
    · simp only [dite_eq_right h]
      rw [Gen.X'_of_lt (lt_of_le_of_ne (Fin.le_last m) h)]

/-! ### Images under `ι` -/

lemma qi_eq_ι {a : Fin (n + 1)} (ha : a ≠ Fin.last n) : qi a = ι n (qi (a.castPred ha)) := by
  rw [ι_gq]; simp [Gen.lift]

lemma ne_last_of_lt {a b : Fin (n + 1)} (h : a < b) : a ≠ Fin.last n :=
  fun e => absurd (e ▸ Fin.le_last b) (not_le.2 h)

lemma qX_eq_ι {a b : Fin (n + 1)} (h : a < b) (hb : b ≠ Fin.last n) :
    qX a b h = ι n (qX (a.castPred (ne_last_of_lt h)) (b.castPred hb)
      (Fin.castPred_lt_castPred_iff.2 h)) := by
  rw [ι_gq]; simp [Gen.lift]

lemma qK_eq_ι {a b : Fin (n + 1)} (h : a < b) (hb : b ≠ Fin.last n) :
    qK a b h = ι n (qK (a.castPred (ne_last_of_lt h)) (b.castPred hb)
      (Fin.castPred_lt_castPred_iff.2 h)) := by
  rw [ι_gq]; simp [Gen.lift]

/-- Retrograde edges: if `S' x₀ = 1` for the syllable `S'` of `x₀ v`, then `x₀` satisfies
the Schreier condition at `v`. -/
lemma good_retro_syl {x₀ : Q (n + 1)} {v : Fin (n + 1) → ℂ}
    (hv' : IsUnitVec (evalQ (n + 1) x₀ *ᵥ v)) {s' : Syl (n + 1)}
    (hs' : syl (evalQ (n + 1) x₀ *ᵥ v) = some s')
    (hrel : cls (FreeMonoid.ofList s'.word) * x₀ = 1) : Good x₀ v :=
  good_cancel (y := cls (FreeMonoid.ofList s'.word)) (hrel ▸ good_one v) (good_normal hv' hs')

/-! ### The base case -/

lemma isOdd_one : IsOdd 1 := by
  have := (isOdd_intCoord 1 0).2 (by norm_num); simpa using this

lemma isOdd_I_pow (e : ℕ) : IsOdd (I ^ e) := by
  have := (isOdd_I_pow_mul_iff e).2 isOdd_one; simpa using this

lemma good_base_i (m : Fin (n + 1)) (e : ℕ) (a : Fin (n + 1)) : Good (qi a) (baseVec m e) := by
  by_cases ham : a = m
  · subst ham
    have hv : evalQ (n + 1) (qi a) *ᵥ baseVec a e = baseVec a (e + 1) := by
      funext x; rw [evalQ_qi_apply]; by_cases hx : x = a <;> simp [baseVec, hx, pow_succ']
    refine ⟨1, ?_⟩
    rw [hv, T_baseVec, T_baseVec, map_one, mul_one, ← mul_assoc, ← pow_succ']
  have hfix : evalQ (n + 1) (qi a) *ᵥ baseVec m e = baseVec m e := by
    funext x; rw [evalQ_qi_apply]; by_cases hx : x = a <;> simp [baseVec, hx, ham]
  by_cases haL : a = Fin.last n
  · subst haL
    have hmL : m ≠ Fin.last n := fun h => ham h.symm
    have hlt := lt_of_le_of_ne (Fin.le_last m) hmL
    refine ⟨qi (m.castPred hmL), ?_⟩
    rw [hfix, T_baseVec, xp, dite_eq_right hmL, ← qi_eq_ι, ← mul_assoc,
      ((comm_ii (Fin.last n) m).pow_right e).eq, mul_assoc, q_r10 hlt, mul_assoc]
  · refine ⟨qi (a.castPred haL), ?_⟩
    rw [hfix, T_baseVec, ← qi_eq_ι]
    have hc : Commute (qi a) (xp m) := by
      unfold xp; split_ifs with h
      · exact Commute.one_right _
      · exact comm_iX _ ham haL
    exact (((comm_ii a m).pow_right e).mul_right hc).eq

lemma good_base_K (m : Fin (n + 1)) (e : ℕ) (h : (0 : Fin (n + 1)) < 1) :
    Good (qK 0 1 h) (baseVec m e) := by
  have hn : 1 ≤ n := by
    by_contra hc; push Not at hc
    have : n = 0 := by omega
    subst this; exact absurd h (by decide)
  have h1v : (1 : Fin (n + 1)).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h10 : (1 : Fin (n + 1)) ≠ 0 := ne_of_gt h
  have hn0 : n ≠ 0 := by omega
  by_cases hm : m = 0 ∨ m = 1
  · set u := evalQ (n + 1) (qK 0 1 h) *ᵥ baseVec m e
    have hu : IsUnitVec u := (isUnitVec_baseVec m e).evalQ _
    have hval : ∀ x, γ ^ 1 * u x = if x = 0 then I ^ e else if x = 1 then
        (if m = 0 then I ^ e else -I ^ e) else 0 := by
      intro x
      simp only [u, evalQ_qK_apply, baseVec]
      rcases hm with rfl | rfl
      · by_cases hx0 : x = 0
        · simp [hx0, h10]; field_simp [γ_ne_zero]
        · by_cases hx1 : x = 1
          · simp [hx1, h10]; field_simp [γ_ne_zero]
          · simp [hx0, hx1]
      · by_cases hx0 : x = 0
        · simp [hx0, Ne.symm h10]; field_simp [γ_ne_zero]
        · by_cases hx1 : x = 1
          · simp [hx1, h10, hn0]; field_simp [γ_ne_zero]
          · simp [hx0, hx1]
    have hmem : ∀ x, γ ^ 1 * u x ∈ ZI := fun x => by
      rw [hval]; split_ifs
      · exact I_pow_mem_ZI e
      · exact I_pow_mem_ZI e
      · exact Subring.neg_mem _ (I_pow_mem_ZI e)
      · exact Subring.zero_mem _
    have hodd0 : IsOdd (γ ^ 1 * u 0) := by rw [hval]; simp only [↓reduceIte]; exact isOdd_I_pow e
    have hlde : lde u = 1 := lde_eq_of_odd hmem hodd0
    have hodd1 : IsOdd (γ ^ 1 * u 1) := by
      rw [hval]; simp only [h10, ↓reduceIte]
      split_ifs
      · exact isOdd_I_pow e
      · have := isOdd_I_pow (e + 2)
        rwa [pow_add, I_sq, mul_neg_one] at this
    have hs : syl u = some ⟨0, 1, h, qOf u 0 1⟩ := by
      refine syl_eq_some h (by omega) (mem_oddIdx.2 (by rw [hlde]; exact hodd0))
        (mem_oddIdx.2 (by rw [hlde]; exact hodd1))
        fun a _ ha => Fin.ext ?_
      have : a.val < 1 := by rw [Fin.lt_def, h1v] at ha; exact ha
      simp; omega
    have hq : qOf u 0 1 = 0 := by
      rw [qOf_eq_zero_iff, hlde, hval, hval]
      simp only [h10, ↓reduceIte]
      split_ifs
      · exact Cong.refl _
      · unfold Cong
        rw [sub_neg_eq_add, γ_sq, ← two_mul, show 2 * I ^ e / (2 * I) = I ^ e * (-I) by
          field_simp; ring_nf; rw [I_sq]; ring]
        exact ZI.mul_mem (I_pow_mem_ZI e) (Subring.neg_mem _ I_mem_ZI)
    refine good_retro_syl hu hs ?_
    rw [cls_word_eq]
    simp only [hq, pow_zero, mul_one]
    rw [← pow_succ, qK_pow_eight]
  · push Not at hm
    have hm0 : m ≠ 0 := hm.1
    have hm1 : m ≠ 1 := hm.2
    have hm2 : 2 ≤ m.val := by
      have : m.val ≠ 0 := fun e => hm0 (Fin.ext e)
      have : m.val ≠ 1 := fun e => hm1 (Fin.ext (by rw [e, h1v]))
      omega
    have h1L : (1 : Fin (n + 1)) ≠ Fin.last n := by
      intro e; have := congrArg Fin.val e; rw [h1v, Fin.val_last] at this
      have := m.isLt; omega
    have hfix : evalQ (n + 1) (qK 0 1 h) *ᵥ baseVec m e = baseVec m e := by
      funext x; rw [evalQ_qK_apply]
      simp only [baseVec, Ne.symm hm0, Ne.symm hm1, ↓reduceIte, add_zero, sub_zero, zero_div]
      split_ifs with h0 h1 <;> simp_all
    refine ⟨qK ((0 : Fin (n + 1)).castPred (ne_last_of_lt h)) ((1 : Fin (n + 1)).castPred h1L)
      (Fin.castPred_lt_castPred_iff.2 h), ?_⟩
    rw [hfix, T_baseVec, ← qK_eq_ι h h1L]
    have hc : Commute (qK 0 1 h) (xp m) := by
      unfold xp; split_ifs with hmL
      · exact Commute.one_right _
      · have hL0 : Fin.last n ≠ 0 := fun e => by
          have := congrArg Fin.val e; simp at this; omega
        exact (comm_XK _ h hm0 hm1 hL0 (fun e => h1L e.symm)).symm
    exact ((((comm_iK h hm0 hm1).symm).pow_right e).mul_right hc).eq

lemma good_base_X (m : Fin (n + 1)) (e : ℕ) {α β : Fin (n + 1)} (h : α < β)
    (hadj : β.val = α.val + 1) : Good (qX α β h) (baseVec m e) := by
  have hαL : α ≠ Fin.last n := ne_last_of_lt h
  by_cases hmα : m = α
  · subst hmα
    have hv : evalQ (n + 1) (qX m β h) *ᵥ baseVec m e = baseVec β e := by
      funext x; rw [evalQ_qX_apply]
      by_cases hx : x = β
      · simp [baseVec, hx]
      · by_cases hxm : x = m
        · simp [baseVec, hxm, ne_of_lt h, Ne.symm (ne_of_lt h)]
        · simp [baseVec, Equiv.swap_apply_of_ne_of_ne hxm hx, hx, hxm]
    rw [Good, hv, T_baseVec, T_baseVec, ← mul_assoc, conjX_i_pow, Equiv.swap_apply_left, mul_assoc]
    by_cases hβL : β = Fin.last n
    · subst hβL
      refine ⟨1, ?_⟩
      simp only [xp, dite_eq_right hαL, ↓reduceDIte, qX_mul_self, map_one, mul_one]
    · refine ⟨qX (m.castPred hαL) (β.castPred hβL) (Fin.castPred_lt_castPred_iff.2 h), ?_⟩
      have hβL' := lt_of_le_of_ne (Fin.le_last β) hβL
      simp only [xp, dite_eq_right hαL, dite_eq_right hβL]
      rw [← qX_eq_ι h hβL, (q_r11 h hβL' _).symm, mul_assoc]
  by_cases hmβ : m = β
  · subst hmβ
    have hv : evalQ (n + 1) (qX α m h) *ᵥ baseVec m e = baseVec α e := by
      funext x; rw [evalQ_qX_apply]
      by_cases hx : x = α
      · simp [baseVec, hx]
      · by_cases hxm : x = m
        · simp [baseVec, hxm, ne_of_lt h, Ne.symm (ne_of_lt h)]
        · simp [baseVec, Equiv.swap_apply_of_ne_of_ne hx hxm, hx, hxm]
    rw [Good, hv, T_baseVec, T_baseVec, ← mul_assoc, conjX_i_pow, Equiv.swap_apply_right, mul_assoc]
    by_cases hβL : m = Fin.last n
    · subst hβL
      refine ⟨1, ?_⟩
      simp only [xp, dite_eq_right hαL, ↓reduceDIte, map_one, mul_one]
    · refine ⟨qX (α.castPred hαL) (m.castPred hβL) (Fin.castPred_lt_castPred_iff.2 h), ?_⟩
      have hβL' := lt_of_le_of_ne (Fin.le_last m) hβL
      simp only [xp, dite_eq_right hαL, dite_eq_right hβL]
      rw [← qX_eq_ι h hβL, qX_r11_inv h hβL' (h.trans hβL'), mul_assoc]
  · have hfix : evalQ (n + 1) (qX α β h) *ᵥ baseVec m e = baseVec m e := by
      funext x; rw [evalQ_qX_apply]
      simp only [baseVec]
      by_cases hx : x = m
      · subst hx; rw [Equiv.swap_apply_of_ne_of_ne hmα hmβ]
      · have : Equiv.swap α β x ≠ m := fun h' => hx (by
          have := congrArg (Equiv.swap α β) h'
          rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hmα hmβ] at this)
        simp [hx, this]
    by_cases hβL : β = Fin.last n
    · subst hβL
      have hmL : m ≠ Fin.last n := hmβ
      have hmα' : m < α := by
        have := m.isLt; rw [Fin.lt_def]
        have : m.val ≠ α.val := fun e => hmα (Fin.ext e)
        have : m.val ≠ n := fun e => hmL (Fin.ext (by simp [e]))
        simp at hadj; omega
      refine ⟨qX (m.castPred (ne_last_of_lt hmα')) (α.castPred hαL)
        (Fin.castPred_lt_castPred_iff.2 hmα'), ?_⟩
      rw [hfix, T_baseVec, xp, dite_eq_right hmL, ← qX_eq_ι hmα' hαL, ← mul_assoc,
        ((comm_iX h hmα hmβ).pow_left e).symm.eq, mul_assoc, qX_braid hmα' h, mul_assoc]
    · refine ⟨qX (α.castPred hαL) (β.castPred hβL) (Fin.castPred_lt_castPred_iff.2 h), ?_⟩
      rw [hfix, T_baseVec, ← qX_eq_ι h hβL]
      have hc : Commute (qX α β h) (xp m) := by
        unfold xp; split_ifs with hmL
        · exact Commute.one_right _
        · exact comm_XX _ _ (Ne.symm hmα) hαL (Ne.symm hmβ) hβL
      exact ((((comm_iX h hmα hmβ).symm).pow_right e).mul_right hc).eq

theorem B_base {v : Fin (n + 1) → ℂ} (hv : IsUnitVec v) (h0 : lde v = 0) : B v := by
  obtain ⟨m, e, rfl⟩ := baseVec_of hv h0
  exact ⟨good_base_i m e, good_base_K m e, fun α β h hadj => good_base_X m e h hadj⟩

end Gaussian

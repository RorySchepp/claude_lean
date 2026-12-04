import Proof.Completeness.Quotient

/-!
# Proof/MainLemma/Relations

The relations of Figure 1 as equations in the group `Q N`, and the consequences of them
used in the Schreier step (these play the role of the paper's Figure 2).
-/

namespace Gaussian

open Complex Matrix

variable {N : ℕ}

/-- The images of the generators in `Q N`. -/
abbrev qi (a : Fin N) : Q N := gq (Gen.i a)
abbrev qX (a b : Fin N) (h : a < b) : Q N := gq (Gen.X a b h)
abbrev qK (a b : Fin N) (h : a < b) : Q N := gq (Gen.K a b h)

/-! ### Figure 1 in `Q N` -/

lemma qi_pow_four (a : Fin N) : qi a ^ 4 = 1 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r1 (n := N) a)

lemma qX_sq {a b : Fin N} (h : a < b) : qX a b h ^ 2 = 1 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r2 (n := N) a b h)

lemma qX_mul_self {a b : Fin N} (h : a < b) : qX a b h * qX a b h = 1 := by
  rw [← sq]; exact qX_sq h

lemma qK_pow_eight {a b : Fin N} (h : a < b) : qK a b h ^ 8 = 1 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r3 (n := N) a b h)

lemma qX_inv {a b : Fin N} (h : a < b) : (qX a b h)⁻¹ = qX a b h :=
  inv_eq_of_mul_eq_one_right (qX_mul_self h)

lemma qi_inv (a : Fin N) : (qi a)⁻¹ = qi a ^ 3 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', qi_pow_four])

lemma qK_inv {a b : Fin N} (h : a < b) : (qK a b h)⁻¹ = qK a b h ^ 7 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', qK_pow_eight])

lemma comm_ii (a b : Fin N) : Commute (qi a) (qi b) := by
  rcases eq_or_ne a b with rfl | hab
  · exact Commute.refl _
  · simpa [Commute, SemiconjBy, cls_of] using cls_eq_of_rel (Rel.r4 (n := N) a b hab)

lemma comm_iX {a b c : Fin N} (h : b < c) (hb : a ≠ b) (hc : a ≠ c) :
    Commute (qi a) (qX b c h) := by
  simpa [Commute, SemiconjBy, cls_of] using cls_eq_of_rel (Rel.r5 (n := N) a b c h hb hc)

lemma comm_iK {a b c : Fin N} (h : b < c) (hb : a ≠ b) (hc : a ≠ c) :
    Commute (qi a) (qK b c h) := by
  simpa [Commute, SemiconjBy, cls_of] using cls_eq_of_rel (Rel.r6 (n := N) a b c h hb hc)

lemma comm_XX {a b c d : Fin N} (h : a < b) (h' : c < d) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c)
    (h4 : b ≠ d) : Commute (qX a b h) (qX c d h') := by
  simpa [Commute, SemiconjBy, cls_of] using
    cls_eq_of_rel (Rel.r7 (n := N) a b c d h h' h1 h2 h3 h4)

lemma comm_XK {a b c d : Fin N} (h : a < b) (h' : c < d) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c)
    (h4 : b ≠ d) : Commute (qX a b h) (qK c d h') := by
  simpa [Commute, SemiconjBy, cls_of] using
    cls_eq_of_rel (Rel.r8 (n := N) a b c d h h' h1 h2 h3 h4)

lemma comm_KK {a b c d : Fin N} (h : a < b) (h' : c < d) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c)
    (h4 : b ≠ d) : Commute (qK a b h) (qK c d h') := by
  simpa [Commute, SemiconjBy, cls_of] using
    cls_eq_of_rel (Rel.r9 (n := N) a b c d h h' h1 h2 h3 h4)

lemma q_r10 {j k : Fin N} (h : j < k) : qi k * qX j k h = qX j k h * qi j := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r10 (n := N) j k h)

lemma q_r11 {j k l : Fin N} (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    qX k l h2 * qX j k h1 = qX j k h1 * qX j l h3 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r11 (n := N) j k l h1 h2 h3)

lemma q_r11' {j k l : Fin N} (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    qX j l h3 * qX k l h2 = qX k l h2 * qX j k h1 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r11' (n := N) j k l h1 h2 h3)

lemma q_r12 {j k l : Fin N} (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    qK k l h2 * qX j k h1 = qX j k h1 * qK j l h3 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r12 (n := N) j k l h1 h2 h3)

lemma q_r12' {j k l : Fin N} (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    qK j l h3 * qX k l h2 = qX k l h2 * qK j k h1 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r12' (n := N) j k l h1 h2 h3)

lemma q_r13 {j k : Fin N} (h : j < k) : qK j k h * qi k ^ 2 = qX j k h * qK j k h := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r13 (n := N) j k h)

lemma q_r14 {j k : Fin N} (h : j < k) :
    qK j k h * qi k ^ 3 = qi k * qK j k h * qi k * qK j k h := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r14 (n := N) j k h)

lemma q_r15 {j k : Fin N} (h : j < k) :
    qK j k h * qi j * qi k = qi j * qi k * qK j k h := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r15 (n := N) j k h)

lemma q_r16 {j k : Fin N} (h : j < k) : qK j k h ^ 2 * qi j * qi k = 1 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r16 (n := N) j k h)

lemma q_r17 {j k l m : Fin N} (h1 : j < k) (h2 : l < m) (h3 : j < l) (h4 : k < m) (h5 : k ≠ l) :
    qK j k h1 * qK l m h2 * qK j l h3 * qK k m h4 =
      qK j l h3 * qK k m h4 * qK j k h1 * qK l m h2 := by
  simpa [cls_of] using cls_eq_of_rel (Rel.r17 (n := N) j k l m h1 h2 h3 h4 h5)

/-! ### Consequences -/

/-- `K` commutes with `i_[j] i_[k]` (relation 15). -/
lemma comm_K_ii {j k : Fin N} (h : j < k) : Commute (qK j k h) (qi j * qi k) := by
  have := q_r15 h
  simp only [Commute, SemiconjBy, ← mul_assoc]; exact this

/-- `K⁷ = K i_[j] i_[k]` (relations 3 and 16). -/
lemma qK7_eq {j k : Fin N} (h : j < k) : qK j k h ^ 7 = qK j k h * qi j * qi k := by
  rw [← qK_inv]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mul_assoc, ← mul_assoc, ← sq, q_r16]

/-- `K² = (i_[j] i_[k])⁻¹`. -/
lemma qK_sq_mul {j k : Fin N} (h : j < k) : qK j k h ^ 2 * (qi j * qi k) = 1 := by
  rw [← mul_assoc]; exact q_r16 h

lemma swap_of_sq {x y z : Q N} (hx : x * x = 1) (h : y * x = x * z) : x * y = z * x := by
  calc x * y = x * (y * x) * x := by rw [mul_assoc, mul_assoc, hx, mul_one]
    _ = z * x := by rw [h, ← mul_assoc, hx, one_mul]

/-- `X_[j,k]` swaps the indices of `i`. -/
lemma conjX_i {α β : Fin N} (h : α < β) (a : Fin N) :
    qX α β h * qi a = qi (Equiv.swap α β a) * qX α β h := by
  rcases eq_or_ne a α with rfl | ha
  · rw [Equiv.swap_apply_left]
    exact swap_of_sq (qX_mul_self h) (swap_of_sq (qX_mul_self h) (q_r10 h)).symm
  rcases eq_or_ne a β with rfl | hb
  · rw [Equiv.swap_apply_right]
    exact swap_of_sq (qX_mul_self h) (q_r10 h)
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact ((comm_iX h ha hb).eq).symm

/-! `X_[α,β]` swaps the indices of `K`, when this keeps them in order. -/

lemma conjX_K_αb {α β b : Fin N} (h : α < β) (hb : β < b) :
    qX α β h * qK α b (h.trans hb) = qK β b hb * qX α β h := (q_r12 h hb _).symm

lemma conjX_K_βb {α β b : Fin N} (h : α < β) (hb : β < b) :
    qX α β h * qK β b hb = qK α b (h.trans hb) * qX α β h :=
  swap_of_sq (qX_mul_self h) (q_r12 h hb _)

lemma conjX_K_aα {α β a : Fin N} (h : α < β) (ha : a < α) :
    qX α β h * qK a α ha = qK a β (ha.trans h) * qX α β h := (q_r12' ha h _).symm

lemma conjX_K_aβ {α β a : Fin N} (h : α < β) (ha : a < α) :
    qX α β h * qK a β (ha.trans h) = qK a α ha * qX α β h :=
  swap_of_sq (qX_mul_self h) (q_r12' ha h _)

/-- `K⁷ i_[k]² = X K⁷` (the inverse form of relation 13). -/
lemma qK7_i2 {j k : Fin N} (h : j < k) : qK j k h ^ 7 * qi k ^ 2 = qX j k h * qK j k h ^ 7 := by
  have h13 := q_r13 h
  have hK : qK j k h ^ 7 * qK j k h = 1 := by rw [← pow_succ, qK_pow_eight]
  have hK' : qK j k h * qK j k h ^ 7 = 1 := by rw [← pow_succ', qK_pow_eight]
  -- K⁷ i² = K⁷ i² K K⁷ ... use K i² = X K, so i² = K⁷ X K
  have hi2 : qi k ^ 2 = qK j k h ^ 7 * qX j k h * qK j k h := by
    rw [mul_assoc, ← h13, ← mul_assoc, hK, one_mul]
  -- K² = (i_j i_k)⁻¹ and X commutes with i_j i_k
  have hXii : qX j k h * (qi j * qi k) = qi j * qi k * qX j k h := by
    rw [← mul_assoc, conjX_i h j, mul_assoc, conjX_i h k, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← mul_assoc, (comm_ii k j).eq]
  have hK2 := qK_sq_mul h
  rw [hi2]
  -- K⁷ K⁷ X K = X K⁷  ⟸  K⁶ X K = X K⁷; K⁶ = (K²)³ = (i_j i_k)⁻³ = i_j i_k (as (ii)⁴ = 1)
  have hK6 : qK j k h ^ 14 = qi j * qi k := by
    have hii4 : (qi j * qi k) ^ 4 = 1 := by
      rw [((comm_ii j k).mul_pow 4), qi_pow_four, qi_pow_four, one_mul]
    have e : qK j k h ^ 14 * (qi j * qi k) ^ 7 = 1 := by
      rw [show qK j k h ^ 14 = (qK j k h ^ 2) ^ 7 by rw [← pow_mul]]
      rw [← ((comm_K_ii h).pow_left 2).mul_pow, hK2, one_pow]
    have e2 : (qi j * qi k) ^ 7 = (qi j * qi k) ^ 3 := by
      rw [show 7 = 4 + 3 from rfl, pow_add, hii4, one_mul]
    rw [e2] at e
    have := eq_inv_of_mul_eq_one_left e
    rw [this]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← pow_succ', hii4]
  calc qK j k h ^ 7 * (qK j k h ^ 7 * qX j k h * qK j k h)
      = qK j k h ^ 14 * qX j k h * qK j k h := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add]
    _ = qX j k h * (qi j * qi k) * qK j k h := by rw [hK6, hXii]
    _ = qX j k h * qK j k h ^ 7 := by
        rw [qK7_eq h, mul_assoc (qX j k h), ← (comm_K_ii h).eq]; simp only [mul_assoc]

end Gaussian

namespace Gaussian

variable {N : ℕ}

lemma conjX_i_pow {α β : Fin N} (h : α < β) (a : Fin N) (e : ℕ) :
    qX α β h * qi a ^ e = qi (Equiv.swap α β a) ^ e * qX α β h := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, conjX_i, ← mul_assoc, ← pow_succ]

lemma qX_r11_inv {j k l : Fin N} (h1 : j < k) (h2 : k < l) (h3 : j < l) :
    qX j k h1 * qX k l h2 = qX j l h3 * qX j k h1 := by
  have := congrArg (·⁻¹) (q_r11 h1 h2 h3)
  simpa only [mul_inv_rev, qX_inv] using this

/-- `X_[α,L] X_[m,L] = X_[m,L] X_[m,α]` for `m < α < L`. -/
lemma qX_braid {m α l : Fin N} (h1 : m < α) (h2 : α < l) :
    qX α l h2 * qX m l (h1.trans h2) = qX m l (h1.trans h2) * qX m α h1 := by
  have hA := qX_mul_self (h1.trans h2)
  have hB := qX_mul_self h2
  have e1 := q_r11' h1 h2 (h1.trans h2)
  have e2 := q_r11 h1 h2 (h1.trans h2)
  -- B = A B C
  have hB' : qX α l h2 = qX m l (h1.trans h2) * qX α l h2 * qX m α h1 := by
    rw [mul_assoc, ← e1, ← mul_assoc, hA, one_mul]
  calc qX α l h2 * qX m l (h1.trans h2)
      = qX m l (h1.trans h2) * qX α l h2 * (qX m α h1 * qX m l (h1.trans h2)) := by
        conv_lhs => rw [hB']
        simp only [mul_assoc]
    _ = qX m l (h1.trans h2) * qX α l h2 * (qX α l h2 * qX m α h1) := by rw [e2]
    _ = qX m l (h1.trans h2) * qX m α h1 := by
        rw [mul_assoc, ← mul_assoc (qX α l h2), hB, one_mul]

end Gaussian

namespace Gaussian

variable {N : ℕ}

/-- `K⁷ i_[j] = i_[j] i_[ℓ] X K⁷ i_[ℓ]` (the paper's relation (case 1.4b)). -/
lemma qK7_i_j {j l : Fin N} (h : j < l) :
    qK j l h ^ 7 * qi j = qi j * qi l * qX j l h * (qK j l h ^ 7 * qi l) := by
  have e1 : qi j = qi j * qi l * qi l ^ 3 := by
    rw [mul_assoc, ← pow_succ', qi_pow_four, mul_one]
  have hc := ((comm_K_ii h).pow_left 7).eq
  calc qK j l h ^ 7 * qi j = qK j l h ^ 7 * (qi j * qi l) * qi l ^ 3 := by
        conv_lhs => rw [e1]
        simp only [mul_assoc]
    _ = qi j * qi l * (qK j l h ^ 7 * qi l ^ 2) * qi l := by
        rw [hc, show qi l ^ 3 = qi l ^ 2 * qi l from pow_succ _ 2]; simp only [mul_assoc]
    _ = qi j * qi l * qX j l h * (qK j l h ^ 7 * qi l) := by
        rw [qK7_i2]; simp only [mul_assoc]

end Gaussian

namespace Gaussian

variable {N : ℕ}

/-- `K⁷ i_[ℓ] K = i_[ℓ]³ X K⁷ i_[ℓ]` (the paper's relation (case 2.2.1b), from relation 14). -/
lemma qK7_i_K {j l : Fin N} (h : j < l) :
    qK j l h ^ 7 * qi l * qK j l h = qi l ^ 3 * qX j l h * (qK j l h ^ 7 * qi l) := by
  have h14 := q_r14 h
  have hK : qK j l h ^ 7 * qK j l h = 1 := by rw [← pow_succ, qK_pow_eight]
  have hi : qi l * qi l ^ 3 = 1 := by rw [← pow_succ', qi_pow_four]
  -- from K i³ = i K i K: K⁷ i K = i³ K⁷ i³
  have e : qK j l h ^ 7 * qi l * qK j l h = qi l ^ 3 * qK j l h ^ 7 * qi l ^ 3 := by
    have e1 : qi l ^ 3 = qK j l h ^ 7 * qi l * qK j l h * qi l * qK j l h := by
      calc qi l ^ 3 = qK j l h ^ 7 * (qK j l h * qi l ^ 3) := by rw [← mul_assoc, hK, one_mul]
        _ = _ := by rw [h14]; simp only [mul_assoc]
    -- multiply e1 on the right by K⁷ i³
    calc qK j l h ^ 7 * qi l * qK j l h
        = qK j l h ^ 7 * qi l * qK j l h * (qi l * qK j l h * qK j l h ^ 7 * qi l ^ 3) := by
          rw [show qi l * qK j l h * qK j l h ^ 7 * qi l ^ 3 = 1 by
            rw [mul_assoc (qi l), ← pow_succ', qK_pow_eight, mul_one, hi], mul_one]
      _ = (qK j l h ^ 7 * qi l * qK j l h * qi l * qK j l h) * qK j l h ^ 7 * qi l ^ 3 := by
          simp only [mul_assoc]
      _ = qi l ^ 3 * qK j l h ^ 7 * qi l ^ 3 := by rw [← e1]
  rw [e, mul_assoc, mul_assoc (qi l ^ 3)]
  congr 1
  rw [pow_succ (qi l) 2, ← mul_assoc, qK7_i2, mul_assoc]

end Gaussian

namespace Gaussian

variable {N : ℕ}

/-- `K⁷ X = i_[k]² K⁷` (inverse of relation 13). -/
lemma qK7_X {j k : Fin N} (h : j < k) : qK j k h ^ 7 * qX j k h = qi k ^ 2 * qK j k h ^ 7 := by
  have hK : qK j k h ^ 7 * qK j k h = 1 := by rw [← pow_succ, qK_pow_eight]
  have hK' : qK j k h * qK j k h ^ 7 = 1 := by rw [← pow_succ', qK_pow_eight]
  calc qK j k h ^ 7 * qX j k h = qK j k h ^ 7 * (qX j k h * qK j k h) * qK j k h ^ 7 := by
        rw [mul_assoc, mul_assoc, hK', mul_one]
    _ = qi k ^ 2 * qK j k h ^ 7 := by rw [← q_r13, ← mul_assoc, hK, one_mul]

/-- `K⁷ i_[k] X = (i_[k]² i_[j] i_[k] X) K⁷ i_[k]` (the paper's relation (case 3.2.2.3)). -/
lemma qK7_i_X {j k : Fin N} (h : j < k) :
    qK j k h ^ 7 * qi k * qX j k h =
      qi k ^ 2 * qi j * qi k * qX j k h * (qK j k h ^ 7 * qi k) := by
  rw [mul_assoc, q_r10, ← mul_assoc, qK7_X, mul_assoc, qK7_i_j]
  simp only [mul_assoc]

/-- The relation behind the paper's (case 3.2.2.2.1): with `W = K†_[α,ℓ] K†_[j,β] K†_[β,ℓ] K†_[j,α]`,
`W` commutes with `X_[α,β]` (from relation 17 and the conjugation relations 12, 12'). -/
lemma W_comm {j α β l : Fin N} (hjα : j < α) (h : α < β) (hβl : β < l) :
    qX α β h * (qK α l (h.trans hβl) ^ 7 * qK j β (hjα.trans h) ^ 7 * qK β l hβl ^ 7 *
      qK j α hjα ^ 7) =
    (qK α l (h.trans hβl) ^ 7 * qK j β (hjα.trans h) ^ 7 * qK β l hβl ^ 7 *
      qK j α hjα ^ 7) * qX α β h := by
  have c1 : SemiconjBy (qX α β h) (qK α l (h.trans hβl) ^ 7) (qK β l hβl ^ 7) :=
    SemiconjBy.pow_right (conjX_K_αb h hβl) 7
  have c2 : SemiconjBy (qX α β h) (qK j β (hjα.trans h) ^ 7) (qK j α hjα ^ 7) :=
    SemiconjBy.pow_right (conjX_K_aβ h hjα) 7
  have c3 : SemiconjBy (qX α β h) (qK β l hβl ^ 7) (qK α l (h.trans hβl) ^ 7) :=
    SemiconjBy.pow_right (conjX_K_βb h hβl) 7
  have c4 : SemiconjBy (qX α β h) (qK j α hjα ^ 7) (qK j β (hjα.trans h) ^ 7) :=
    SemiconjBy.pow_right (conjX_K_aα h hjα) 7
  have hc := ((c1.mul_right c2).mul_right c3).mul_right c4
  have h17 := q_r17 hjα hβl (hjα.trans h) (h.trans hβl) (ne_of_lt h)
  have hinv := congrArg (·⁻¹) h17
  simp only [mul_inv_rev, qK_inv] at hinv
  -- hinv : K_αl⁷ K_jβ⁷ K_βl⁷ K_jα⁷ = K_βl⁷ K_jα⁷ K_αl⁷ K_jβ⁷
  have e : qK β l hβl ^ 7 * qK j α hjα ^ 7 * qK α l (h.trans hβl) ^ 7 * qK j β (hjα.trans h) ^ 7 =
      qK α l (h.trans hβl) ^ 7 * qK j β (hjα.trans h) ^ 7 * qK β l hβl ^ 7 * qK j α hjα ^ 7 := by
    simp only [mul_assoc]; exact hinv.symm
  have := hc.eq
  rw [e] at this
  exact this

end Gaussian

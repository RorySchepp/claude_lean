import Proof.Synthesis.Pivot

/-!
# Proof/MainLemma/Arith

Arithmetic in `ℤ[i]` used by the case analysis of the Schreier step: congruences modulo
`γ² = 2i` (which decide the exponent `q` of a syllable) and modulo `γ³` (Lemma 2.3: an odd
Gaussian integer is congruent to a power of `i` modulo `γ³`).
-/

namespace Gaussian

open Complex

/-- Congruence modulo `γ²`. -/
def Cong (w₁ w₂ : ℂ) : Prop := (w₁ - w₂) / γ ^ 2 ∈ ZI

macro "zi_ring" : tactic =>
  `(tactic| (push_cast; ring_nf; (try simp only [I_sq, I_pow_three, I_pow_four]); (try ring_nf)))

lemma div_γ_sq_intCoord (p q : ℤ) : (p + q * I : ℂ) / γ ^ 2 ∈ ZI ↔ 2 ∣ p ∧ 2 ∣ q := by
  rw [div_γ_sq_mem_ZI_iff, div_two_mem_ZI]

lemma γ_cube : γ ^ 3 = -2 + 2 * I := by
  simp only [γ]; ring_nf; simp only [I_sq, I_pow_three]; ring

lemma div_γ_cube_intCoord (p q : ℤ) : (p + q * I : ℂ) / γ ^ 3 ∈ ZI ↔ 4 ∣ p + q ∧ 4 ∣ q - p := by
  have hγ : γ ^ 3 ≠ 0 := pow_ne_zero _ γ_ne_zero
  rw [mem_ZI]
  constructor
  · rintro ⟨c, d, h⟩
    rw [div_eq_iff hγ, γ_cube] at h
    have h' : (p + q * I : ℂ) = ((-2 * c - 2 * d : ℤ) : ℂ) + ((2 * c - 2 * d : ℤ) : ℂ) * I := by
      rw [h]; zi_ring
    obtain ⟨h1, h2⟩ := intCoord_inj.1 h'
    exact ⟨⟨-d, by omega⟩, ⟨c, by omega⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    refine ⟨t, -s, ?_⟩
    rw [div_eq_iff hγ, γ_cube]
    have hp : (p : ℂ) = ((2 * s - 2 * t : ℤ) : ℂ) := by congr 1; omega
    have hq : (q : ℂ) = ((2 * s + 2 * t : ℤ) : ℂ) := by congr 1; omega
    rw [hp, hq]; zi_ring

lemma isOdd_div_γ_intCoord (p q : ℤ) :
    IsOdd ((p + q * I : ℂ) / γ) ↔ 2 ∣ p + q ∧ ¬ (2 ∣ p ∧ 2 ∣ q) := by
  unfold IsOdd; rw [div_div, ← sq, intCoord_div_γ_mem_ZI, div_γ_sq_intCoord]

lemma not_isOdd_iff {z : ℂ} (hz : z ∈ ZI) : ¬ IsOdd z ↔ z / γ ∈ ZI := by
  simp [IsOdd, hz]

lemma isOdd_of_ZI {z : ℂ} (hz : z ∈ ZI) (h : z / γ ∉ ZI) : IsOdd z := ⟨hz, h⟩

lemma Cong.symm {w₁ w₂ : ℂ} (h : Cong w₁ w₂) : Cong w₂ w₁ := by
  have := Subring.neg_mem _ h
  unfold Cong; convert this using 1; ring

lemma Cong.trans {w₁ w₂ w₃ : ℂ} (h : Cong w₁ w₂) (h' : Cong w₂ w₃) : Cong w₁ w₃ := by
  have := Subring.add_mem _ h h'
  unfold Cong; convert this using 1; ring

lemma Cong.refl (w : ℂ) : Cong w w := by simp [Cong]

lemma Cong.mul_I {w₁ w₂ : ℂ} (h : Cong w₁ w₂) : Cong (I * w₁) (I * w₂) := by
  have := ZI.mul_mem I_mem_ZI h
  unfold Cong; convert this using 1; ring

lemma not_cong_I_mul {w : ℂ} (hw : IsOdd w) : ¬ Cong (I * w) w := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 hw.1
  have ha := (isOdd_intCoord a b).1 hw
  have e : I * (a + b * I) - (a + b * I) = ((-b - a : ℤ) : ℂ) + ((a - b : ℤ) : ℂ) * I := by zi_ring
  unfold Cong; rw [e, div_γ_sq_intCoord]; omega

lemma cong_or_cong_I {w₁ w₂ : ℂ} (h₁ : IsOdd w₁) (h₂ : IsOdd w₂) :
    Cong w₁ w₂ ∨ Cong (I * w₁) w₂ := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 h₁.1
  obtain ⟨c, d, rfl⟩ := mem_ZI.1 h₂.1
  have ha := (isOdd_intCoord a b).1 h₁
  have hc := (isOdd_intCoord c d).1 h₂
  have e1 : (a + b * I : ℂ) - (c + d * I) = ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * I := by zi_ring
  have e2 : I * (a + b * I) - (c + d * I) = ((-b - c : ℤ) : ℂ) + ((a - d : ℤ) : ℂ) * I := by
    zi_ring
  unfold Cong; rw [e1, e2, div_γ_sq_intCoord, div_γ_sq_intCoord]; omega

lemma cong_I_left_iff {w₁ w₂ : ℂ} (h₁ : IsOdd w₁) (h₂ : IsOdd w₂) :
    Cong (I * w₁) w₂ ↔ ¬ Cong w₁ w₂ := by
  refine ⟨fun h h' => not_cong_I_mul h₁ (h.trans h'.symm), fun h => ?_⟩
  rcases cong_or_cong_I h₁ h₂ with h' | h'
  · exact absurd h' h
  · exact h'

lemma cong_I_right_iff {w₁ w₂ : ℂ} (h₁ : IsOdd w₁) (h₂ : IsOdd w₂) :
    Cong w₁ (I * w₂) ↔ ¬ Cong w₁ w₂ := by
  rw [show Cong w₁ (I * w₂) ↔ Cong (I * w₂) w₁ from ⟨Cong.symm, Cong.symm⟩,
    cong_I_left_iff h₂ h₁]
  exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

/-- Row operation on two odd entries with `q = 1` (case `K_[0,1]`, `(j,ℓ) = (0,1)`). -/
lemma K_odd_odd {w₀ w₁ : ℂ} (h₀ : IsOdd w₀) (h₁ : IsOdd w₁) (hq : ¬ Cong w₀ w₁) :
    IsOdd ((w₀ + w₁) / γ) ∧ IsOdd ((w₀ - w₁) / γ) ∧ ¬ Cong ((w₀ + w₁) / γ) ((w₀ - w₁) / γ) := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 h₀.1
  obtain ⟨c, d, rfl⟩ := mem_ZI.1 h₁.1
  have ha := (isOdd_intCoord a b).1 h₀
  have hc := (isOdd_intCoord c d).1 h₁
  unfold Cong at hq ⊢
  have e1 : (a + b * I : ℂ) - (c + d * I) = ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * I := by zi_ring
  have e2 : (a + b * I : ℂ) + (c + d * I) = ((a + c : ℤ) : ℂ) + ((b + d : ℤ) : ℂ) * I := by zi_ring
  have e3 : ((a + b * I : ℂ) + (c + d * I)) / γ - ((a + b * I : ℂ) - (c + d * I)) / γ =
      (((2 * c : ℤ) : ℂ) + ((2 * d : ℤ) : ℂ) * I) / γ := by push_cast; ring
  rw [e1, div_γ_sq_intCoord] at hq
  rw [e3, div_div, ← pow_succ', e1, e2, isOdd_div_γ_intCoord, isOdd_div_γ_intCoord,
    div_γ_cube_intCoord]
  omega

/-- Row operation with exactly one odd entry (retrograde `K_[0,1]`). -/
lemma K_odd_even {w₀ w₁ : ℂ} (h₀ : IsOdd w₀) (h₁ : w₁ ∈ ZI) (h₁' : w₁ / γ ∈ ZI) :
    IsOdd (w₀ + w₁) ∧ IsOdd (w₀ - w₁) ∧ Cong (w₀ + w₁) (w₀ - w₁) := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 h₀.1
  obtain ⟨c, d, rfl⟩ := mem_ZI.1 h₁
  have ha := (isOdd_intCoord a b).1 h₀
  rw [intCoord_div_γ_mem_ZI] at h₁'
  unfold Cong
  have e1 : (a + b * I : ℂ) - (c + d * I) = ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * I := by zi_ring
  have e2 : (a + b * I : ℂ) + (c + d * I) = ((a + c : ℤ) : ℂ) + ((b + d : ℤ) : ℂ) * I := by zi_ring
  have e3 : (a + b * I : ℂ) + (c + d * I) - ((a + b * I : ℂ) - (c + d * I)) =
      ((2 * c : ℤ) : ℂ) + ((2 * d : ℤ) : ℂ) * I := by push_cast; ring
  rw [e3, e1, e2, isOdd_intCoord, isOdd_intCoord, div_γ_sq_intCoord]
  omega

lemma K_even_odd {w₀ w₁ : ℂ} (h₀ : w₀ ∈ ZI) (h₀' : w₀ / γ ∈ ZI) (h₁ : IsOdd w₁) :
    IsOdd (w₀ + w₁) ∧ IsOdd (w₀ - w₁) ∧ Cong (w₀ + w₁) (w₀ - w₁) := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 h₀
  obtain ⟨c, d, rfl⟩ := mem_ZI.1 h₁.1
  have hc := (isOdd_intCoord c d).1 h₁
  rw [intCoord_div_γ_mem_ZI] at h₀'
  unfold Cong
  have e1 : (a + b * I : ℂ) - (c + d * I) = ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * I := by zi_ring
  have e2 : (a + b * I : ℂ) + (c + d * I) = ((a + c : ℤ) : ℂ) + ((b + d : ℤ) : ℂ) * I := by zi_ring
  have e3 : (a + b * I : ℂ) + (c + d * I) - ((a + b * I : ℂ) - (c + d * I)) =
      ((2 * c : ℤ) : ℂ) + ((2 * d : ℤ) : ℂ) * I := by push_cast; ring
  rw [e3, e1, e2, isOdd_intCoord, isOdd_intCoord, div_γ_sq_intCoord]
  omega

/-- Row operation on two even entries. -/
lemma K_even_even {w₀ w₁ : ℂ} (h₀ : w₀ ∈ ZI) (h₀' : w₀ / γ ∈ ZI) (h₁ : w₁ ∈ ZI)
    (h₁' : w₁ / γ ∈ ZI) :
    (w₀ + w₁) / γ ∈ ZI ∧ (w₀ - w₁) / γ ∈ ZI ∧
      (IsOdd ((w₀ + w₁) / γ) ↔ IsOdd ((w₀ - w₁) / γ)) ∧ Cong ((w₀ + w₁) / γ) ((w₀ - w₁) / γ) := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 h₀
  obtain ⟨c, d, rfl⟩ := mem_ZI.1 h₁
  rw [intCoord_div_γ_mem_ZI] at h₀' h₁'
  unfold Cong
  have e1 : (a + b * I : ℂ) - (c + d * I) = ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * I := by zi_ring
  have e2 : (a + b * I : ℂ) + (c + d * I) = ((a + c : ℤ) : ℂ) + ((b + d : ℤ) : ℂ) * I := by zi_ring
  have e3 : ((a + b * I : ℂ) + (c + d * I)) / γ - ((a + b * I : ℂ) - (c + d * I)) / γ =
      (((2 * c : ℤ) : ℂ) + ((2 * d : ℤ) : ℂ) * I) / γ := by push_cast; ring
  rw [e3, div_div, ← pow_succ', e1, e2, isOdd_div_γ_intCoord, isOdd_div_γ_intCoord,
    div_γ_cube_intCoord, intCoord_div_γ_mem_ZI, intCoord_div_γ_mem_ZI]
  omega

/-- **Lemma 2.3.** An odd Gaussian integer is `≡ iᵉ (mod γ³)`; equivalently some
`i^e w ≡ 1`. -/
lemma exists_I_pow_mul_cong_one {w : ℂ} (hw : IsOdd w) : ∃ e : ℕ, (I ^ e * w - 1) / γ ^ 3 ∈ ZI := by
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 hw.1
  have ha := (isOdd_intCoord a b).1 hw
  have e0 : I ^ 0 * (a + b * I) - 1 = ((a - 1 : ℤ) : ℂ) + ((b : ℤ) : ℂ) * I := by zi_ring
  have e1 : I ^ 1 * (a + b * I) - 1 = ((-b - 1 : ℤ) : ℂ) + ((a : ℤ) : ℂ) * I := by zi_ring
  have e2 : I ^ 2 * (a + b * I) - 1 = ((-a - 1 : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * I := by zi_ring
  have e3 : I ^ 3 * (a + b * I) - 1 = ((b - 1 : ℤ) : ℂ) + ((-a : ℤ) : ℂ) * I := by zi_ring
  have : (4 ∣ a - 1 + b ∧ 4 ∣ b - (a - 1)) ∨ (4 ∣ -b - 1 + a ∧ 4 ∣ a - (-b - 1)) ∨
      (4 ∣ -a - 1 + -b ∧ 4 ∣ -b - (-a - 1)) ∨ (4 ∣ b - 1 + -a ∧ 4 ∣ -a - (b - 1)) := by omega
  rcases this with h | h | h | h
  · exact ⟨0, by rw [e0, div_γ_cube_intCoord]; exact h⟩
  · exact ⟨1, by rw [e1, div_γ_cube_intCoord]; exact h⟩
  · exact ⟨2, by rw [e2, div_γ_cube_intCoord]; exact h⟩
  · exact ⟨3, by rw [e3, div_γ_cube_intCoord]; exact h⟩

lemma cong_of_cong_one {w₁ w₂ : ℂ} (h₁ : (w₁ - 1) / γ ^ 3 ∈ ZI) (h₂ : (w₂ - 1) / γ ^ 3 ∈ ZI) :
    Cong w₁ w₂ := by
  have := ZI.mul_mem γ_mem_ZI (Subring.sub_mem _ h₁ h₂)
  unfold Cong; convert this using 1
  field_simp [γ_ne_zero]; ring

end Gaussian

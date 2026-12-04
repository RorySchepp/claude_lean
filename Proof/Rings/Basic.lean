import Statement

/-!
# Proof/Rings

§2.1 Rings: Gaussian integers, parity mod γ = 1+i, dyadic fractions D[i], least
denominator exponents.

Elements of `ℤ[i] ⊆ ℂ` are handled through their integer coordinates `a + b i`.
-/

namespace Gaussian

open Complex

/-! ### `ℤ[i]` -/

lemma mem_ZI {x : ℂ} : x ∈ ZI ↔ ∃ a b : ℤ, x = a + b * I := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.re, z.im, GaussianInt.toComplex_def z⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, b⟩, GaussianInt.toComplex_def' a b⟩

lemma intCoord_inj {a b c d : ℤ} : (a + b * I : ℂ) = c + d * I ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma intCoord_mem_ZI (a b : ℤ) : (a + b * I : ℂ) ∈ ZI := mem_ZI.2 ⟨a, b, rfl⟩

lemma I_mem_ZI : I ∈ ZI := mem_ZI.2 ⟨0, 1, by simp⟩

lemma γ_mem_ZI : γ ∈ ZI := mem_ZI.2 ⟨1, 1, by simp [γ]⟩

lemma γ_ne_zero : γ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [γ] at this

lemma γ_sq : γ ^ 2 = 2 * I := by
  simp only [γ, sq, add_mul, mul_add, one_mul, mul_one, I_mul_I]; ring

lemma normSq_γ : normSq γ = 2 := by simp [γ, normSq_apply]; norm_num

lemma normSq_intCoord (a b : ℤ) : normSq (a + b * I : ℂ) = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  simp [normSq_apply]; ring

/-- Divisibility by `γ` of a Gaussian integer `a + b i`: iff `a + b` is even. -/
lemma intCoord_div_γ_mem_ZI (a b : ℤ) : (a + b * I : ℂ) / γ ∈ ZI ↔ 2 ∣ a + b := by
  rw [mem_ZI]
  constructor
  · rintro ⟨c, d, h⟩
    rw [div_eq_iff γ_ne_zero] at h
    have h' : (a + b * I : ℂ) = ((c - d : ℤ) : ℂ) + ((c + d : ℤ) : ℂ) * I := by
      rw [h]; push_cast; simp only [γ]; ring_nf; rw [I_sq]; ring
    obtain ⟨h1, h2⟩ := intCoord_inj.1 h'
    exact ⟨c, by omega⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, b - c, ?_⟩
    rw [div_eq_iff γ_ne_zero]
    have : (a : ℂ) = 2 * c - b := by
      have : a = 2 * c - b := by omega
      rw [this]; push_cast; ring
    rw [this]; push_cast; simp only [γ]; ring_nf; rw [I_sq]; ring

lemma isOdd_intCoord (a b : ℤ) : IsOdd (a + b * I) ↔ ¬ 2 ∣ a + b := by
  simp [IsOdd, intCoord_mem_ZI, intCoord_div_γ_mem_ZI]

lemma ZI.mul_mem {x y : ℂ} (hx : x ∈ ZI) (hy : y ∈ ZI) : x * y ∈ ZI := Subring.mul_mem _ hx hy

lemma pow_γ_mul_mem {k j : ℕ} {x : ℂ} (h : γ ^ k * x ∈ ZI) (hkj : k ≤ j) :
    γ ^ j * x ∈ ZI := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [pow_add, mul_comm (γ ^ k), mul_assoc]
  exact ZI.mul_mem (Subring.pow_mem _ γ_mem_ZI _) h

/-! ### `D[i]` -/

lemma half_mem_Di : (1 / 2 : ℂ) ∈ Di := Subring.subset_closure (by simp)

lemma I_mem_Di : I ∈ Di := Subring.subset_closure (by simp)

lemma ZI_le_Di : ZI ≤ Di := by
  intro x hx
  obtain ⟨a, b, rfl⟩ := mem_ZI.1 hx
  exact Subring.add_mem _ (intCast_mem _ _)
    (Subring.mul_mem _ (intCast_mem _ _) I_mem_Di)

lemma inv_one_add_I_mem_Di : (1 + I)⁻¹ ∈ Di := by
  have : (1 + I)⁻¹ = (1 - I) * (1 / 2 : ℂ) := by
    have h : (1 + I) * ((1 - I) * (1 / 2 : ℂ)) = 1 := by ring_nf; rw [I_sq]; ring
    exact (eq_inv_of_mul_eq_one_right h).symm
  rw [this]
  exact Subring.mul_mem _ (Subring.sub_mem _ (Subring.one_mem _) I_mem_Di) half_mem_Di

/-- Every element of `D[i]` has a denominator exponent. -/
lemma exists_pow_γ_mul_mem_ZI {x : ℂ} (hx : x ∈ Di) : ∃ k : ℕ, γ ^ k * x ∈ ZI := by
  let S : Subring ℂ :=
    { carrier := {x | ∃ k : ℕ, γ ^ k * x ∈ ZI}
      mul_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        exact ⟨k + l, by rw [pow_add]; convert ZI.mul_mem hk hl using 1; ring⟩
      one_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        rw [mul_add]
        exact Subring.add_mem _ (pow_γ_mul_mem hk (by omega)) (pow_γ_mul_mem hl (by omega))
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro x ⟨k, hk⟩
        exact ⟨k, by rw [mul_neg]; exact Subring.neg_mem _ hk⟩ }
  have : Di ≤ S := by
    refine Subring.closure_le.2 ?_
    rintro y (rfl | rfl)
    · exact ⟨2, by rw [γ_sq]; convert I_mem_ZI using 1; ring⟩
    · exact ⟨0, by simpa using I_mem_ZI⟩
  exact this hx

/-! ### Least denominator exponents -/

section lde

variable {n : ℕ}

lemma exists_lde_set {v : Fin n → ℂ} (hv : ∀ a, v a ∈ Di) :
    ∃ k : ℕ, ∀ a, γ ^ k * v a ∈ ZI := by
  choose k hk using fun a => exists_pow_γ_mul_mem_ZI (hv a)
  exact ⟨∑ a, k a, fun a => pow_γ_mul_mem (hk a)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩

lemma lde_spec {v : Fin n → ℂ} (hv : ∀ a, v a ∈ Di) (a : Fin n) :
    γ ^ lde v * v a ∈ ZI :=
  Nat.sInf_mem (s := {k : ℕ | ∀ a, γ ^ k * v a ∈ ZI}) (exists_lde_set hv) a

lemma lde_le {v : Fin n → ℂ} {k : ℕ} (h : ∀ a, γ ^ k * v a ∈ ZI) : lde v ≤ k :=
  Nat.sInf_le h

/-- If `k = lde v > 0`, then some entry of `γᵏ v` is odd. -/
lemma exists_odd_of_lde_pos {v : Fin n → ℂ} (hv : ∀ a, v a ∈ Di) (hk : 0 < lde v) :
    ∃ a, IsOdd (γ ^ lde v * v a) := by
  by_contra hcon
  push Not at hcon
  have : lde v ≤ lde v - 1 := by
    refine lde_le fun a => ?_
    have h1 := hcon a
    simp only [IsOdd, lde_spec hv a, true_and, not_not] at h1
    convert h1 using 1
    obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_lt hk
    rw [hk']; simp only [Nat.add_sub_cancel, zero_add]
    rw [pow_succ]; field_simp [γ_ne_zero]
  omega

end lde

end Gaussian

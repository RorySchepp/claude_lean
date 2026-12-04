import Proof.Synthesis.Level

/-!
# Proof/Synthesis

§2.3 Exact synthesis: unit vectors over ℤ[i] (Lemma "lde0" and its corollary), the row
operation, each syllable of Algorithm 2.12 decreases the level, correctness of the
algorithm (Theorem 2.14), and the generation corollary (Corollary 2.11).

Unlike the paper, the generation corollary is derived from Theorem 2.14 rather than from
the column lemma; the column lemma and matrix decomposition lemma are not needed separately.
-/

namespace Gaussian

open Complex Matrix
open scoped Classical

variable {n : ℕ}

/-! ### Small facts about words and generators -/

lemma eval_cons (g : Gen n) (l : List (Gen n)) :
    eval (FreeMonoid.ofList (g :: l)) = g.mat * eval (FreeMonoid.ofList l) := by
  simp only [eval_ofList, List.map_cons, List.prod_cons]

lemma Gen.X'_mat_mul_apply (a b : Fin n) (h : a ≠ b) (N : Matrix (Fin n) (Fin n) ℂ)
    (r c : Fin n) :
    ((Gen.X' a b h).mat * N) r c = if r = a then N b c else if r = b then N a c else N r c := by
  by_cases hab : a < b
  · simp only [Gen.X', hab, ↓reduceDIte]
    rw [Gen.mat, twoLevel_mul_apply _ (ne_of_lt hab)]
    simp [Xmat]
  · have hba : b < a := lt_of_le_of_ne (not_lt.1 hab) h.symm
    simp only [Gen.X', hab, ↓reduceDIte]
    rw [Gen.mat, twoLevel_mul_apply _ (ne_of_lt hba)]
    simp only [Xmat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      zero_mul, one_mul, zero_add, add_zero]
    by_cases h1 : r = a <;> by_cases h2 : r = b <;> simp_all

lemma fixesCol_X' {a b q : Fin n} (h : a ≠ b) (ha : q ≠ a) (hb : q ≠ b) :
    FixesCol (Gen.X' a b h).mat q := by
  unfold Gen.X'
  split_ifs with hab
  · exact fixesCol_twoLevel _ (ne_of_lt hab) ha hb
  · exact fixesCol_twoLevel _ (ne_of_lt (lt_of_le_of_ne (not_lt.1 hab) h.symm)) hb ha

lemma not_isOdd_γ_mul {t : ℂ} (ht : t ∈ ZI) : ¬ IsOdd (γ * t) := by
  rintro ⟨-, h⟩
  rw [mul_div_cancel_left₀ _ γ_ne_zero] at h
  exact h ht

/-! ### Lemma "lde0": unit vectors over `ℤ[i]` -/

lemma int_sq_add_sq_eq_one {x y : ℤ} (h : x ^ 2 + y ^ 2 = 1) :
    (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x + 1), sq_nonneg (x - 1)]
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg (y + 1), sq_nonneg (y - 1)]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> simp_all

/-- A unit vector over `ℤ[i]` has exactly one non-zero entry, and it is a power of `i`
(stated as: some power of `i` times it is `1`). -/
lemma unit_ZI_vector {v : Fin n → ℂ} (hv : ∀ a, v a ∈ ZI) (hunit : ∑ a, normSq (v a) = 1)
    {m : Fin n} (hm : v m ≠ 0) : (∀ a, a ≠ m → v a = 0) ∧ ∃ e : ℕ, I ^ e * v m = 1 := by
  obtain ⟨x, y, hxy⟩ := mem_ZI.1 (hv m)
  have hN : normSq (v m) = ((x ^ 2 + y ^ 2 : ℤ) : ℝ) := by rw [hxy, normSq_intCoord]
  have hge : (1 : ℝ) ≤ normSq (v m) := by
    rw [hN]
    have h0 : x ^ 2 + y ^ 2 ≠ 0 := by
      intro h0
      apply hm
      have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      simp_all
    have hnn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    generalize x ^ 2 + y ^ 2 = N at h0 hnn
    exact_mod_cast (show 1 ≤ N by omega)
  have hsplit := Finset.add_sum_erase Finset.univ (fun a => normSq (v a)) (Finset.mem_univ m)
  rw [hunit] at hsplit
  have hrest_nn : 0 ≤ ∑ a ∈ Finset.univ.erase m, normSq (v a) :=
    Finset.sum_nonneg fun a _ => normSq_nonneg _
  have hrest : ∑ a ∈ Finset.univ.erase m, normSq (v a) = 0 := by linarith
  have hm1 : normSq (v m) = 1 := by linarith
  refine ⟨fun a ha => ?_, ?_⟩
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => normSq_nonneg (v a))).1 hrest a
      (Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩)
    exact normSq_eq_zero.1 this
  · rw [hN] at hm1
    have : x ^ 2 + y ^ 2 = 1 := by exact_mod_cast hm1
    rcases int_sq_add_sq_eq_one this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by rw [hxy]; simp⟩
    · exact ⟨2, by rw [hxy]; simp⟩
    · exact ⟨3, by rw [hxy]; simp⟩
    · exact ⟨1, by rw [hxy]; simp⟩

/-! ### Each syllable decreases the level -/

/-- Base case of Algorithm 2.12 (step 3(a), via Corollary "base case"). -/
lemma level_base {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ U n) {p : Fin n}
    (hp : pivot M = some p) (hk : lde (col M p) = 0) {m : Fin n} (hm : M m p ≠ 0) :
    (∀ _ : m = p, level (eval (FreeMonoid.ofList
        (List.replicate (sInf {e : ℕ | I ^ e * M m p = 1}) (Gen.i m))) * M) < level M) ∧
    (∀ hmp : m ≠ p, level (eval (FreeMonoid.ofList (Gen.X' m p hmp ::
        List.replicate (sInf {e : ℕ | I ^ e * M m p = 1}) (Gen.i m))) * M) < level M) := by
  have hv : ∀ a, col M p a ∈ ZI := fun a => by
    simpa [hk] using lde_spec (v := col M p) (fun a => hM.2 a p) a
  obtain ⟨hzero, hex⟩ := unit_ZI_vector hv (col_normSq_sum hM.1 p) hm
  set e := sInf {e : ℕ | I ^ e * M m p = 1}
  have he : I ^ e * M m p = 1 := Nat.sInf_mem (s := {e : ℕ | I ^ e * M m p = 1}) hex
  have hzero' : ∀ a, a ≠ m → M a p = 0 := hzero
  have hmle : m ≤ p := by
    by_contra h; exact hm (pivot_col_below hM.1 hp (not_le.1 h))
  have hO : eval (FreeMonoid.ofList (List.replicate e (Gen.i m))) = oneLevel (I ^ e) m := by
    rw [eval_replicate, Gen.mat, oneLevel_pow]
  refine ⟨fun hmp => ?_, fun hmp => ?_⟩
  · subst hmp
    rw [hO]
    refine level_lt_of_fix hp (fun q hq => fixesCol_oneLevel _ (ne_of_gt hq)) fun a => ?_
    rw [oneLevel_mul_apply]
    by_cases ha : a = m
    · subst ha; simp [he]
    · simp [ha, hzero' a ha, Matrix.one_apply_ne ha]
  · rw [eval_cons, hO]
    refine level_lt_of_fix hp (fun q hq => (fixesCol_X' hmp (ne_of_gt (lt_of_le_of_lt hmle hq))
      (ne_of_gt hq)).mul (fixesCol_oneLevel _ (ne_of_gt (lt_of_le_of_lt hmle hq)))) fun a => ?_
    rw [mul_assoc, Gen.X'_mat_mul_apply, oneLevel_mul_apply, oneLevel_mul_apply]
    by_cases h1 : a = m
    · subst h1
      simp [Ne.symm hmp, hzero' p (Ne.symm hmp), Matrix.one_apply_ne hmp]
    · by_cases h2 : a = p
      · subst h2; simp [h1, he]
      · simp [h1, h2, oneLevel_mul_apply, hzero' a h1, Matrix.one_apply_ne h2]

lemma IKmat_apply :
    (I • Kmat) 0 0 = γ / 2 ∧ (I • Kmat) 0 1 = γ / 2 ∧ (I • Kmat) 1 0 = γ / 2 ∧
      (I • Kmat) 1 1 = -(γ / 2) := by
  have h : I * (1 + I)⁻¹ = γ / 2 := by
    rw [γ, eq_div_iff (by norm_num), mul_comm, ← mul_assoc]
    field_simp [one_add_I_ne_zero]
    ring_nf; rw [I_sq]; ring
  simp [Kmat, h]

/-- Row-operation case of Algorithm 2.12 (step 3(b), via Lemma "Row operation"). -/
lemma level_row_op {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ U n) {p : Fin n}
    (hp : pivot M = some p) {j l : Fin n}
    (hj : IsOdd (γ ^ lde (col M p) * M j p)) (hl : IsOdd (γ ^ lde (col M p) * M l p))
    (hjl : j < l) (q : ℕ)
    (hq : (γ ^ lde (col M p) * M j p + I ^ q * (γ ^ lde (col M p) * M l p)) / 2 ∈ ZI ∧
      (γ ^ lde (col M p) * M j p - I ^ q * (γ ^ lde (col M p) * M l p)) / 2 ∈ ZI) :
    level (eval (FreeMonoid.ofList
      (List.replicate 7 (Gen.K j l hjl) ++ List.replicate q (Gen.i l))) * M) < level M := by
  set k := lde (col M p)
  have hjl' : j ≠ l := ne_of_lt hjl
  have hle : ∀ a, IsOdd (γ ^ k * M a p) → a ≤ p := fun a ha => by
    by_contra h
    apply ha.ne_zero
    rw [pivot_col_below hM.1 hp (not_le.1 h), mul_zero]
  have hA : eval (FreeMonoid.ofList
      (List.replicate 7 (Gen.K j l hjl) ++ List.replicate q (Gen.i l))) =
      twoLevel (I • Kmat) j l * oneLevel (I ^ q) l := by
    rw [eval_append, eval_replicate, eval_replicate, Gen.mat, Gen.mat, twoLevel_pow _ hjl',
      Kmat_pow_seven, oneLevel_pow]
  rw [hA]
  set tj := (γ ^ k * M j p + I ^ q * (γ ^ k * M l p)) / 2
  set tl := (γ ^ k * M j p - I ^ q * (γ ^ k * M l p)) / 2
  obtain ⟨c00, c01, c10, c11⟩ := IKmat_apply
  have hcol : ∀ a, γ ^ k * (twoLevel (I • Kmat) j l * oneLevel (I ^ q) l * M) a p =
      if a = j then γ * tj else if a = l then γ * tl else γ ^ k * M a p := by
    intro a
    rw [mul_assoc, twoLevel_mul_apply _ hjl', oneLevel_mul_apply, oneLevel_mul_apply,
      c00, c01, c10, c11]
    by_cases h1 : a = j
    · subst h1; simp only [hjl', ite_true, ite_false, tj]; ring
    · by_cases h2 : a = l
      · subst h2
        simp only [h1, hjl', ite_true, ite_false, tl]
        ring
      · simp [h1, h2, oneLevel_mul_apply]
  have hjp := hle j hj
  have hlp := hle l hl
  refine level_lt_of_row_op hp (fun q' hq' => ?_) (fun a => ?_) ⟨j, ?_, ?_⟩ (fun a ha => ?_)
  · exact (fixesCol_twoLevel _ hjl' (ne_of_gt (lt_of_le_of_lt hjp hq'))
      (ne_of_gt (lt_of_le_of_lt hlp hq'))).mul
      (fixesCol_oneLevel _ (ne_of_gt (lt_of_le_of_lt hlp hq')))
  · rw [hcol a]
    split_ifs
    · exact ZI.mul_mem γ_mem_ZI hq.1
    · exact ZI.mul_mem γ_mem_ZI hq.2
    · exact lde_spec (v := col M p) (fun a => hM.2 a p) a
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  · rw [hcol j]; simp only [↓reduceIte]; exact not_isOdd_γ_mul hq.1
  · rw [hcol a] at ha
    split_ifs at ha
    · exact absurd ha (not_isOdd_γ_mul hq.1)
    · exact absurd ha (not_isOdd_γ_mul hq.2)
    · exact ha

/-! ### The algorithm -/

lemma step_eq_none {M : Matrix (Fin n) (Fin n) ℂ} (h : step M = none) : M = 1 := by
  rcases hp : pivot M with _ | p
  · exact (pivot_eq_none_iff M).1 hp
  · simp only [step, hp] at h
    split_ifs at h

/-- Every syllable produced by Algorithm 2.12 strictly decreases the level. -/
lemma level_step {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ U n) {S : List (Gen n)}
    (h : step M = some S) : level (eval (FreeMonoid.ofList S) * M) < level M := by
  rcases hp : pivot M with _ | p
  · simp [step, hp] at h
  have hv : ∀ a, col M p a ∈ Di := fun a => hM.2 a p
  have hunit := col_normSq_sum hM.1 p
  have hev := even_card_odd hv hunit
  simp only [col] at hv hev
  simp only [step, hp] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  · obtain rfl := Option.some.inj h
    exact (level_base hM hp h1 (Finset.mem_filter.1 (Finset.min'_mem _ h2)).2).1 h3
  · obtain rfl := Option.some.inj h
    exact (level_base hM hp h1 (Finset.mem_filter.1 (Finset.min'_mem _ h2)).2).2 h3
  · exfalso
    have hz : ∀ a, M a p = 0 := fun a => by
      by_contra ha; exact h2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
    simp [hz] at hunit
  · obtain rfl := Option.some.inj h
    have hj := (Finset.mem_filter.1 (Finset.min'_mem _ h4)).2
    have hl := (Finset.mem_filter.1 (Finset.mem_of_mem_erase (Finset.min'_mem _ h5))).2
    have hq := row_op_arith hj hl
    simp only [if_pos h7] at hq
    exact level_row_op hM hp hj hl h6 0 hq
  · obtain rfl := Option.some.inj h
    have hj := (Finset.mem_filter.1 (Finset.min'_mem _ h4)).2
    have hl := (Finset.mem_filter.1 (Finset.mem_of_mem_erase (Finset.min'_mem _ h5))).2
    have hq := row_op_arith hj hl
    simp only [if_neg h7] at hq
    exact level_row_op hM hp hj hl h6 1 hq
  · exfalso
    apply h6
    exact lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h5)))
      (Ne.symm (Finset.ne_of_mem_erase (Finset.min'_mem _ h5)))
  · exfalso
    apply h5
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem _ h4)]
    have hpos := Finset.card_pos.2 h4
    obtain ⟨r, hr⟩ : Even (Finset.univ.filter
        fun x => IsOdd ((γ ^ lde fun a => M a p) * M x p)).card := by
      have hk : 0 < lde (col M p) := Nat.pos_of_ne_zero h1
      convert hev hk using 2
      ext x
      exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩,
        fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩⟩
    omega
  · exfalso
    obtain ⟨a, ha⟩ := exists_odd_of_lde_pos hv (Nat.pos_of_ne_zero h1)
    exact h4 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩

/-- **Theorem 2.14.** Algorithm 2.12 terminates on every `M ∈ U_n(D[i])` with an output `G⃗`
such that `⟦G⃗⟧ M = I`. Proof by well-founded induction on the level. -/
lemma synthesize_correct (M : Matrix (Fin n) (Fin n) ℂ) (hM : M ∈ U n) :
    ∃ (fuel : ℕ) (w : List (Gen n)),
      synthesize fuel M = some w ∧ eval (FreeMonoid.ofList w) * M = 1 := by
  suffices ∀ L, ∀ M : Matrix (Fin n) (Fin n) ℂ, M ∈ U n → level M = L →
      ∃ (fuel : ℕ) (w : List (Gen n)),
        synthesize fuel M = some w ∧ eval (FreeMonoid.ofList w) * M = 1 from
    this _ M hM rfl
  intro L
  induction L using WellFoundedLT.induction with
  | _ L ih =>
    intro M hM hL
    rcases hs : step M with _ | S
    · refine ⟨1, [], ?_, ?_⟩
      · simp [synthesize, hs]
      · simp [step_eq_none hs]
    · have hM' : eval (FreeMonoid.ofList S) * M ∈ U n := mul_mem (eval_mem_U _) hM
      obtain ⟨fuel, w, h1, h2⟩ := ih _ (hL ▸ level_step hM hs) _ hM' rfl
      refine ⟨fuel + 1, w ++ S, ?_, ?_⟩
      · simp [synthesize, hs, h1]
      · rw [eval_append, mul_assoc, h2]

end Gaussian

namespace Gaussian.Proof

open Gaussian

theorem generation : Generation := by
  intro n M
  constructor
  · intro hM
    obtain ⟨fuel, w, -, hw⟩ := synthesize_correct M hM
    refine ⟨FreeMonoid.ofList (wordInv w), ?_⟩
    calc eval (FreeMonoid.ofList (wordInv w))
        = eval (FreeMonoid.ofList (wordInv w)) * (eval (FreeMonoid.ofList w) * M) := by
          rw [hw, mul_one]
      _ = M := by rw [← mul_assoc, eval_wordInv_mul, one_mul]
  · rintro ⟨w, rfl⟩
    exact eval_mem_U w

theorem synthesisCorrect : SynthesisCorrect := fun _ M hM => synthesize_correct M hM

end Gaussian.Proof

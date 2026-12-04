import StatementCS3

/-!
# Proof/CS3/Cert

Certificates for derivations from the relations of `CliffordCS(3)`, checked by kernel evaluation.

A derivation of `w ∼ w'` is a list of rewrite steps. The kernel replays them on a word with a
cursor (`Zip`): each step moves the cursor, then replaces the left side of a rule by its right
side (or the reverse) at the cursor. Words are coded as lists of natural numbers, and each step
is one natural number, so the certificate is small and its replay is cheap.

Rules are bundled with their proofs (`VRule`), so a certificate may use, besides the relations
of Figure 2, any equation proved earlier, including by an earlier certificate. Soundness of the
checker (`check`) is proved once, here.

Step code `n`: `n % 2` is the direction (`0`: left to right), `n / 2 % R` the rule, and
`m = n / 2 / R` the cursor move (`m` even: right by `m / 2`; `m` odd: left by `(m + 1) / 2`),
where `R` is the number of rules.
-/

namespace CS3.Cert

/-! ### Coding words -/

/-- The code of a generator. -/
def code : Gen → ℕ
  | .i => 0
  | .K q => 1 + q.val
  | .S q => 4 + q.val
  | .CS01 => 7
  | .CS12 => 8

/-- The generator of a code. -/
def ofCode : ℕ → Gen
  | 0 => .i
  | 1 => .K 0
  | 2 => .K 1
  | 3 => .K 2
  | 4 => .S 0
  | 5 => .S 1
  | 6 => .S 2
  | 7 => .CS01
  | _ => .CS12

lemma ofCode_code (g : Gen) : ofCode (code g) = g := by
  cases g with
  | K q => fin_cases q <;> rfl
  | S q => fin_cases q <;> rfl
  | _ => rfl

/-- The code of a word. -/
def enc (w : FreeMonoid Gen) : List ℕ := w.toList.map code

/-- The word of a code. -/
def dec (l : List ℕ) : FreeMonoid Gen := FreeMonoid.ofList (l.map ofCode)

lemma dec_enc (w : FreeMonoid Gen) : dec (enc w) = w := by
  simp only [dec, enc, List.map_map, Function.comp_def, ofCode_code, List.map_id']

lemma dec_append (l l' : List ℕ) : dec (l ++ l') = dec l * dec l' := by
  simp [dec, FreeMonoid.ofList_append]

/-! ### Rules -/

/-- An equation between words, with its proof. -/
structure VRule where
  l : FreeMonoid Gen
  r : FreeMonoid Gen
  h : RelEquiv l r

/-- The coded sides. -/
def VRule.code (ρ : VRule) : List ℕ × List ℕ := (enc ρ.l, enc ρ.r)

/-! ### The checker -/

/-- A word with a cursor: `left` is stored reversed. -/
structure Zip where
  left : List ℕ
  right : List ℕ

/-- The word. -/
def Zip.toList (z : Zip) : List ℕ := z.left.reverse ++ z.right

/-- Move the cursor right. -/
def moveR : ℕ → Zip → Option Zip
  | 0, z => some z
  | n + 1, ⟨l, a :: r⟩ => moveR n ⟨a :: l, r⟩
  | _ + 1, ⟨_, []⟩ => none

/-- Move the cursor left. -/
def moveL : ℕ → Zip → Option Zip
  | 0, z => some z
  | n + 1, ⟨a :: l, r⟩ => moveL n ⟨l, a :: r⟩
  | _ + 1, ⟨[], _⟩ => none

/-- Remove a prefix. -/
def strip : List ℕ → List ℕ → Option (List ℕ)
  | [], r => some r
  | a :: p, b :: r => if a = b then strip p r else none
  | _ :: _, [] => none

/-- Move the cursor by the coded amount `m`. -/
def move (m : ℕ) (z : Zip) : Option Zip :=
  if m % 2 = 0 then moveR (m / 2) z else moveL ((m + 1) / 2) z

/-- Rewrite at the cursor with the rule `(a, b)`, left to right if `fwd`. -/
def applyRule (fwd : Bool) (ab : List ℕ × List ℕ) (z : Zip) : Option Zip :=
  let a := if fwd then ab.1 else ab.2
  let b := if fwd then ab.2 else ab.1
  (strip a z.right).map fun rest => ⟨z.left, b ++ rest⟩

/-- One step. -/
def step (rules : List (List ℕ × List ℕ)) (z : Zip) (n : ℕ) : Option Zip :=
  (move (n / 2 / rules.length) z).bind fun z' =>
    rules[n / 2 % rules.length]?.bind fun ab => applyRule (n % 2 == 0) ab z'

/-- Replay a certificate. -/
def run (rules : List (List ℕ × List ℕ)) : List ℕ → Zip → Option Zip
  | [], z => some z
  | n :: c, z => (step rules z n).bind (run rules c)

/-! ### Soundness -/

lemma moveR_toList : ∀ (n : ℕ) (z z' : Zip), moveR n z = some z' → z'.toList = z.toList
  | 0, z, z', h => by simp [moveR] at h; rw [h]
  | n + 1, ⟨l, a :: r⟩, z', h => by
    rw [moveR_toList n _ z' h]; simp [Zip.toList]
  | _ + 1, ⟨_, []⟩, _, h => by simp [moveR] at h

lemma moveL_toList : ∀ (n : ℕ) (z z' : Zip), moveL n z = some z' → z'.toList = z.toList
  | 0, z, z', h => by simp [moveL] at h; rw [h]
  | n + 1, ⟨a :: l, r⟩, z', h => by
    rw [moveL_toList n _ z' h]; simp [Zip.toList]
  | _ + 1, ⟨[], _⟩, _, h => by simp [moveL] at h

lemma strip_eq : ∀ (p r rest : List ℕ), strip p r = some rest → r = p ++ rest
  | [], r, rest, h => by simp [strip] at h; simp [h]
  | a :: p, b :: r, rest, h => by
    simp only [strip] at h
    split_ifs at h with hab
    · subst hab; rw [strip_eq p r rest h]; rfl
  | _ :: _, [], _, h => by simp [strip] at h

variable (rules : List VRule)

lemma move_toList (m : ℕ) (z z' : Zip) (h : move m z = some z') : z'.toList = z.toList := by
  unfold move at h
  split_ifs at h
  · exact moveR_toList _ _ _ h
  · exact moveL_toList _ _ _ h

lemma applyRule_sound (fwd : Bool) (a b : List ℕ) (hab : RelEquiv (dec a) (dec b)) (z z' : Zip)
    (h : applyRule fwd (a, b) z = some z') : RelEquiv (dec z.toList) (dec z'.toList) := by
  unfold applyRule at h
  obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Zip.toList, strip_eq _ _ _ hrest, Zip.toList, dec_append, dec_append, dec_append,
    dec_append]
  refine RelEquiv.mul (RelEquiv.refl _) (RelEquiv.mul ?_ (RelEquiv.refl _))
  cases fwd
  · exact RelEquiv.symm hab
  · exact hab

lemma step_sound (z z' : Zip) (n : ℕ) (h : step (rules.map VRule.code) z n = some z') :
    RelEquiv (dec z.toList) (dec z'.toList) := by
  unfold step at h
  obtain ⟨z₁, hmove, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ab, hrule, h⟩ := Option.bind_eq_some_iff.1 h
  rw [List.getElem?_map] at hrule
  obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.1 hrule
  have hab : RelEquiv (dec ρ.code.1) (dec ρ.code.2) := by
    simp only [VRule.code, dec_enc]
    exact ρ.h
  rw [← move_toList _ _ _ hmove]
  exact applyRule_sound _ _ _ hab _ _ h

lemma run_sound : ∀ (c : List ℕ) (z z' : Zip), run (rules.map VRule.code) c z = some z' →
    RelEquiv (dec z.toList) (dec z'.toList)
  | [], z, z', h => by simp [run] at h; rw [h]; exact RelEquiv.refl _
  | n :: c, z, z', h => by
    simp only [run] at h
    obtain ⟨z₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    exact RelEquiv.trans (step_sound rules z z₁ n h1) (run_sound c z₁ z' h2)

/-- **Soundness of the checker.** -/
theorem check (c : List ℕ) (w w' : FreeMonoid Gen)
    (h : (run (rules.map VRule.code) c ⟨[], enc w⟩).map Zip.toList = some (enc w')) :
    RelEquiv w w' := by
  obtain ⟨z', hz', e⟩ := Option.map_eq_some_iff.1 h
  have := run_sound rules c _ _ hz'
  rwa [e, Zip.toList, List.reverse_nil, List.nil_append, dec_enc, dec_enc] at this

/-- The checker, with the coded rules given as a literal table. -/
theorem checkC {codes : List (List ℕ × List ℕ)} (hc : rules.map VRule.code = codes) (c : List ℕ)
    (w w' : FreeMonoid Gen)
    (h : (run codes c ⟨[], enc w⟩).map Zip.toList = some (enc w')) : RelEquiv w w' :=
  check rules c w w' (hc ▸ h)

end CS3.Cert

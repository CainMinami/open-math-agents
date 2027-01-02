import OMAStatements.S_mo_501310_c2

open OMA.S_mo_501310_c2 Polynomial

private theorem fibre {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (q : ℕ) :
    Links p q ↔ ¬IsSquare (radicand q : ZMod p) := by
  rw [Links, and_iff_right hp, X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
  simp only [IsSquare, not_exists, pow_two, ne_eq, eq_comm]

private theorem directed {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    Links p q ↔ ¬IsSquare (p : ZMod q) := by
  rw [fibre hp, ← legendreSym.eq_neg_one_iff p, ← legendreSym.eq_neg_one_iff' q]
  have op := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp
  have oq := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr hq
  have power (n : ℕ) : legendreSym p ((-1) ^ n) = (legendreSym p (-1)) ^ n := by
    induction n with
    | zero => simp [legendreSym.at_one]
    | succ n ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]
  rw [radicand, show (q - 1) / 2 = q / 2 by omega, legendreSym.mul, power,
    legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow op,
    legendreSym.quadratic_reciprocity' hp hq, pow_mul]

private theorem atTwo {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Close p 2 ↔ ¬IsSquare (p : ZMod 2) ∨ ¬IsSquare (2 : ZMod p) := by
  have h : ∀ x : ZMod 2, IsSquare x := by
    intro x
    exact ⟨x, (show ∀ y : ZMod 2, y = y * y by decide) x⟩
  rw [Close, fibre hp, show radicand 2 = 2 by decide]
  simp [Links, h]

private theorem oddPair {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hne : p ≠ q) :
    ¬(Links p q ↔ Links q p) ↔ p % 4 = 3 ∧ q % 4 = 3 := by
  rw [directed hp hq, directed hq hp, not_iff_not]
  have op := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp
  have oq := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr hq
  by_cases a : p % 4 = 1
  · have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one a hq
    simp [h, a]
  by_cases b : q % 4 = 1
  · have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one b hp
    simp [h, b]
  have u : p % 4 = 3 := by omega
  have v : q % 4 = 3 := by omega
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three u v hne]
  simp [u, v]

private theorem criterion {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) : Close p q ↔ ¬IsSquare (p : ZMod q) ∨ ¬IsSquare (q : ZMod p) := by
  by_cases hp : p = 2
  · subst p
    have hq := Ne.symm hne
    simpa only [Close, Nat.cast_ofNat, or_comm] using atTwo hq
  by_cases hq : q = 2
  · subst q
    simpa using atTwo hp
  rw [Close, directed hp hq, directed hq hp]

theorem OMA.solution : type_of% @OMA.S_mo_501310_c2.main := by
  constructor
  · intro p q pp pq ne
    let _ : Fact p.Prime := ⟨pp⟩
    let _ : Fact q.Prime := ⟨pq⟩
    exact ⟨or_comm, criterion ne, fun hp hq => ⟨directed hp hq, oddPair hp hq ne⟩⟩
  · rintro ⟨f, hf⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
    have a := hf 5 7 (by decide) (by decide) (by decide)
    have b := hf 17 19 (by decide) (by decide) (by decide)
    rw [criterion (by decide), ← legendreSym.eq_neg_one_iff', ← legendreSym.eq_neg_one_iff'] at a b
    norm_num at a b
    exact b a

import OMAStatements.S_oeis_a158594

-- Reduction oeis-a158594.R1 of A158594: Numbers which yield a prime whenever a 3 is prefixed, appended or inserted.
-- Credit: @dayi233

/-!
# Run-collapse and arithmetic reduction for OEIS A158594

Inserting a digit `3` anywhere inside a contiguous run of `3`s produces the
exact same decimal integer. For an `r`-digit positive integer `n` containing
only `t` digits different from `3`, the `r + 1` primality conditions in
`isTerm n` therefore collapse to at most `t + 1` distinct arithmetic
conditions: appending `3` (`10 * n + 3`), together with inserting `3`
immediately to the left of each non-`3` digit.

Here we establish:
1. The exact arithmetic formula for inserting `3` before the `j`
   least-significant decimal digits of `n`, eliminating all list operations
   (`decimalDigits`, `ofDecimalDigits`, `insertThreeAt`).
2. The run-collapse invariance showing that inserting `3` left of a digit `3`
   equals inserting `3` to its right, yielding the active-position criterion
   `isTerm_of_active`.
3. The reduction of `OMA.S_oeis_a158594.main` to:
   - `H1`: the run-encoding arithmetic bridge showing that every active
     insertion of a run-encoded integer equals incrementing one of its
     `3`-runs, together with its decimal-length lower bound.
   - `H2`: the open prime-constellation conjecture in pure run-encoded form
     (covering every term of A158594 with zero loss of generality).
-/

namespace OMA.R_oeis_a158594_R1

open OMA.S_oeis_a158594

private def ins3 (n j : ℕ) : ℕ :=
  (n / 10 ^ j) * 10 ^ (j + 1) + 3 * 10 ^ j + n % 10 ^ j

private lemma ofDigits_append (l₁ l₂ : List ℕ) :
    Nat.ofDigits 10 (l₁ ++ l₂) =
      Nat.ofDigits 10 l₁ + 10 ^ l₁.length * Nat.ofDigits 10 l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.length_cons, Nat.ofDigits_cons, ih, pow_succ']
    ring

private lemma mod_mul_eq (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    n % (a * b) = n % a + a * (n / a % b) := by
  have h1 : n = a * (n / a) + n % a := (Nat.div_add_mod n a).symm
  have h2 : n / a = b * (n / a / b) + n / a % b := (Nat.div_add_mod (n / a) b).symm
  have hlt : n % a + a * (n / a % b) < a * b := by
    have hma : n % a < a := Nat.mod_lt n ha
    have hmb1 : n / a % b + 1 ≤ b := Nat.mod_lt (n / a) hb
    calc
      n % a + a * (n / a % b) < a + a * (n / a % b) := Nat.add_lt_add_right hma _
      _ = a * (n / a % b + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left a hmb1
  have hdecomp : n = (a * b) * (n / a / b) + (n % a + a * (n / a % b)) := by
    calc
      n = a * (b * (n / a / b) + n / a % b) + n % a := by rw [← h2, ← h1]
      _ = (a * b) * (n / a / b) + (n % a + a * (n / a % b)) := by ring
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma ofDigits_take_digits (n j : ℕ) :
    Nat.ofDigits 10 ((Nat.digits 10 n).take j) = n % 10 ^ j := by
  induction j generalizing n with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.digits_def' (by omega : 1 < 10) (Nat.pos_of_ne_zero hn),
        List.take_succ_cons, Nat.ofDigits_cons, ih (n / 10)]
      have hmod : n % 10 + 10 * (n / 10 % 10 ^ j) = n % (10 * 10 ^ j) :=
        (mod_mul_eq n 10 (10 ^ j) (by decide) (by positivity)).symm
      rw [hmod, ← pow_succ']

private lemma ofDigits_drop_digits (n j : ℕ) :
    Nat.ofDigits 10 ((Nat.digits 10 n).drop j) = n / 10 ^ j := by
  induction j generalizing n with
  | zero =>
    simp [Nat.ofDigits_digits]
  | succ j ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.digits_def' (by omega : 1 < 10) (Nat.pos_of_ne_zero hn),
        List.drop_succ_cons, ih (n / 10), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma reverse_take_reverse (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    (l.reverse.take k).reverse = l.drop (l.length - k) := by
  have hsplit : l = l.take (l.length - k) ++ l.drop (l.length - k) := (List.take_append_drop _ _).symm
  have hlen : (l.drop (l.length - k)).reverse.length = k := by
    simp only [List.length_reverse, List.length_drop]
    omega
  have hrev : l.reverse = (l.drop (l.length - k)).reverse ++ (l.take (l.length - k)).reverse := by
    conv_lhs => rw [hsplit]
    rw [List.reverse_append]
  rw [hrev, List.take_left' hlen, List.reverse_reverse]

private lemma reverse_drop_reverse (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    (l.reverse.drop k).reverse = l.take (l.length - k) := by
  have hsplit : l = l.take (l.length - k) ++ l.drop (l.length - k) := (List.take_append_drop _ _).symm
  have hlen : (l.drop (l.length - k)).reverse.length = k := by
    simp only [List.length_reverse, List.length_drop]
    omega
  have hrev : l.reverse = (l.drop (l.length - k)).reverse ++ (l.take (l.length - k)).reverse := by
    conv_lhs => rw [hsplit]
    rw [List.reverse_append]
  rw [hrev, List.drop_left' hlen, List.reverse_reverse]

/-- Exact arithmetic identity for inserting digit `3` at position `k` of the
most-significant-first decimal expansion of `n`. -/
lemma ofDecimalDigits_insertThreeAt (n k : ℕ) (hk : k ≤ (decimalDigits n).length) :
    ofDecimalDigits (insertThreeAt (decimalDigits n) k) =
      ins3 n ((decimalDigits n).length - k) := by
  unfold decimalDigits at hk
  unfold ofDecimalDigits insertThreeAt decimalDigits
  set ds := Nat.digits 10 n
  have hk' : k ≤ ds.length := by simpa using hk
  set j := ds.length - k
  have hj_le : j ≤ ds.length := Nat.sub_le _ _
  have hrev :
      (ds.reverse.take k ++ [3] ++ ds.reverse.drop k).reverse =
        ds.take j ++ ([3] ++ ds.drop j) := by
    rw [List.reverse_append, List.reverse_append, reverse_drop_reverse ds k hk',
      reverse_take_reverse ds k hk']
    simp [j]
  rw [hrev, ofDigits_append, ofDigits_take_digits, List.length_take_of_le hj_le,
    List.singleton_append, Nat.ofDigits_cons, ofDigits_drop_digits]
  unfold ins3
  rw [show ds.reverse.length - k = j by simp [j], pow_succ]
  ring

/-- Run-collapse invariance: if decimal digit `j` (0-indexed from the right)
equals `3`, inserting `3` just to its left yields the same integer as inserting
`3` just to its right. -/
lemma ins3_succ_of_digit_three (n j : ℕ) (h3 : (n / 10 ^ j) % 10 = 3) :
    ins3 n (j + 1) = ins3 n j := by
  unfold ins3
  set q := n / 10 ^ (j + 1)
  set r := n % 10 ^ j
  have hdiv : n / 10 ^ j = 10 * q + 3 := by
    have hq : (n / 10 ^ j) / 10 = q := by
      dsimp [q]
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hdecomp := Nat.div_add_mod (n / 10 ^ j) 10
    omega
  have hmod : n % 10 ^ (j + 1) = 3 * 10 ^ j + r := by
    have h1 : n % (10 ^ j * 10) = n % 10 ^ j + 10 ^ j * (n / 10 ^ j % 10) :=
      mod_mul_eq n (10 ^ j) 10 (by positivity) (by decide)
    rw [pow_succ, h1, h3]
    dsimp [r]
    ring
  rw [hdiv, hmod, pow_succ 10 (j + 1), pow_succ 10 j]
  ring

/-- Active-position criterion: a positive integer `n` belongs to A158594 once
`10 * n + 3` is prime and every insertion immediately left of a non-`3` digit
is prime. -/
lemma isTerm_of_active (n : ℕ) (hn : 0 < n)
    (h0 : (10 * n + 3).Prime)
    (hact : ∀ j < (Nat.digits 10 n).length, (n / 10 ^ j) % 10 ≠ 3 →
      (ins3 n (j + 1)).Prime) :
    isTerm n := by
  have hall : ∀ j ≤ (Nat.digits 10 n).length, (ins3 n j).Prime := by
    intro j hj
    induction j with
    | zero =>
      unfold ins3
      simpa [Nat.mod_one, Nat.mul_comm] using h0
    | succ j ih =>
      by_cases h3 : (n / 10 ^ j) % 10 = 3
      · rw [ins3_succ_of_digit_three n j h3]
        exact ih (Nat.le_of_succ_le hj)
      · exact hact j (Nat.lt_of_succ_le hj) h3
  refine ⟨hn, fun k hk => ?_⟩
  rw [ofDecimalDigits_insertThreeAt n k hk]
  apply hall
  have hlen : (decimalDigits n).length = (Nat.digits 10 n).length := by
    unfold decimalDigits
    exact List.length_reverse
  omega

/-- Run-encoding arithmetic bridge: every active (non-`3` boundary) insertion
of a run-encoded integer `encode blocks tail3` coincides with incrementing
one of its `3`-runs, and `encode blocks tail3` satisfies the decimal-length
lower bound. -/
def H1 : Prop :=
  let rep3 : ℕ → ℕ := fun k => (10 ^ k - 1) / 3
  let step : ℕ → ℕ × ℕ → ℕ := fun acc p =>
    acc * 10 ^ (p.1 + 1) + rep3 p.1 * 10 + p.2
  let encode : List (ℕ × ℕ) → ℕ → ℕ := fun blocks tail3 =>
    blocks.foldl step 0 * 10 ^ tail3 + rep3 tail3
  ∀ (blocks : List (ℕ × ℕ)) (hblocks : blocks ≠ []) (tail3 : ℕ),
    (∀ p ∈ blocks, p.2 < 10 ∧ p.2 ≠ 3) →
    (1 ≤ (blocks.head hblocks).1 ∨ 1 ≤ (blocks.head hblocks).2) →
    let n := encode blocks tail3
    10 ^ (blocks.length + (blocks.map Prod.fst).sum + tail3 - 1) ≤ n ∧
    10 * n + 3 = encode blocks (tail3 + 1) ∧
    ∀ j < (Nat.digits 10 n).length, (n / 10 ^ j) % 10 ≠ 3 →
      ∃ i : Fin blocks.length,
        (n / 10 ^ (j + 1)) * 10 ^ (j + 2) + 3 * 10 ^ (j + 1) + n % 10 ^ (j + 1) =
          encode (blocks.set i.val ((blocks[i]).1 + 1, (blocks[i]).2)) tail3

/-- Open prime-constellation core: there exist run-encoded integers of
arbitrarily large decimal length that are prime together with all single-run
increments of their `3`-blocks. -/
def H2 : Prop :=
  let rep3 : ℕ → ℕ := fun k => (10 ^ k - 1) / 3
  let step : ℕ → ℕ × ℕ → ℕ := fun acc p =>
    acc * 10 ^ (p.1 + 1) + rep3 p.1 * 10 + p.2
  let encode : List (ℕ × ℕ) → ℕ → ℕ := fun blocks tail3 =>
    blocks.foldl step 0 * 10 ^ tail3 + rep3 tail3
  ∀ B : ℕ, ∃ (blocks : List (ℕ × ℕ)) (hblocks : blocks ≠ []) (tail3 : ℕ),
    B < blocks.length + (blocks.map Prod.fst).sum + tail3 ∧
    (∀ p ∈ blocks, p.2 < 10 ∧ p.2 ≠ 3) ∧
    (1 ≤ (blocks.head hblocks).1 ∨ 1 ≤ (blocks.head hblocks).2) ∧
    (encode blocks tail3).Prime ∧
    (encode blocks (tail3 + 1)).Prime ∧
    ∀ i : Fin blocks.length,
      (encode (blocks.set i.val ((blocks[i]).1 + 1, (blocks[i]).2)) tail3).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a158594.main := by
  intro h1 h2
  have hinf_prime : Set.Infinite {n : ℕ | isTerm n ∧ n.Prime} := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨blocks, hblocks, tail3, hlen, hdig, hlead, hprime, htail, hinc⟩ := h2 (B + 1)
    obtain ⟨hlower, happ, hact⟩ := h1 blocks hblocks tail3 hdig hlead
    let rep3 : ℕ → ℕ := fun k => (10 ^ k - 1) / 3
    let step : ℕ → ℕ × ℕ → ℕ := fun acc p =>
      acc * 10 ^ (p.1 + 1) + rep3 p.1 * 10 + p.2
    let n : ℕ := blocks.foldl step 0 * 10 ^ tail3 + rep3 tail3
    have hgt : B < n := by
      have hpow :
          blocks.length + (blocks.map Prod.fst).sum + tail3 - 1 <
            10 ^ (blocks.length + (blocks.map Prod.fst).sum + tail3 - 1) :=
        Nat.lt_pow_self (by decide : 1 < 10)
      change 10 ^ (blocks.length + (blocks.map Prod.fst).sum + tail3 - 1) ≤ n at hlower
      omega
    have hterm : isTerm n := by
      refine isTerm_of_active n (by omega) ?_ ?_
      · change 10 * n + 3 = blocks.foldl step 0 * 10 ^ (tail3 + 1) + rep3 (tail3 + 1) at happ
        rw [happ]
        exact htail
      · intro j hj hne3
        obtain ⟨i, hi⟩ := hact j hj hne3
        unfold ins3
        rw [hi]
        exact hinc i
    exact ⟨n, ⟨hterm, hprime⟩, hgt⟩
  exact ⟨hinf_prime.mono (fun _ h => h.1), hinf_prime⟩

end OMA.R_oeis_a158594_R1

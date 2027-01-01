import OMAStatements.S_oeis_a121065_c2

open OMA.S_oeis_a121065_c2

private theorem block_bound (d : ℕ) (hd : d < 1000) :
    blockEs d ≤ 7 ∧ (blockEs d = 7 → 317 ≤ d) := by
  have small : ∀ x : Fin 100, belowHundredEs x ≤ 4 ∧
      (belowHundredEs x = 4 → 17 ≤ x.val) := by decide
  have big : ∀ x : Fin 10, unitEs x ≤ 2 ∧ (unitEs x = 2 → 3 ≤ x.val) := by decide
  have a := small ⟨d % 100, by omega⟩
  have b := big ⟨d / 100, by omega⟩
  dsimp only at a b
  unfold blockEs
  split <;> omega

private def rep : ℕ → ℕ
  | 0 => 0
  | k + 1 => 317 + 1000 * rep k

private theorem bound (k n : ℕ) :
    lowEs k n ≤ 7*k ∧ (lowEs k n = 7*k → rep k + 1000^k * (n / 1000^k) ≤ n) := by
  induction k generalizing n with
  | zero => simp [lowEs, rep]
  | succ k ih =>
    rw [lowEs, rep]
    have a := block_bound (n % 1000) (by omega)
    have b := ih (n / 1000)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_assoc]
    omega

private theorem last_digit (k n : ℕ) :
    lowEs (k+1) n = lowEs k n + blockEs (n / 1000^k % 1000) := by
  induction k generalizing n with
  | zero => simp [lowEs]
  | succ k ih =>
    rw [lowEs, ih]
    conv => rhs; lhs; rw [lowEs]
    rw [Nat.div_div_eq_div_mul, pow_succ', Nat.add_assoc]

private theorem lower (t w b : ℕ) (hw : letterCount w = t)
    (h : ∀ n < b, letterCount n ≠ t) : b ≤ leastWord t := by
  apply le_csInf (show {n | letterCount n = t}.Nonempty from ⟨w, hw⟩)
  intro n hn
  exact le_of_not_gt fun hlt => h n hlt hn

private theorem upper (t w : ℕ) (hw : letterCount w = t) : leastWord t ≤ w :=
  csInf_le (OrderBot.bddBelow _) (show w ∈ {n | letterCount n = t} from hw)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121065_c2.main) := by
  intro h
  have a := upper 42 317317317317317317 (by decide)
  have b := lower 43 1317317317317317317 1317317317317317317 (by decide) (by
    intro n hn
    unfold letterCount
    rw [if_pos (show n < 1000^7 by omega)]
    split
    · decide
    rw [last_digit 6]
    have c := bound 6 n
    have r : rep 6 = 317317317317317317 := by decide
    by_cases z : n < 1000000000000000000
    · rw [show n / 1000^6 % 1000 = 0 by omega, show blockEs 0 = 0 by decide]
      omega
    · rw [show n / 1000^6 % 1000 = 1 by omega, show blockEs 1 = 1 by decide]
      intro he
      have lb := c.2 (by omega)
      rw [show n / 1000^6 = 1 by omega] at lb
      omega)
  have c := lower 49 317317317317317317317 317317317317317317317 (by decide) (by
    intro n hn
    unfold letterCount
    rw [if_pos (show n < 1000^7 by omega)]
    have u := bound 7 n
    have r : rep 7 = 317317317317317317317 := by decide
    rw [show n / 1000^7 = 0 by omega] at u
    split <;> omega)
  have d := upper 50 1117317317317317317317 (by decide)
  have e := h.1 50 (by decide)
  norm_num only [Nat.reduceSub] at e
  omega

import FormalConjectures.ErdosProblems.«423»

/-!
# Monotone Dyadic-Subsequence Reduction for Erdős Problem 423 (`R4`)

Uses the proved monotonicity theorem `Erdos423.erdos_423.variants.nondecreasing` to establish
unconditionally that `f n = (a n : ℝ) - n` is nonnegative and nondecreasing for `n ≥ 1` on any
Hofstadter sequence `a`. Reduces `Erdos423.erdos_423` to:
- `H1`: abstract dyadic-subsequence transfer lemma for nonnegative nondecreasing functions
  `f : ℕ → ℝ` (`f (2 ^ k) ≤ ε * 2 ^ k` eventually for all `ε > 0` implies `f =o[atTop] (n : ℝ)`),
- `H2`: dyadic sublinear bound for every Hofstadter sequence (`(a (2 ^ k) : ℝ) - 2 ^ k ≤ ε * 2 ^ k`
  eventually for all `ε > 0`).
-/

namespace OMA.R_Erdos423_erdos_423_R4

open Filter Erdos423

/-- Dyadic-subsequence transfer lemma for nonnegative nondecreasing functions on `ℕ`. -/
def H1 : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ f n) → (∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f (2 ^ k) ≤ ε * ((2 ^ k : ℕ) : ℝ)) →
    f =o[atTop] (fun n : ℕ => (n : ℝ))

/-- Dyadic sublinear bound for Hofstadter sequences. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, (a (2 ^ k) : ℝ) - ((2 ^ k : ℕ) : ℝ) ≤ ε * ((2 ^ k : ℕ) : ℝ)

theorem main : H1 → H2 → type_of% @Erdos423.erdos_423 := by
  intro h1 h2 a ha
  have hge : ∀ n : ℕ, 1 ≤ n → n ≤ a n := by
    intro n hn
    have hstep : ∀ k, 1 ≤ k → a k + 1 ≤ a (k + 1) := by
      intro k hk1
      rcases Nat.lt_or_ge k 2 with h | h
      · have hk1' : k = 1 := by omega
        subst hk1'
        rw [ha.1, ha.2.1]
      · simpa using (ha.2.2 (k + 1) (by omega)).2.1
    induction n with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [ha.1]
      · have hs := hstep j hj
        have hi := ih hj
        omega
  have hnonneg : ∀ n, 1 ≤ n → 0 ≤ (a n : ℝ) - (n : ℝ) := by
    intro n hn
    have hle : (n : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hge n hn
    linarith
  have hmono : ∀ m n, 1 ≤ m → m ≤ n → (a m : ℝ) - (m : ℝ) ≤ (a n : ℝ) - (n : ℝ) := by
    intro m n hm hmn
    have hnd := Erdos423.erdos_423.variants.nondecreasing a ha m n hm hmn
    have hmle := hge m hm
    have hnle := hge n (le_trans hm hmn)
    have hndR : ((a m - m : ℕ) : ℝ) ≤ ((a n - n : ℕ) : ℝ) := by exact_mod_cast hnd
    rw [Nat.cast_sub hmle, Nat.cast_sub hnle] at hndR
    exact hndR
  exact h1 (fun n : ℕ => (a n : ℝ) - (n : ℝ)) hnonneg hmono (h2 a ha)

end OMA.R_Erdos423_erdos_423_R4

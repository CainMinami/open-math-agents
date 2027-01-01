import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R3 of step Gilbreath.gilbreath_conjecture.R1.H2
-- Credit: @ProofLark

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R3

/-!
# Gilbreath's conjecture beyond row 10000: a finite range, a parity theorem and a depth bound

Write `A t j = d (t + 1) (j + 1) / 2` for the halved array of the odd primes (every entry of
`d (t + 1)` away from column `0` is even). Its row `0` lists the half-gaps `(p (j + 2) - p (j + 1)) / 2`.

Mod `2` the array is Pascal's triangle, so row `2 ^ e` of `A` has the parity of
`A 0 j + A 0 (j + 2 ^ e)` (Lucas). Once every entry from row `r` on is at most `2`, an apex equal
to `2` would force every later row of its cone to be even. So one odd entry in a row `2 ^ e ≥ r`,
that is one parity mismatch of the half-gaps at distance `2 ^ e`, makes the apex `0` or `1`.
The apex of the first `N + 1` half-gaps is `d (N + 1) 1 / 2`, and an apex at most `1` turns the
leading `1` of row `N + 1` into a leading `1` of row `N + 2`.

With `B N = Nat.sqrt (N / Nat.log 2 N) / 5` and `R N = max 8192 (B N)`:

* `H1`: rows `501` to `10000` begin with `1` (a finite computation; Lean kernel checks of these
  rows exist).
* `H2`: for `N ≥ 9999`, the half-gap parities have no dyadic period `2 ^ e ≤ max 8192 (2 * B N)`
  on the first `N` half-gaps. For `2 ^ e ≤ 8192` a mismatch occurs at `j ≤ 6` (computation). Above
  that it follows from an elementary explicit estimate (Chebyshev-type bounds and a smoothed sum of
  the character mod 4: every parity period of the first `N` half-gaps exceeds
  `(2 / 5) * sqrt (N / log N)` once `N ≥ 8195`). Paper proof, not yet in Lean.
* `H3`: for `N ≥ 9999`, every entry of `d (t + 1)` in columns `1 … N + 1 - t` is at most `4` once
  `t ≥ R N`. In the halved array: values `≥ 3` die out above row `R N`. This is the open part.
  Computation: the deepest row holding an entry `≥ 3` among the first `3 * 10 ^ 10` half-gaps is
  `477`, far below `8192`.

Source: https://github.com/Gilbreath-Laboratory/gilbreath-results (SUMMARY.md, Corollary 6).
-/

/-- Rows `501` to `10000` begin with `1`. -/
def H1 : Prop :=
  ∀ k : ℕ+, 500 < (k : ℕ) → (k : ℕ) ≤ 10000 → Gilbreath.d k 0 = 1

/-- No dyadic parity period of the half-gaps at the scales that matter. -/
def H2 : Prop :=
  ∀ N : ℕ, 9998 < N → ∀ e : ℕ,
    2 ^ e ≤ max 8192 (2 * (Nat.sqrt (N / Nat.log 2 N) / 5)) →
    ∃ j : ℕ, j + 2 ^ e < N ∧
      Gilbreath.d 1 (j + 1) / 2 % 2 ≠ Gilbreath.d 1 (j + 1 + 2 ^ e) / 2 % 2

/-- Entries at least `3` of the halved array die out above row `max 8192 (B N)`. -/
def H3 : Prop :=
  ∀ N : ℕ, 9998 < N → ∀ t j : ℕ,
    max 8192 (Nat.sqrt (N / Nat.log 2 N) / 5) ≤ t → j + t ≤ N →
    Gilbreath.d (t + 1) (j + 1) ≤ 4

theorem d_succ (r n : ℕ) :
    Gilbreath.d (r + 1) n =
      Int.natAbs ((Gilbreath.d r (n + 1) : ℤ) - Gilbreath.d r n) := rfl

theorem odd_nth_prime {n : ℕ} (hn : 0 < n) :
    Odd (Nat.nth Nat.Prime n) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  apply hp.odd_of_ne_two
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hn
  rw [Nat.nth_prime_zero_eq_two] at hlt
  omega

theorem even_d_succ (r : ℕ) : ∀ n : ℕ, 0 < n → Even (Gilbreath.d (r + 1) n) := by
  induction r with
  | zero =>
    intro n hn
    rw [d_succ, Int.natAbs_even]
    change Even ((Nat.nth Nat.Prime (n + 1) : ℤ) - Nat.nth Nat.Prime n)
    obtain ⟨a, ha⟩ := odd_nth_prime (n := n + 1) (by omega)
    obtain ⟨b, hb⟩ := odd_nth_prime hn
    refine ⟨(a : ℤ) - b, ?_⟩
    omega
  | succ r ih =>
    intro n hn
    rw [d_succ, Int.natAbs_even]
    obtain ⟨a, ha⟩ := ih (n + 1) (by omega)
    obtain ⟨b, hb⟩ := ih n hn
    refine ⟨(a : ℤ) - b, ?_⟩
    omega

/-- The halved array satisfies the absolute-difference recurrence. -/
theorem half_rec (t j : ℕ) :
    Gilbreath.d (t + 1 + 1) (j + 1) / 2 =
      Gilbreath.d (t + 1) (j + 1) / 2 - Gilbreath.d (t + 1) (j + 1 + 1) / 2 +
        (Gilbreath.d (t + 1) (j + 1 + 1) / 2 - Gilbreath.d (t + 1) (j + 1) / 2) := by
  obtain ⟨a, ha⟩ := even_d_succ t (j + 1) (by omega)
  obtain ⟨b, hb⟩ := even_d_succ t (j + 1 + 1) (by omega)
  rw [d_succ (t + 1) (j + 1), ha, hb]
  omega

/-- Lucas mod `2` for powers of two, for any array with the absolute-difference recurrence. -/
theorem lucas_two_pow (e : ℕ) : ∀ A : ℕ → ℕ → ℕ,
    (∀ t j, A (t + 1) j = A t j - A t (j + 1) + (A t (j + 1) - A t j)) →
    ∀ j, A (2 ^ e) j % 2 = (A 0 j + A 0 (j + 2 ^ e)) % 2 := by
  induction e with
  | zero =>
    intro A hA j
    have h0 := hA 0 j
    rw [Nat.zero_add] at h0
    rw [pow_zero, h0]
    omega
  | succ e ih =>
    intro A hA j
    have hB : ∀ t j, A (2 ^ e + (t + 1)) j =
        A (2 ^ e + t) j - A (2 ^ e + t) (j + 1) + (A (2 ^ e + t) (j + 1) - A (2 ^ e + t) j) :=
      fun t j => hA (2 ^ e + t) j
    have h1 := ih (fun t j => A (2 ^ e + t) j) hB j
    have h2 := ih A hA j
    have h3 := ih A hA (j + 2 ^ e)
    simp only [Nat.add_zero] at h1
    rw [show 2 ^ (e + 1) = 2 ^ e + 2 ^ e by rw [pow_succ]; omega, h1]
    rw [show j + (2 ^ e + 2 ^ e) = j + 2 ^ e + 2 ^ e by omega]
    omega

/-- In a row whose entries below the next row are all even, parities are constant. -/
theorem row_parity (A : ℕ → ℕ → ℕ)
    (hA : ∀ t j, A (t + 1) j = A t j - A t (j + 1) + (A t (j + 1) - A t j))
    (s L : ℕ) (hev : ∀ i, i < L → A (s + 1) i % 2 = 0) :
    ∀ i, i ≤ L → A s i % 2 = A s 0 % 2 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h := hev i (by omega)
    rw [hA s i] at h
    have := ih (by omega)
    omega

/-- If every entry from row `r` on is at most `2` and the apex is `2`, every row of its cone from
row `r` on is even. -/
theorem cone_even (A : ℕ → ℕ → ℕ)
    (hA : ∀ t j, A (t + 1) j = A t j - A t (j + 1) + (A t (j + 1) - A t j))
    (M r : ℕ) (hle : ∀ s i, r ≤ s → i + s ≤ M → A s i ≤ 2) (hap : A M 0 = 2) :
    ∀ k, r + k ≤ M →
      (∀ i, i + (M - k) ≤ M → A (M - k) i % 2 = 0) ∧ ∃ i, i + (M - k) ≤ M ∧ A (M - k) i = 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, 0, by omega, by simpa using hap⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    simp only [Nat.sub_zero]
    rw [hap]
  | succ k ih =>
    intro hk
    obtain ⟨hev, u, hu, h2⟩ := ih (by omega)
    have hs : M - k = (M - (k + 1)) + 1 := by omega
    rw [hs] at hev hu h2
    have hpar := row_parity A hA (M - (k + 1)) (k + 1) (fun i hi => hev i (by omega))
    rw [hA] at h2
    have hx := hle (M - (k + 1)) u (by omega) (by omega)
    have hy := hle (M - (k + 1)) (u + 1) (by omega) (by omega)
    have hpu := hpar u (by omega)
    have hpu1 := hpar (u + 1) (by omega)
    constructor
    · intro i hi
      have := hpar i (by omega)
      omega
    · by_cases hxu : A (M - (k + 1)) u = 2
      · exact ⟨u, by omega, hxu⟩
      · exact ⟨u + 1, by omega, by omega⟩

/-- One odd entry in a row at least `r` makes the apex `0` or `1`, once rows from `r` on are at
most `2`. -/
theorem apex_le_one (A : ℕ → ℕ → ℕ)
    (hA : ∀ t j, A (t + 1) j = A t j - A t (j + 1) + (A t (j + 1) - A t j))
    (M r r' j : ℕ) (hle : ∀ s i, r ≤ s → i + s ≤ M → A s i ≤ 2)
    (hr : r ≤ r') (hj : j + r' ≤ M) (hodd : A r' j % 2 = 1) : A M 0 ≤ 1 := by
  have hap := hle M 0 (by omega) (by omega)
  by_contra hgt
  have h2 : A M 0 = 2 := by omega
  obtain ⟨hev, _⟩ := cone_even A hA M r hle h2 (M - r') (by omega)
  have := hev j (by omega)
  rw [show M - (M - r') = r' by omega] at this
  omega

/-- A power of two between `r` and `max 8192 (2 * b)`, where `r = max 8192 b`. -/
theorem dyadic_between (b : ℕ) :
    ∃ e : ℕ, max 8192 b ≤ 2 ^ e ∧ 2 ^ e ≤ max 8192 (2 * b) := by
  by_cases hb : b ≤ 8192
  · exact ⟨13, by rw [max_eq_left hb]; norm_num, by norm_num⟩
  · obtain ⟨e, he1, he2⟩ : ∃ e, b ≤ 2 ^ e ∧ 2 ^ e < 2 * b := by
      refine ⟨Nat.log 2 (b - 1) + 1, ?_, ?_⟩
      · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (b - 1)
        omega
      · have := Nat.pow_log_le_self 2 (show b - 1 ≠ 0 by omega)
        rw [pow_succ]
        omega
    exact ⟨e, by rw [max_eq_right (by omega)]; exact he1, by omega⟩

/-- The apex of the first `N + 1` half-gaps is at most `1`. -/
theorem apex (h2 : H2) (h3 : H3) (N : ℕ) (hN : 9998 < N) :
    Gilbreath.d (N + 1) 1 / 2 ≤ 1 := by
  set b := Nat.sqrt (N / Nat.log 2 N) / 5
  obtain ⟨e, he1, he2⟩ := dyadic_between b
  obtain ⟨j, hj, hm⟩ := h2 N hN e he2
  have hrec : ∀ t j, (fun t j => Gilbreath.d (t + 1) (j + 1) / 2) (t + 1) j =
      (fun t j => Gilbreath.d (t + 1) (j + 1) / 2) t j -
        (fun t j => Gilbreath.d (t + 1) (j + 1) / 2) t (j + 1) +
        ((fun t j => Gilbreath.d (t + 1) (j + 1) / 2) t (j + 1) -
          (fun t j => Gilbreath.d (t + 1) (j + 1) / 2) t j) :=
    fun t j => half_rec t j
  have hle : ∀ s i, max 8192 b ≤ s → i + s ≤ N →
      (fun t j => Gilbreath.d (t + 1) (j + 1) / 2) s i ≤ 2 := by
    intro s i hs hi
    have := h3 N hN s i hs hi
    simp only
    omega
  have hodd : (fun t j => Gilbreath.d (t + 1) (j + 1) / 2) (2 ^ e) j % 2 = 1 := by
    have hl := lucas_two_pow e (fun t j => Gilbreath.d (t + 1) (j + 1) / 2) hrec j
    simp only [Nat.zero_add] at hl
    rw [show j + 2 ^ e + 1 = j + 1 + 2 ^ e by omega] at hl
    simp only
    omega
  have := apex_le_one _ hrec N (max 8192 b) (2 ^ e) j hle he1 (by omega) hodd
  simpa using this

theorem main : H1 → H2 → H3 → OMA.R_Gilbreath_gilbreath_conjecture_R1.H2 := by
  intro h1 h2 h3
  have rows : ∀ n : ℕ, 501 ≤ n → Gilbreath.d n 0 = 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h1 ⟨501, by norm_num⟩ (by norm_num) (by norm_num)
    | succ n hn ih =>
      by_cases hsmall : n + 1 ≤ 10000
      · exact h1 ⟨n + 1, by omega⟩ (by simp; omega) hsmall
      · have hap := apex h2 h3 (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at hap
        obtain ⟨a, ha⟩ := even_d_succ (n - 1) 1 (by omega)
        rw [show n - 1 + 1 = n by omega] at ha
        rw [d_succ, ih]
        change Int.natAbs ((Gilbreath.d n 1 : ℤ) - 1) = 1
        omega
  intro k hk
  exact rows k (by omega)

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R3

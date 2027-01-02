import OMAStatements.S_oeis_a262766

-- Reduction oeis-a262766.R2 of A262766: positivity of a(n)
-- Credit: @TheBeems

namespace OMA.R_oeis_a262766_R2

open OMA.S_oeis_a262766
open scoped BigOperators

private lemma totient_bound (n : ℕ) : n ≤ Nat.totient ((2 ^ (n + 1) : ℕ) ^ 2) := by
  have h : Nat.totient ((2 ^ (n + 1) : ℕ) ^ 2) = 2 ^ (2 * n + 1) := by
    rw [← pow_mul, show (n + 1) * 2 = (2 * n + 1) + 1 by omega]
    simpa using Nat.totient_prime_pow_succ Nat.prime_two (2 * n + 1)
  rw [h]
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private lemma odd_square_mod_four (x : ℤ) (hx : ¬ Even x) : x ^ 2 % 4 = 1 := by
  have hodd : x % 2 = 1 := by
    by_contra h
    exact hx ⟨x / 2, by omega⟩
  have hres : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases hres with h | h <;> norm_num [h]

private lemma parity_of_representation {r z : ℕ} {x y : ℤ}
    (h : (r : ℤ) = x ^ 2 + y ^ 2) (hz : Even z ∨ r % 4 ≠ 2) :
    Even (x * y * (z : ℤ)) := by
  rcases hz with ⟨w, hw⟩ | hr
  · have hw' : (z : ℤ) = (w : ℤ) + (w : ℤ) := by exact_mod_cast hw
    exact ⟨x * y * (w : ℤ), by rw [hw', mul_add]⟩
  · by_cases hx : Even x
    · obtain ⟨u, hu⟩ := hx
      exact ⟨u * y * (z : ℤ), by rw [hu, add_mul, add_mul]⟩
    · by_cases hy : Even y
      · obtain ⟨u, hu⟩ := hy
        exact ⟨x * u * (z : ℤ), by rw [hu, mul_add, add_mul]⟩
      · exfalso
        apply hr
        have hmod : (r : ℤ) % 4 = 2 := by
          rw [h, Int.add_emod, odd_square_mod_four x hx, odd_square_mod_four y hy] <;>
            norm_num
        exact_mod_cast hmod

/-- A positive signed divisor sum certifies a sum of two squares. The zero
residual has its own representation. -/
def H1 : Prop :=
  ∀ r : ℕ, (r = 0 ∨ 0 < ∑ d ∈ r.divisors,
    (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0)) →
      ∃ x y : ℤ, (r : ℤ) = x ^ 2 + y ^ 2

/-- Aggregate the signed divisor weights after enforcing the prefix and
parity guards. A zero residual contributes one. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 1 ≤ n →
    0 < ∑ z ∈ Finset.range (n + 1),
      let t := Nat.totient (z ^ 2)
      let r := n - t
      if 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
          t ≤ n ∧ (Even z ∨ r % 4 ≠ 2) then
        if r = 0 then (1 : ℤ) else
          ∑ d ∈ r.divisors, if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0
      else 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262766.main := by
  classical
  intro h₁ h₂ n hn
  let W (z : ℕ) : ℤ :=
    let t := Nat.totient (z ^ 2)
    let r := n - t
    if 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
        t ≤ n ∧ (Even z ∨ r % 4 ≠ 2) then
      if r = 0 then 1 else
        ∑ d ∈ r.divisors, if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0
    else 0
  have hsum : 0 < ∑ z ∈ Finset.range (n + 1), W z := h₂ n hn
  have hex : ∃ z ∈ Finset.range (n + 1), 0 < W z := by
    by_contra hnz
    apply (not_le_of_gt hsum)
    exact Finset.sum_nonpos fun z hz => le_of_not_gt (fun hw => hnz ⟨z, hz, hw⟩)
  obtain ⟨z, _, hz⟩ := hex
  let t := Nat.totient (z ^ 2)
  let r := n - t
  change 0 < (if 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
      t ≤ n ∧ (Even z ∨ r % 4 ≠ 2) then
    if r = 0 then (1 : ℤ) else
      ∑ d ∈ r.divisors, if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0
    else 0) at hz
  have hg : 0 < z ∧ (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
      t ≤ n ∧ (Even z ∨ r % 4 ≠ 2) := by
    by_contra hbad
    rw [if_neg hbad] at hz
    exact (lt_irrefl 0) hz
  have hres : r = 0 ∨ 0 < ∑ d ∈ r.divisors,
      (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0) := by
    by_cases hzero : r = 0
    · exact Or.inl hzero
    · right
      rw [if_pos hg, if_neg hzero] at hz
      exact hz
  obtain ⟨x, y, hxy⟩ := h₁ r hres
  obtain ⟨hzpos, hpre, ht, hpar⟩ := hg
  have hcast : (r : ℤ) = (n : ℤ) - (t : ℤ) := Nat.cast_sub ht
  have heven := parity_of_representation hxy hpar
  let A : Set ℕ := {z : ℕ | 0 < z ∧
    (∀ k : ℕ, 0 < k → k < z → Nat.totient (k ^ 2) < n) ∧
    ∃ x y : ℤ, (n : ℤ) - (Nat.totient (z ^ 2) : ℤ) = x ^ 2 + y ^ 2 ∧
      Even (x * y * (z : ℤ))}
  have hfinite : A.Finite := by
    apply (Set.finite_Iic (2 ^ (n + 1) : ℕ)).subset
    intro u hu
    change u ≤ 2 ^ (n + 1)
    by_contra! hlarge
    exact (not_lt_of_ge (totient_bound n)) (hu.2.1 _ (by positivity) hlarge)
  change 0 < A.ncard
  exact (Set.ncard_pos hfinite).2 ⟨z, hzpos, hpre, x, y, hcast.symm.trans hxy, heven⟩

end OMA.R_oeis_a262766_R2

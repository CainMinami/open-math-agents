import OMAStatements.S_oeis_a261437

-- Reduction oeis-a261437.R1 of A261437: Least positive integer k such that k*n+1 = prime(p) and k^2*n+1 = prime(q) for some pair of primes p and q.
-- Credit: @thatoneguy006
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a261437_R1

open OMA.S_oeis_a261437

-- One hit per reduced residue suffices. There is no size condition on x.
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ s : ℤ, 0 < s → s < m → Int.gcd m s = 1 →
    ∃ x : ℤ, IsPrimeIndexedPrime x ∧ (m : ℤ) ∣ x - s

-- Refine a class by a subprogression whose least positive element exceeds B.
-- Take s = r + n*t large and positive, then m = n*(s+1).
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : ℤ, Int.gcd n r = 1 → ∀ B : ℤ,
    ∃ (m : ℕ) (s : ℤ), 0 < m ∧ 0 < s ∧ B < s ∧ s < m ∧
      Int.gcd m s = 1 ∧ (n : ℤ) ∣ m ∧ (n : ℤ) ∣ s - r

-- Search for a pair directly on the parabola, restricting only the second
-- coordinate to a residue class. The first coordinate's residue follows.
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ r : ℤ, r = 1 ∨ r = -1 →
    ∃ x y : ℤ, r < x ∧ IsPrimeIndexedPrime x ∧ IsPrimeIndexedPrime y ∧
      (n : ℤ) ∣ y - 1 ∧ (x - r) ^ 2 = n * (y - 1)

-- Recover a single positive parameter from the two coordinates:
-- n² divides a², so n divides a. Then cancel n in the square relation.
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a b : ℤ, 0 < a → (n : ℤ) ∣ b → a ^ 2 = n * b →
    ∃ k : ℕ, 0 < k ∧ a = (k : ℤ) * n ∧ b = (k : ℤ) ^ 2 * n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a261437.main := by
  intro hit refineClass pair param
  constructor
  · intro n hn r hr hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, s, hm, hs, hlarge, hsm, hcop, hnm, hsr⟩ :=
      refineClass n hn r hr ((B : ℤ) * n + r)
    obtain ⟨x, hx, hxs⟩ := hit m hm s hs hsm hcop
    have hx0 : 0 ≤ x := by
      obtain ⟨p, _, hp⟩ := hx
      rw [hp]
      exact Int.natCast_nonneg _
    have hsx : s ≤ x := by
      obtain ⟨t, ht⟩ := hxs
      by_contra! h
      have htneg : t < 0 := by
        by_contra! ht0
        have := mul_nonneg (Int.natCast_nonneg m) ht0
        omega
      have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m)
        (show t + 1 ≤ 0 by omega)
      rw [mul_add, mul_one] at this
      omega
    have hxr : (n : ℤ) ∣ x - r := by
      have h := dvd_add (dvd_trans hnm hxs) hsr
      rwa [sub_add_sub_cancel] at h
    obtain ⟨k, hk⟩ := hxr
    have hkB : (B : ℤ) < k := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)
      rw [mul_comm k] at this
      omega
    have he : (k.toNat : ℤ) * n + r = x := by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ k), mul_comm k]
      omega
    have hmem : k.toNat ∈ {j : ℕ | 0 < j ∧ IsPrimeIndexedPrime ((j : ℤ) * n + r)} :=
      ⟨by omega, he.symm ▸ hx⟩
    have : k.toNat ≤ B := hB hmem
    omega
  · intro r hr n hn
    obtain ⟨x, y, hx, px, py, hd, he⟩ := pair n hn r hr
    obtain ⟨k, hk, hkx, hky⟩ := param n hn (x - r) (y - 1) (by omega) hd he
    refine ⟨k, hk, ?_, ?_⟩
    · rw [← hkx, sub_add_cancel]
      exact px
    · rw [← hky, sub_add_cancel]
      exact py

end OMA.R_oeis_a261437_R1

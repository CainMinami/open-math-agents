import OMAReductions.R_oeis_a307532_R1

-- Reduction oeis-a307532.R1.H2.R1 of step oeis-a307532.R1.H2
-- Credit: @fak3plastic

/-!
# Reduction of the odd-n step of A307532

Write M(n) = 2^(2^n) - 1 and let S(n) = {k : 2^(2^n)+1 < k and M(n)*k | 2^(k-1)-1}.

* H1 (structural): every prime p > 2^(2^n)+1 with 2^n | p-1 lies in S(n).
* H2 (open core): for odd n, every composite member k of S(n) lies above some prime
  p > 2^(2^n)+1 with 2^n | p-1.

Together: if the least member k of S(n) were composite, H2 gives a smaller prime member,
contradicting minimality. Thus H1 and H2 imply the step H2 of reduction oeis-a307532.R1.
-/

namespace OMA.R_oeis_a307532_R1_H2_R1

/-- Every prime p > 2^(2^n)+1 with 2^n | p-1 belongs to the set of A307532. -/
def H1 : Prop :=
  ∀ n p : ℕ, n % 2 ≠ 0 → Nat.Prime p → 2 ^ (2 ^ n) + 1 < p → 2 ^ n ∣ p - 1 →
    (2 ^ (2 ^ n) - 1) * p ∣ 2 ^ (p - 1) - 1

/-- Open core: below every composite member there is a prime p > 2^(2^n)+1 with 2^n | p-1. -/
def H2 : Prop :=
  ∀ n k : ℕ, n % 2 ≠ 0 → 2 ^ (2 ^ n) + 1 < k → ¬ Nat.Prime k →
    (2 ^ (2 ^ n) - 1) * k ∣ 2 ^ (k - 1) - 1 →
    ∃ p : ℕ, Nat.Prime p ∧ 2 ^ (2 ^ n) + 1 < p ∧ p < k ∧ 2 ^ n ∣ p - 1

theorem main : H1 → H2 → OMA.R_oeis_a307532_R1.H2 := by
  intro h1 h2 n k hn hk
  by_contra hnp
  obtain ⟨p, hp, hgt, hlt, hdvd⟩ := h2 n k hn hk.1.1 hnp hk.1.2
  have hmem : p ∈ {m : ℕ | 2 ^ (2 ^ n) + 1 < m ∧ (2 ^ (2 ^ n) - 1) * m ∣ 2 ^ (m - 1) - 1} :=
    ⟨hgt, h1 n p hn hp hgt hdvd⟩
  have hle : k ≤ p := hk.2 hmem
  omega

end OMA.R_oeis_a307532_R1_H2_R1

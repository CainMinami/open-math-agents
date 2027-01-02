import OMAReductions.R_oeis_a350086_R1

/-!
# Reduction oeis-a350086.R1.H2.R1: an A301587 cofactor of `k`

Let `N` be an irreducible totient and `N = k * c` with `k, c` totients, `1 < k < N`, `c = N / k`.
If some `m' > 1` in A301587 divides `k` with `k / m'` a totient above `1`, then `u = k / m'`
satisfies `H2`. Indeed `c * u = N / m'`, and `N / m'` being a totient would write
`N = (N / m') * m'` as a reducible product. Since `0 < u < k`, `k` does not divide `u`.
This is `H1`, proved in `proofs/oeis-a350086.R1.H2.R1.H1.lean`; it covers, for example, every
`k` with `k / 2 ^ j` a totient above `1` for some `j ≥ 1`.

`H2` is the remaining core: no proper A301587 cofactor of `k` leaves a totient quotient above
`1`. The minimal instance `N = 100`, `k = 10` (with `u = 110`) lies in this core.
-/

namespace OMA.R_oeis_a350086_R1_H2_R1

open OMA.S_oeis_a350086

/-- Some proper A301587 divisor `m'` of `k` leaves a totient quotient `k / m' > 1`. -/
def H1 : Prop :=
  ∀ N k : ℕ, 1 < N → Tot N →
    (¬ ∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m') →
    1 < k → k < N → k ∣ N → Tot k → Tot (N / k) →
    (∃ m' : ℕ, A301587 m' ∧ 1 < m' ∧ m' ∣ k ∧ 1 < k / m' ∧ Tot (k / m')) →
    ∃ u : ℕ, 1 < u ∧ Tot u ∧ ¬ Tot ((N / k) * u) ∧ ¬ (k ∣ u ∧ Tot (u / k))

/-- No proper A301587 divisor `m'` of `k` leaves a totient quotient `k / m' > 1`. -/
def H2 : Prop :=
  ∀ N k : ℕ, 1 < N → Tot N →
    (¬ ∃ m m' : ℕ, 1 < m ∧ Tot m ∧ 1 < m' ∧ A301587 m' ∧ N = m * m') →
    1 < k → k < N → k ∣ N → Tot k → Tot (N / k) →
    (∀ m' : ℕ, A301587 m' → 1 < m' → m' ∣ k → 1 < k / m' → ¬ Tot (k / m')) →
    ∃ u : ℕ, 1 < u ∧ Tot u ∧ ¬ Tot ((N / k) * u) ∧ ¬ (k ∣ u ∧ Tot (u / k))

theorem main : H1 → H2 → OMA.R_oeis_a350086_R1.H2 := by
  intro h1 h2 N k hN hT hirr hk hkN hdvd hTk hTc
  by_cases hc : ∃ m' : ℕ, A301587 m' ∧ 1 < m' ∧ m' ∣ k ∧ 1 < k / m' ∧ Tot (k / m')
  · exact h1 N k hN hT hirr hk hkN hdvd hTk hTc hc
  · refine h2 N k hN hT hirr hk hkN hdvd hTk hTc ?_
    intro m' hm hm1 hmk hq hqT
    exact hc ⟨m', hm, hm1, hmk, hq, hqT⟩

end OMA.R_oeis_a350086_R1_H2_R1

import OMAStatements.S_tcs500_7265_deterministic_polynomial_time_constructi
import Mathlib

/-!
# Bertrand interval existence and binary-length characterization for `tcs500-7265`

Reduction `tcs500-7265-deterministic-polynomial-time-constructi.R1` of
`OMA.S_tcs500_7265_deterministic_polynomial_time_constructi.main`.
- `H1`: Bertrand's postulate on `[2 ^ (n - 1), 2 ^ n)` for all `n ≥ 2`, the exact input length
  `(Computability.unaryEncodeNat n).length = n`, and the exact equivalence between the interval
  condition `2 ^ (n - 1) ≤ p ∧ p < 2 ^ n` and the binary encoding length
  `(Computability.encodeNat p).length = n`.
- `H2`: the open existence of a finite-alphabet poly-time unary-to-binary generator `f` whose
  outputs are primes of exact binary encoding length `n` for every `n ≥ 2`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_tcs500_7265_deterministic_polynomial_time_constructi_R1

open OMA.S_tcs500_7265_deterministic_polynomial_time_constructi

/-- Bertrand's postulate on `[2^(n-1), 2^n)`, unary input length, and binary encoding length. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n) ∧
  (∀ n : ℕ, (Computability.unaryEncodeNat n).length = n) ∧
  (∀ n p : ℕ, 2 ≤ n → ((2 ^ (n - 1) ≤ p ∧ p < 2 ^ n) ↔ (Computability.encodeNat p).length = n))

/-- Open poly-time prime generation framed directly by binary encoding length `n`. -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, UnaryToBinaryPolyTime f ∧
    ∀ n : ℕ, 2 ≤ n → (f n).Prime ∧ (Computability.encodeNat (f n)).length = n

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_7265_deterministic_polynomial_time_constructi.main := by
  intro h1 h2
  obtain ⟨f, hpoly, hprop⟩ := h2
  refine ⟨f, hpoly, fun n hn => ?_⟩
  obtain ⟨hp, hlen⟩ := hprop n hn
  exact ⟨hp, (h1.2.2 n (f n) hn).mpr hlen⟩

theorem necessary (h1 : H1)
    (h : type_of% @OMA.S_tcs500_7265_deterministic_polynomial_time_constructi.main) : H2 := by
  obtain ⟨f, hpoly, hprop⟩ := h
  refine ⟨f, hpoly, fun n hn => ?_⟩
  obtain ⟨hp, hlo, hhi⟩ := hprop n hn
  exact ⟨hp, (h1.2.2 n (f n) hn).mp ⟨hlo, hhi⟩⟩

end OMA.R_tcs500_7265_deterministic_polynomial_time_constructi_R1

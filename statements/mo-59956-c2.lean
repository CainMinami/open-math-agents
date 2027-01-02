-- corrects: mo-59956
import Mathlib

/-!
"Consecutive" irreducible polynomials, https://mathoverflow.net/questions/59956
Credit: @pankajarm
The source asks: for `d ≥ 2`, `l ≥ 1`, is there `C(d,l)` such that for every `P ∈ ℤ[X]` of degree `d`, every interval
of `C(d,l)` consecutive integers contains `l` consecutive integers `a` with `P - a` irreducible?
Read in `ℤ[X]` for all `P` this fails because of the content (`P = 2X²`). `main` proves it in degrees 2 and 3:
(1) for monic `P`, exactly as asked, irreducibility in `ℤ[X]`, with a constant depending only on `d` and `l`;
(2) for every leading coefficient `A ≠ 0`, irreducibility over `ℚ`, with a constant depending on `d`, `l` and `A`.
This is a partial answer: degree `d ≥ 4`, and uniformity in the leading coefficient, are not covered.
-/

namespace OMA.S_mo_59956_c2

open Polynomial

theorem main :
    (∀ d l : ℕ, 2 ≤ d → d ≤ 3 → 1 ≤ l → ∃ c : ℕ, ∀ P : ℤ[X], P.natDegree = d → P.Monic → ∀ m : ℤ,
      ∃ j : ℕ, j + l ≤ c ∧ ∀ a : ℤ, m + j + 1 ≤ a → a ≤ m + j + l → Irreducible (P - C a)) ∧
    (∀ d l : ℕ, 2 ≤ d → d ≤ 3 → 1 ≤ l → ∀ A : ℤ, A ≠ 0 →
      ∃ c : ℕ, ∀ P : ℤ[X], P.natDegree = d → P.leadingCoeff = A → ∀ m : ℤ,
        ∃ j : ℕ, j + l ≤ c ∧ ∀ a : ℤ, m + j + 1 ≤ a → a ≤ m + j + l →
          Irreducible ((P - C a).map (Int.castRingHom ℚ))) := by sorry

end OMA.S_mo_59956_c2

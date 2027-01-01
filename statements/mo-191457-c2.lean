-- corrects: mo-191457
import Mathlib

/-!
# Pointwise positivity for polynomial quotients of q-integers

We classify all real test sets for strict positivity. In particular one may
test on the entire open ray (-1, ∞), or on any ray [a, ∞) with -1 < a < 0.
Positive indices are encoded by successors. Empty products are allowed,
so single q-integers are included. The product identity requires exact
polynomial division.

Source: https://mathoverflow.net/questions/191457
-/

namespace OMA.S_mo_191457_c2

open Polynomial

noncomputable def qInt (k : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (k + 1), X ^ i

noncomputable def qProd (ks : List ℕ) : ℝ[X] :=
  (ks.map qInt).prod

theorem main :
    ∀ S : Set ℝ,
      (∀ (p : ℝ[X]) (ms ns : List ℕ), p * qProd ns = qProd ms →
        ∀ x ∈ S, 0 < p.eval x) ↔ S ⊆ Set.Ioi (-1) := by sorry

end OMA.S_mo_191457_c2

-- corrects: oeis-a246054
import Mathlib

/-!
OEIS A246054. The orbit retains multiplicities. A corner is a junction of
two affine pieces of the stabilized value with distinct slopes. We ask for
the first six rational corners strictly to the right of 1/2, in order.
-/

namespace OMA.S_oeis_a246054_c2

noncomputable def median (s : Multiset ℝ) : ℝ :=
  let l := s.sort (· ≤ ·)
  (l.getD ((s.card - 1) / 2) 0 + l.getD (s.card / 2) 0) / 2

noncomputable def step (s : Multiset ℝ) : Multiset ℝ :=
  (((s.card : ℝ) + 1) * median s - s.sum) ::ₘ s

def Value (x y : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, median (step^[n] ({0, x, 1} : Multiset ℝ)) = y

def Corner (x : ℝ) : Prop :=
  ∃ l r v a b : ℝ, 0 < l ∧ l < x ∧ x < r ∧ r < 1 ∧ a ≠ b ∧
    (∀ t ∈ Set.Icc l x, Value t (v + a * (t - x))) ∧
    (∀ t ∈ Set.Icc x r, Value t (v + b * (t - x)))

theorem main :
    ∃ p q r s t u : ℚ,
      1 / 2 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < 1 ∧
      (∀ z : ℚ, 1 / 2 < z → z ≤ u →
        (Corner z ↔ z = p ∨ z = q ∨ z = r ∨ z = s ∨ z = t ∨ z = u)) ∧
      p.num = 2911001 ∧ q.num = 339 ∧ r.num = 56346353 ∧
      s.num = 90028408624696264845 ∧ t.num = 120193266020529 ∧
      u.num = 90022305806716382445 := by
  sorry

end OMA.S_oeis_a246054_c2

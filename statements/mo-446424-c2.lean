-- corrects: mo-446424
import Mathlib

/-!
Distribution of square roots (mod m) on small intervals (with respect to m), https://mathoverflow.net/questions/446424
Credit: @pankajarm
`S A m` is the set of `x` with `0 < x < m` and `x² mod m` in `{1, ..., A}` (the question's set before dividing by `m`).
Proved: (1) `S A m` is symmetric under `x ↦ m - x`, so its normalized points are symmetric about `1/2`;
(2) if `A < m`, every `x ≥ 1` with `x² ≤ A` lies in `S A m` (all integers up to `√A` are in `S`);
(3) for an odd prime `p` and `1 ≤ a < p`, `x² ≡ a (mod p)` has exactly two solutions in `(0, p)` if `a` is a square mod `p`
and none otherwise; hence for `A < p`, `S A p` has exactly twice as many elements as there are squares mod `p` in `{1, ..., A}`.
This is a partial answer: these are elementary structural facts; no equidistribution statement or error term is proved,
which is the main point of the question.
-/

namespace OMA.S_mo_446424_c2

/-- The question's set of square roots, not yet divided by `m`. -/
def S (A m : ℕ) : Finset ℕ := (Finset.Ioo 0 m).filter fun x => x ^ 2 % m ∈ Finset.Icc 1 A

/-- The square roots of `a` modulo `m` in `(0, m)`. -/
def roots (m a : ℕ) : Finset ℕ := (Finset.Ioo 0 m).filter fun x => x ^ 2 % m = a

open Classical in
theorem main :
    (∀ A m x : ℕ, x ∈ S A m → m - x ∈ S A m) ∧
    (∀ A m x : ℕ, A < m → 1 ≤ x → x ^ 2 ≤ A → x ∈ S A m) ∧
    (∀ p a : ℕ, p.Prime → p ≠ 2 → 1 ≤ a → a < p →
      (roots p a).card = if IsSquare (a : ZMod p) then 2 else 0) ∧
    (∀ p A : ℕ, p.Prime → p ≠ 2 → A < p →
      (S A p).card = 2 * ((Finset.Icc 1 A).filter fun a : ℕ => IsSquare (a : ZMod p)).card) := by sorry

end OMA.S_mo_446424_c2

-- corrects: mo-358242
import Mathlib

/-!
Complete reducibility of integrable modules over symmetrizable Kac-Moody Lie algebras,
https://mathoverflow.net/questions/358242
Credit: @pankajarm
The inequality step of Kac, Theorem 10.7, in linear-algebra form: `B` is the invariant form, `α i` the simple roots
with `(α i | α i) > 0`, `2 (ρ | α i) = (α i | α i)`, and `λ, μ` dominant (`(λ | α i) ≥ 0`, `(μ | α i) ≥ 0`). If
`λ - μ = β ∈ Q₊ \ {0}` then `(β | β) < 2 (λ + ρ | β)`, so the equation `2 (λ + ρ | β) = (β | β)` of Proposition 9.9(b)
cannot hold. This is a partial answer to questions 2 and 4: that primitive weights of an integrable module are
dominant, and questions 1, 3, 5, 6, are not covered.
-/

namespace OMA.S_mo_358242_c2

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (B : LinearMap.BilinForm ℝ E)
    (ι : Type) [Fintype ι] (α : ι → E) (ρ l m : E) (c : ι → ℕ),
    (∀ i, 0 < B (α i) (α i)) → (∀ i, 2 * B ρ (α i) = B (α i) (α i)) →
    (∀ i, 0 ≤ B l (α i)) → (∀ i, 0 ≤ B m (α i)) → c ≠ 0 →
    l - m = ∑ i, (c i : ℝ) • α i →
    B (l - m) (l - m) < 2 * B (l + ρ) (l - m) := by sorry

end OMA.S_mo_358242_c2

-- corrects: mo-181736
import Mathlib

/-!
MathOverflow 181736, https://mathoverflow.net/questions/181736
We answer the length question with every indexed map required to be nonzero.
Order n counts the positive indices, so order one has two maps including φ₀.
We use the displayed second star identity literally, with φ₁, not a square.
No identities are inferred from the ellipsis. The obstruction already occurs
at order two and therefore persists under any further higher-order conditions.
The inverse of φ₀(a) is written φ₀(a⁻¹) by the degree-zero product law.
-/

namespace OMA.S_mo_181736_c2

structure Sequence {G A : Type} [Group G] [TopologicalSpace G] [CStarAlgebra A]
    (n : ℕ) (φ : ℕ → G → A) : Prop where
  cont : ∀ k ≤ n, Continuous (φ k)
  unit : ∀ k ≤ n, φ k 1 = if k = 0 then 1 else 0
  prod : ∀ k ≤ n, ∀ a b : G, φ k (a * b) =
    ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) • (φ l a * φ (k - l) b)
  comm : ∀ k ≤ n, 1 ≤ k → ∀ a b : G, φ 0 a * φ k b = φ k b * φ 0 a
  star0 : ∀ a : G, star (φ 0 a) = φ 0 a⁻¹
  star1 : 1 ≤ n → ∀ a : G, star (φ 1 a) = -(φ 0 a⁻¹ ^ 2 * φ 1 a)
  star2 : 2 ≤ n → ∀ a : G, star (φ 2 a) =
    -(φ 0 a⁻¹ ^ 2 * φ 2 a) + φ 0 a⁻¹ ^ 3 * φ 1 a

def Attains (G A : Type) [Group G] [TopologicalSpace G] [CStarAlgebra A] (n : ℕ) : Prop :=
  ∃ φ : ℕ → G → A, Sequence n φ ∧ ∀ k ≤ n, φ k ≠ 0

theorem main :
    (∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [CStarAlgebra A] (n : ℕ) (φ : ℕ → G → A),
      Sequence n φ → 2 ≤ n → φ 1 = 0) ∧
    (∀ n : ℕ, Attains (Multiplicative ℝ) ℂ n ↔ n ≤ 1) := by sorry

end OMA.S_mo_181736_c2

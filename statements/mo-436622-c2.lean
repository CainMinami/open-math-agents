-- corrects: mo-436622
import Mathlib.Algebra.Group.Hom.Basic

/-!
Cohomology of a countable directed union of groups, https://mathoverflow.net/questions/436622
Credit: @pankajarm

The earlier statement concerns a surjective endomorphism in the example. The question
asks for a cohomological link between unions and general sequential colimits.
Following Gustavo Granja's suggestion of the Milnor sequence, this gives its degree-one
kernel calculation with abelian coefficients. For compatible maps covering G, every
sequence of stage invariants occurs as successive differences of local primitives of
a crossed homomorphism. It is globally principal exactly when those differences come
from invariant primitives. No injectivity is needed. Higher degrees, the dimension
bound and the topological construction of the sequence are omitted.
-/

namespace OMA.S_mo_436622_c2

variable {G A : Type} [Group G] [AddCommGroup A] {H : ℕ → Type} [∀ n, Group (H n)]

def FixedAt (j : ∀ n, H n →* G) (ρ : G → A →+ A) (n : ℕ) (a : A) : Prop :=
  ∀ x : H n, ρ (j n x) a = a

def LocalPrimitives (j : ∀ n, H n →* G) (ρ : G → A →+ A) (c : G → A) (a : ℕ → A) : Prop :=
  ∀ n (x : H n), c (j n x) = ρ (j n x) (a n) - a n

theorem main :
    ∀ (G A : Type) [Group G] [AddCommGroup A] (H : ℕ → Type) [∀ n, Group (H n)]
      (f : ∀ n, H n →* H (n + 1)) (j : ∀ n, H n →* G) (ρ : G → A →+ A),
      (∀ n x, j (n + 1) (f n x) = j n x) →
      (∀ g : G, ∃ n, ∃ x : H n, j n x = g) →
      (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) → (∀ x, ρ 1 x = x) →
      (∀ b : ℕ → A, (∀ n, FixedAt j ρ n (b n)) ↔
        ∃ (c : G → A) (a : ℕ → A),
          (∀ g h, c (g * h) = c g + ρ g (c h)) ∧ LocalPrimitives j ρ c a ∧
          ∀ n, b n = a n - a (n + 1)) ∧
      ∀ (c : G → A) (a : ℕ → A), LocalPrimitives j ρ c a →
        ((∃ z : A, ∀ g, c g = ρ g z - z) ↔
          ∃ u : ℕ → A, (∀ n, FixedAt j ρ n (u n)) ∧
            ∀ n, a n - a (n + 1) = u n - u (n + 1)) := by sorry

end OMA.S_mo_436622_c2

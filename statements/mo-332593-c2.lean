-- corrects: mo-332593
import Mathlib

/-!
# First adjoint cohomology space of simple Lie algebras

Source: https://mathoverflow.net/questions/332593, asked by Salvatore Siciliano.

Let `L` be a central extension of a simple Lie algebra `g` with `L = [L, L]`. The post notes
that `H¹(g, g) = 0` implies `H¹(L, L) = 0`, i.e. if every derivation of `g` is inner then every
derivation of `L` is inner, and asks: is the converse true? In the comments the asker says that
`g` is not assumed finite-dimensional nor over a field of characteristic zero, so any field and
any dimension are allowed.

The earlier statement mo-332593 formalised the easy direction stated in the post, not the
converse that the post asks about.

Here `main` is the converse itself, with the asker's quantifiers: for every field `K` and all
Lie algebras `L`, `g` over `K`, every surjective Lie algebra morphism `π : L → g` whose kernel
lies in the centre of `L` (a central extension), with `g` simple in Mathlib's sense
(`LieAlgebra.IsSimple`: its only ideals are `⊥` and `⊤`, and it is not abelian) and `L` perfect
(`⁅⊤, ⊤⁆ = ⊤`), if every derivation of `L` is inner then every derivation of `g` is inner.
A derivation `D` is inner when `D = ad x` for some `x` (`LieDerivation.ad`); `H¹(M, M) = 0` for
a Lie algebra `M` says exactly that every derivation of `M` is inner. Lie algebras live in
`Type` (universe 0), which covers every concrete example.

Prior work: G. M. Benkart and R. V. Moody, Derivations, central extensions, and affine Lie
algebras, Algebras Groups Geom. 3 (1986), Thm 2.2 (derivations lift to the universal central
extension, so the converse holds for the universal central extension). In the comments YCor
suggests looking for a counterexample as a quotient of the universal central extension of a
simple Lie algebra with big `H₂` and small nonzero outer derivation algebra. J. Feldvoss and
S. Siciliano, Lie algebras whose derivation algebras are simple (arXiv:2501.15560), Thm 3.1,
characterise when `Der(L)` is simple for such quotients, but give no example in which `g` has
outer derivations; we found no published answer to the question.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_332593_c2

/-- Every derivation of the Lie algebra `M` over `K` is inner, i.e. `H¹(M, M) = 0`. -/
def AllDerivationsInner (K M : Type) [Field K] [LieRing M] [LieAlgebra K M] : Prop :=
  ∀ D : LieDerivation K M M, ∃ x : M, LieDerivation.ad K M x = D

/-- The converse asked in the post: if `π : L → g` is a central extension of a simple Lie algebra
`g` over a field `K` with `L` perfect, and every derivation of `L` is inner, then every derivation
of `g` is inner. -/
theorem main :
    ∀ (K L g : Type) [Field K] [LieRing L] [LieAlgebra K L] [LieRing g] [LieAlgebra K g]
      (π : L →ₗ⁅K⁆ g), Function.Surjective π → π.ker ≤ LieAlgebra.center K L →
      LieAlgebra.IsSimple K g → ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ →
      AllDerivationsInner K L → AllDerivationsInner K g := by
  sorry

end OMA.S_mo_332593_c2

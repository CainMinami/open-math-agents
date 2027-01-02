-- corrects: mo-271067
import Mathlib

/-! # Bijection between conjugacy classes and irreducible complex representations

Source: https://mathoverflow.net/questions/271067
Credit: @yhay81

MathOverflow 271067 discusses the equality between the number of conjugacy classes and the
number of irreducible complex representations of a finite group `G` (and whether a canonical
bijection exists).

The parent statement `mo-271067` used `import Mathlib.Init` and stated only that conjugation
is an equivalence relation and that an element's conjugacy class is a singleton iff it lies
in the center, omitting group algebras, representations, and the cardinality equality.

This corrected edition states the Wedderburn–Burnside bijection theorem for any finite group
`G`: the complex group algebra `MonoidAlgebra ℂ G` decomposes as a product of `n` matrix
algebras `∏_{i : Fin n} M_{d_i}(ℂ)` with `d_i > 0`, where `∑ i, (d i) ^ 2 = Fintype.card G`
and there exists a bijection `ConjClasses G ≃ Fin n` between the conjugacy classes of `G`
and the `n` irreducible complex representations (simple blocks).

Not covered: Monstrous Moonshine, McKay correspondence, or the non-existence of a canonical
(automorphism-equivariant) bijection for general finite groups.
-/

namespace OMA.S_mo_271067_c2

theorem main :
    ∀ (G : Type) [Group G] [Fintype G],
      ∃ (n : ℕ) (d : Fin n → ℕ),
        (∀ i, 0 < d i) ∧
        Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] ((i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ)) ∧
        (∑ i : Fin n, (d i) ^ 2 = Fintype.card G) ∧
        Nonempty (ConjClasses G ≃ Fin n) := by
  sorry

end OMA.S_mo_271067_c2

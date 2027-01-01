-- corrects: mo-269468
import Mathlib

/-!
MathOverflow 269468, preliminary question by Thierry Stulemeijer.
We refute the proposed universal negative by exhibiting a scheme with a
subsequence of nonisomorphic base changes, for every given sequence as in
the question. Indexing starts at exponent two so all substitutions are
automorphisms. The separate limit question is not asserted here.
-/
namespace OMA.S_mo_269468_c2

open AlgebraicGeometry CategoryTheory

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    let K := LaurentSeries (ZMod p)
    let T : K := HahnSeries.single (1 : ℤ) (1 : ZMod p)
    ∀ a : ℕ → (K ≃+* K), (∀ n, a n T = T + T ^ (n + 2)) →
      ∃ X : Over (Spec (CommRingCat.of K)), ∃ n : ℕ → ℕ, StrictMono n ∧
        ∀ k, ¬ Nonempty
          ((Over.pullback (Spec.map (CommRingCat.ofHom (a (n k)).toRingHom))).obj X ≅ X) := by
  sorry

end OMA.S_mo_269468_c2

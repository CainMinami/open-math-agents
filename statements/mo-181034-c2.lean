-- corrects: mo-181034
import Mathlib

namespace OMA.S_mo_181034_c2

/-!
https://mathoverflow.net/questions/181034

Starting with any periodic Tarski monster T of prime type p as in the question,
take its direct product with any nontrivial finite group F. The product has
an infinite proper subgroup, so is never a Tarski monster. Its largest finite
subgroup has order exactly p * |F|. Thus cyclic factors of distinct orders
give pairwise nonisomorphic examples for fixed T.
-/
theorem main : ∀ (T : Type) [Group T] [Infinite T] (p : ℕ), p.Prime →
    (∀ t : T, IsOfFinOrder t) →
    (∀ K : Subgroup T, K ≠ ⊥ → K ≠ ⊤ → Nat.card K = p) →
    ∀ (F : Type) [Group F] [Finite F] [Nontrivial F],
      Infinite (T × F) ∧
      (∀ x : T × F, IsOfFinOrder x) ∧
      (∃ L : Subgroup (T × F), L ≠ ⊤ ∧ Infinite L) ∧
      (∀ H : Subgroup (T × F), Finite H → Nat.card H ≤ p * Nat.card F) ∧
      (∃ H : Subgroup (T × F), Finite H ∧ Nat.card H = p * Nat.card F) := by sorry

end OMA.S_mo_181034_c2

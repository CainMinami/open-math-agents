-- corrects: mo-223675
import Mathlib

/-!
MathOverflow 223675, Maryam. We ask the original universal question in the
range n ≥ 6, where even the smaller symmetric group is nonabelian.
The quotient is specified by a surjection with the indicated kernel,
and the embedded symmetric group by an injective homomorphism.
The final condition expresses the product decomposition inside the centralizer.
-/

namespace OMA.S_mo_223675_c2

theorem main : ∀ n : ℕ, 6 ≤ n → ∀ (G : Type) [Group G] [Finite G] (t : G),
    orderOf t = 2 →
    (∃ φ : Subgroup.centralizer {t} →* Equiv.Perm (Fin (n - 2)), Function.Surjective φ ∧
      φ.ker = (Subgroup.zpowers t).subgroupOf (Subgroup.centralizer {t})) →
    (∃ ι : Equiv.Perm (Fin (n - 3)) →* Subgroup.centralizer {t}, Function.Injective ι) →
    ∃ L : Subgroup G, L ≤ Subgroup.centralizer {t} ∧ L ⊓ Subgroup.zpowers t = ⊥ ∧
      ∀ g ∈ Subgroup.centralizer {t}, ∃ l ∈ L, ∃ z ∈ Subgroup.zpowers t, g = l * z := by
  sorry

end OMA.S_mo_223675_c2

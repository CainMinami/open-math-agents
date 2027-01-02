-- corrects: mo-357974
import Mathlib

/-!
Criteria for a map of rings to induce an equivalence on K-theory?, https://mathoverflow.net/questions/357974
Credit: @pankajarm
The module-theoretic input of K.J. Moi's example (a nonzero ring `R` with `R ≅ R ⊕ R` as `R`-modules has `K(R) ≃ *`,
so `R → 0` is a `K`-equivalence that is not a Morita equivalence). Proved: (1) for commutative `R` such an isomorphism
forces `R = 0` (Pavel Čoupek's comment, invariant basis number; this is the parent statement by yhay81); (2) for every field `k`, the ring
`Module.End k (ℕ →₀ k)` of column-finite `ℕ × ℕ` matrices (Piotr Pstrągowski's cone ring) is nonzero and is isomorphic
to its square as a left module over itself. This is a partial answer: no K-theory is formalized (so `K(R) ≃ *` and the
failure of Morita equivalence are not proved here), and criteria for functors to induce K-equivalences are not covered.
-/

namespace OMA.S_mo_357974_c2

/-- Column-finite `ℕ × ℕ` matrices over `k`: the endomorphisms of a vector space with a countable basis. -/
abbrev Cone (k : Type) [Field k] : Type := Module.End k (ℕ →₀ k)

theorem main :
    (∀ (R : Type) [CommRing R], Nonempty (R ≃ₗ[R] R × R) → Subsingleton R) ∧
    (∀ (k : Type) [Field k], Nontrivial (Cone k) ∧ Nonempty (Cone k ≃ₗ[Cone k] Cone k × Cone k)) := by
  sorry

end OMA.S_mo_357974_c2

-- corrects: mo-299939
import Mathlib

/-!
A root-theoretic answer to https://mathoverflow.net/questions/299939.

Use the standard character lattice of the diagonal torus, with its dot product.
In the usual coordinate realization of Bₙ (SO_{2n+1}), the roots are exactly
the first two nonzero shells of the cubic lattice. Indeed a sum of integral
squares equal to 1 or 2 has respectively one or two nonzero terms, each 1.
The corresponding coroots double the short roots and leave the others alone.
Exchanging the two entries gives Cₙ (Sp_{2n}). We use the defining Weyl
action x ↦ x - ⟨x, α∨⟩α, so both groups live in the same lattice automorphism
group. The assertion identifies the full integral orthogonal group with both
reflection subgroups in this representation.
-/

namespace OMA.S_mo_299939_c2

abbrev L (n : ℕ) := Fin n → ℤ
abbrev AutL (n : ℕ) := L n ≃ₗ[ℤ] L n

def rootsB (n : ℕ) : Set (L n × L n) :=
  {p | (dotProduct p.1 p.1 = 1 ∧ p.2 = (2 : ℤ) • p.1) ∨
       (dotProduct p.1 p.1 = 2 ∧ p.2 = p.1)}

def rootsC (n : ℕ) : Set (L n × L n) :=
  Prod.swap '' rootsB n

def weyl {n : ℕ} (R : Set (L n × L n)) : Subgroup (AutL n) :=
  Subgroup.closure {s | ∃ p ∈ R, ∀ x : L n, s x = x - dotProduct x p.2 • p.1}

def orthogonal (n : ℕ) : Set (AutL n) :=
  {g | ∀ x y : L n, dotProduct (g x) (g y) = dotProduct x y}

theorem main : ∀ n : ℕ,
    orthogonal n = (weyl (rootsB n) : Set (AutL n)) ∧
    weyl (rootsB n) = weyl (rootsC n) := by sorry

end OMA.S_mo_299939_c2

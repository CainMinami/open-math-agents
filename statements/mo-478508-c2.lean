-- corrects: mo-478508
import Mathlib

/-!
# Minimum number of evaluations determining a group cohomology class

https://mathoverflow.net/questions/478508

For every finite group and every degree, the answer is a finite search using
only integer matrices. For each set of columns S, append their unit vectors
to the matrix of the incoming bar boundary. Check whether the resulting
integer column lattice contains the kernel of the outgoing boundary.
These tests can be performed by Smith normal form. In particular take
G = Multiplicative (ZMod m) and n = 3 for any positive m.

Cochains are linear maps on free integral chains, so their values on the
basis are arbitrary functions on tuples. We use the full inhomogeneous
bar complex with trivial action and write U(1) additively as ℝ/ℤ.
-/

namespace OMA.S_mo_478508_c2

noncomputable section

abbrev Chain (G : Type) (n : ℕ) := (Fin n → G) →₀ ℤ
abbrev Cochain (G : Type) (n : ℕ) := Chain G n →ₗ[ℤ] AddCircle (1 : ℝ)

variable (G : Type) [Group G]

def boundary : (n : ℕ) → Chain G n →ₗ[ℤ] Chain G (n - 1)
  | 0 => 0
  | n + 1 => (groupHomology.inhomogeneousChains.d (Rep.trivial ℤ G ℤ) n).hom

variable (n : ℕ)

def IsCocycle (f : Cochain G n) : Prop :=
  f.comp (boundary G (n + 1)) = 0

def Determines (S : Finset (Fin n → G)) : Prop :=
  ∀ f g : Cochain G n, IsCocycle G n f → IsCocycle G n g →
    (∀ t ∈ S, f (Finsupp.single t 1) = g (Finsupp.single t 1)) →
    ∃ b : Cochain G (n - 1), f - g = b.comp (boundary G n)

def lattice (S : Finset (Fin n → G)) : Submodule ℤ (Chain G n) :=
  LinearMap.range (boundary G (n + 1)) ⊔
    Submodule.span ℤ ((fun t => Finsupp.single t (1 : ℤ)) '' (S : Set (Fin n → G)))

def minimumByMatrices : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n → G), S.card = k ∧
    LinearMap.ker (boundary G n) ≤ lattice G n S}

theorem main :
    ∀ (G : Type) [Group G] (n : ℕ) [Fintype G],
    IsLeast {k : ℕ | ∃ S : Finset (Fin n → G), S.card = k ∧ Determines G n S}
      (minimumByMatrices G n) := by sorry

end
end OMA.S_mo_478508_c2

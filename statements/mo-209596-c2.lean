-- corrects: mo-209596
import Mathlib

namespace OMA.S_mo_209596_c2

/-!
MathOverflow 209596 asks for less elementary combinatorial consequences of
Poincaré duality. We give the example singled out by the author, in the
generalized Dehn–Sommerville form for closed homology manifolds.
See V. Klee, "A combinatorial analogue of Poincaré's duality theorem",
Canad. J. Math. 16 (1964), 517–531.

K lists the faces including the empty face, with dimension d - 1.
For a nonempty face s, compactly supported cochains on the open star
are relative simplicial cochains modulo the costar. We index by cardinality
(degree i - 1) and work mod 2 so incidence signs disappear. The open star
is contractible, so local Poincaré duality identifies its compactly supported
cohomology in degree i - 1 with the homology of a point in degree d - i.
We use this local duality as input, without assuming any Euler characteristic
identities. The conclusion is the face polynomial reflection law, even with
independent vertex weights. Equal weights give Klee's relations, with the
empty-face correction vanishing for spheres.
-/

open Finset

def cells {n : ℕ} (K : Finset (Finset (Fin n))) (s : Finset (Fin n)) (i : ℕ) :=
  K.filter fun t => s ⊆ t ∧ t.card = i

abbrev Cochains {n : ℕ} (K : Finset (Finset (Fin n))) (s : Finset (Fin n)) (i : ℕ) :=
  ↥(cells K s i) → ZMod 2

def cob {n : ℕ} (K : Finset (Finset (Fin n))) (s : Finset (Fin n)) (i : ℕ) :
    Cochains K s i →ₗ[ZMod 2] Cochains K s (i + 1) where
  toFun f t := ∑ u : ↥(cells K s i), if u.val ⊆ t.val then f u else 0
  map_add' f g := by
    ext t
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    split <;> simp
  map_smul' a f := by
    ext t
    simp [Finset.mul_sum]

def LocalDuality {n : ℕ} (K : Finset (Finset (Fin n))) (s : Finset (Fin n)) (d : ℕ) : Prop :=
  ∀ i < d,
    LinearMap.range (cob K s i) ≤ LinearMap.ker (cob K s (i+1)) ∧
    Nonempty ((LinearMap.ker (cob K s (i+1)) ⧸
      (LinearMap.range (cob K s i)).comap (LinearMap.ker (cob K s (i+1))).subtype) ≃ₗ[ZMod 2]
      (Fin (if i+1 = d then 1 else 0) → ZMod 2))

theorem main : ∀ (n d : ℕ) (K : Finset (Finset (Fin n))), 0 < d → ∅ ∈ K →
    (∀ t ∈ K, t.card ≤ d) → (∀ t ∈ K, ∀ s ⊆ t, s ∈ K) →
    (∀ s ∈ K, s.Nonempty → LocalDuality K s d) →
    ∀ x : Fin n → ℤ,
      (∑ t ∈ K, (-1 : ℤ)^t.card * ∏ v ∈ t, (1 + x v)) =
        (-1 : ℤ)^d * (∑ s ∈ K, ∏ v ∈ s, x v) +
          ((∑ t ∈ K, (-1 : ℤ)^t.card) - (-1 : ℤ)^d) := by sorry

end OMA.S_mo_209596_c2

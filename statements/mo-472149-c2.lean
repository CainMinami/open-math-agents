-- corrects: mo-472149
import Mathlib

/-!
# Exact expected second Betti number of three random copies of an STS

https://mathoverflow.net/questions/472149

For each possible triangle set T, use inclusion-exclusion on its missing
triangles. Only single-permutation containment counts are needed. The
coefficient of the resulting probability is the binary logarithm of the
number of binary face labellings of even sum at every edge. This gives a
finite exact formula, potentially exponential, without an asymptotic claim.
-/

namespace OMA.S_mo_472149_c2

open Finset
noncomputable section
variable {n : ℕ}

abbrev Faces (n : ℕ) := Finset (Finset (Fin n))
abbrev Edge (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

def IsSTS (S : Faces n) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧ ∀ e : Edge n, ∃! t, t ∈ S ∧ e.val ⊆ t

def relabel (S : Faces n) (π : Equiv.Perm (Fin n)) : Faces n :=
  S.image fun t => t.map π.toEmbedding

/-- The full one-skeleton indexes the rows. Over F₂ signs disappear. -/
def boundary (T : Faces n) : (↥T → ZMod 2) →ₗ[ZMod 2] (Edge n → ZMod 2) where
  toFun x e := ∑ t : ↥T, if e.val ⊆ t.val then x t else 0
  map_add' x y := by
    ext e
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  map_smul' a x := by
    ext e
    simp [Finset.mul_sum, mul_ite]

/-- There are no 3-simplices, so H₂ is the kernel itself. -/
def betti (T : Faces n) : ℕ := Module.finrank (ZMod 2) (LinearMap.ker (boundary T))

def evenCount (T : Faces n) : ℕ :=
  #{x : ↥T → ZMod 2 | ∀ e : Edge n, (∑ t : ↥T, if e.val ⊆ t.val then x t else 0) = 0}

def hits (S T : Faces n) : ℚ :=
  ∑ π : Equiv.Perm (Fin n), if relabel S π ⊆ T then (1 : ℚ) else 0

theorem main : ∀ (n : ℕ), (n % 6 = 1 ∨ n % 6 = 3) →
    ∀ S : Faces n, IsSTS S →
    (∑ π : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
      (betti (relabel S π ∪ relabel S ρ ∪ relabel S σ) : ℚ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ^ 3 =
    (∑ T ∈ (univ.powersetCard 3 : Faces n).powerset,
      (Nat.log 2 (evenCount T) : ℚ) *
        ∑ U ∈ T.powerset, (-1 : ℚ) ^ U.card * hits S (T \ U) ^ 3) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ^ 3 := by sorry

end
end OMA.S_mo_472149_c2

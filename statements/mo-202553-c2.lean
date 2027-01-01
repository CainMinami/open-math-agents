-- corrects: mo-202553
import Mathlib

/-!
MathOverflow 202553, https://mathoverflow.net/questions/202553

On a normal affine variety X = Spec R let U be the complement of the
effective Cartier divisor defined by D. On the principal opens covering U,
contraction after localization gives the following closure ideal.
-/

namespace OMA.S_mo_202553_c2

def closureIdeal {R : Type*} [CommRing R] (D I : Ideal R) : Ideal R where
  carrier := {f | ∀ s ∈ D, ∃ n : ℕ, s ^ n * f ∈ I}
  zero_mem' := fun s _ => ⟨0, by simp⟩
  add_mem' := by
    intro f g hf hg s hs
    obtain ⟨m, hm⟩ := hf s hs
    obtain ⟨n, hn⟩ := hg s hs
    refine ⟨m + n, ?_⟩
    convert I.add_mem (I.mul_mem_left (s ^ n) hm) (I.mul_mem_left (s ^ m) hn) using 1
    rw [pow_add]
    ring
  smul_mem' := by
    intro a f hf s hs
    obtain ⟨n, hn⟩ := hf s hs
    exact ⟨n, by simpa only [smul_eq_mul, mul_left_comm (s ^ n)] using I.mul_mem_left a hn⟩

/-- On a principal open cover, D is generated locally by a nonzero d.
The cover elements t clear denominators for all generators of D at once.
This is possible since D is finitely generated, by taking powers of the
cover elements. Nonzero elements are regular in our domain. -/
def CartierBoundary {R : Type} [CommRing R] (D : Ideal R) : Prop :=
  ∃ S : Set R, Ideal.span S = ⊤ ∧
    ∀ t ∈ S, ∃ d ∈ D, d ≠ 0 ∧ ∀ y ∈ D, d ∣ t * y

/-- Equality on D is required for the intersection of the closures.
For a nonempty family this follows in particular from equality on D
with each individual closure, as in the question. -/
theorem main :
    ∀ (k R ι : Type) [Field k] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
      [Algebra k R] [Algebra.FiniteType k R] (D : Ideal R) (H : ι → Ideal R),
      CartierBoundary D →
      closureIdeal D (⨆ j, H j) ⊔ D = (⨆ i, closureIdeal D (H i)) ⊔ D →
      closureIdeal D (⨆ i, H i) = ⨆ i, closureIdeal D (H i) := by
  sorry

end OMA.S_mo_202553_c2

-- corrects: mo-412231
import Mathlib

/-!
Representing Outer Automorphisms by Outer Matrix Conjugation for MCG?, https://mathoverflow.net/questions/412231
Credit: @pankajarm
For a faithful representation ρ : G → GL_n(K) of any group (a surface group π₁ in the question), conjugation by matrices
normalizing ρ(G) gives a homomorphism from the normalizer to Out(G). Its kernel is ρ(G) times the centralizer of ρ(G); the
earlier statement forgot this centralizer, which always contains the scalar matrices. The image has finite index in Out(G)
if and only if the representations ρ ∘ a, a ∈ Aut(G), fall into finitely many conjugacy classes.
This is a partial answer: it turns the question into a finite-orbit condition on the class of ρ; whether a closed surface
group has a faithful ρ with this property is not covered.
-/

namespace OMA.S_mo_412231_c2

open Matrix

/-- The inner automorphisms form a normal subgroup. -/
instance innNormal (G : Type) [Group G] : (MulAut.conj (G := G)).range.Normal :=
  ⟨by rintro _ ⟨g, rfl⟩ a; exact ⟨a g, by ext x; simp⟩⟩

/-- The outer automorphism group. -/
abbrev Out (G : Type) [Group G] : Type := MulAut G ⧸ (MulAut.conj (G := G)).range

/-- All representations conjugate to `ρ ∘ a`. -/
def twistClass {G K : Type} [Group G] [Field K] {n : ℕ} (ρ : G →* GL (Fin n) K) (a : MulAut G) :
    Set (G →* GL (Fin n) K) :=
  {σ | ∃ M : GL (Fin n) K, ∀ x, σ x = M * ρ (a x) * M⁻¹}

theorem main : ∀ (G K : Type) [Group G] [Field K] (n : ℕ) (ρ : G →* GL (Fin n) K),
    Function.Injective ρ →
    ∃ φ : Subgroup.normalizer (ρ.range : Set (GL (Fin n) K)) →* Out G,
      (∀ M (a : MulAut G), (∀ x, ρ (a x) = M.1 * ρ x * M.1⁻¹) → φ M = QuotientGroup.mk a) ∧
      (∀ M, φ M = 1 ↔ ∃ g : G, ∃ z ∈ Subgroup.centralizer (ρ.range : Set (GL (Fin n) K)),
        M.1 = ρ g * z) ∧
      (φ.range.FiniteIndex ↔ (Set.range (twistClass ρ)).Finite) := by sorry

end OMA.S_mo_412231_c2

-- corrects: mo-405305
import Mathlib

/-!
MathOverflow 405305, Martin Rubey. On a finite ground set, binary disjoint
unions suffice. Membership in the generated system is specified independently
by quantifying over all Dynkin systems containing the input.

Each round processes only newly discovered sets against the current family.
For m generated sets this tests at most m² ordered pairs for disjointness,
before a final minimality filter. The fuel bound does not enumerate the powerset.
-/
namespace OMA.S_mo_405305_c2

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def dynkin (D : Set (Finset Ω)) : Prop :=
  Finset.univ ∈ D ∧ (∀ A ∈ D, Aᶜ ∈ D) ∧
    ∀ A ∈ D, ∀ B ∈ D, Disjoint A B → A ∪ B ∈ D

def generated (E : Finset (Finset Ω)) (A : Finset Ω) : Prop :=
  ∀ D : Set (Finset Ω), dynkin D → (∀ B ∈ E, B ∈ D) → A ∈ D

def expand (K F : Finset (Finset Ω)) : Finset (Finset Ω) :=
  K ∪ (F.image (fun A => Aᶜ) ∪
    F.biUnion (fun A => (K.filter (fun B => Disjoint A B)).image (fun B => A ∪ B)))

def scan : ℕ → Finset (Finset Ω) → Finset (Finset Ω) → Finset (Finset Ω)
  | 0, _, K => K
  | n+1, P, K => if P = K then K else scan n K (expand K (K \ P))

def minima (E : Finset (Finset Ω)) : Finset (Finset Ω) :=
  let K := scan (2 ^ Fintype.card Ω) ∅ (insert Finset.univ E)
  K.filter fun A => A.Nonempty ∧ ∀ B ∈ K, B.Nonempty → B ⊆ A → B = A

theorem main :
    ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (E : Finset (Finset Ω)) (A : Finset Ω),
      A ∈ minima E ↔ generated E A ∧ A.Nonempty ∧
        ∀ B : Finset Ω, generated E B → B.Nonempty → B ⊆ A → B = A := by sorry

end OMA.S_mo_405305_c2

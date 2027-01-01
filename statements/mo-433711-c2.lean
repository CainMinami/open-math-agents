-- corrects: mo-433711
import Mathlib

/-!
# Simon Henry's conjectured presentation of the two-colour subgroup
https://mathoverflow.net/questions/433711

We use the Birman–Ko–Lee presentation of B_n (indices start at zero).
The chord (i,j) denotes the band generator a_{j,i}, namely
σ_{j-1} ⋯ σ_{i+1} σ_i σ_{i+1}⁻¹ ⋯ σ_{j-1}⁻¹.
In particular (0,2) gives σ₁ σ₀ σ₁⁻¹ in zero-based notation.

The presentation question is stated by its universal property. For every
target group, assignments satisfying exactly the proposed list of relations
must extend uniquely to homomorphisms on the actual subgroup, and conversely.
-/

namespace OMA.S_mo_433711_c2

structure Chord (n : ℕ) where
  lo : Fin n
  hi : Fin n
  lt : lo < hi

variable {n : ℕ}

/-- Disjoint or properly nested intervals, with four distinct endpoints. -/
def separate (a b : Chord n) : Prop :=
  a.hi < b.lo ∨ b.hi < a.lo ∨
  (a.lo < b.lo ∧ b.hi < a.hi) ∨ (b.lo < a.lo ∧ a.hi < b.hi)

/-- Commuting bands and the two equalities of the BKL triangle relation. -/
def bandRels (n : ℕ) : Set (FreeGroup (Chord n)) :=
  let g := FreeGroup.of (α := Chord n)
  {r | (∃ a b, separate a b ∧ r = g a * g b * (g b * g a)⁻¹) ∨
       (∃ a b c, a.hi = b.lo ∧ c.lo = a.lo ∧ c.hi = b.hi ∧
         (r = g b * g a * (g c * g b)⁻¹ ∨ r = g b * g a * (g a * g c)⁻¹))}

abbrev B (n : ℕ) := PresentedGroup (bandRels n)

def band (a : Chord n) : B n := PresentedGroup.of a

/-- Consecutive points in one colour class. -/
def consecutive (P : Fin n → Bool) (a : Chord n) : Prop :=
  P a.lo = P a.hi ∧ ∀ k, a.lo < k → k < a.hi → P k ≠ P a.lo

abbrev Gen (P : Fin n → Bool) := {a : Chord n // consecutive P a}

def T (P : Fin n → Bool) : Subgroup (B n) :=
  Subgroup.closure (Set.range fun a : Gen P => band a.val)

def twist {P : Fin n → Bool} (a : Gen P) : T P :=
  ⟨band a.val, Subgroup.subset_closure ⟨a, rfl⟩⟩

/-- Same-colour neighbours braid. All disjoint or nested pairs commute.
Interlaced pairs carry no defining relation. -/
def artin {P : Fin n → Bool} {G : Type} [Group G] (f : Gen P → G) : Prop :=
  (∀ a b : Gen P, a.val.hi = b.val.lo → f a * f b * f a = f b * f a * f b) ∧
  (∀ a b : Gen P, separate a.val b.val → f a * f b = f b * f a)

theorem main : ∀ (n : ℕ) (P : Fin n → Bool) (G : Type) [Group G] (f : Gen P → G),
    artin f ↔ ∃! φ : T P →* G, ∀ a, φ (twist a) = f a := by sorry

end OMA.S_mo_433711_c2

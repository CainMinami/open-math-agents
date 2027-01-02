-- corrects: mo-90624
import Mathlib

namespace OMA.S_mo_90624_c2

/-!
https://mathoverflow.net/questions/90624
We answer the request for descending properties by a family of divisorial
chain conditions, and isolate the remaining obstruction for right Noetherianity.
All fractions are right fractions. Inside D, clearing by an element of S
expresses exactly membership in the right Ore localization (the Ore equations
follow by clearing s⁻¹r). Right ideals are written as subsets of D.
-/

variable {D : Type} [DivisionRing D]

def RightLocalization (R L : Subring D) (S : Submonoid D) : Prop :=
  R ≤ L ∧ (∀ s ∈ S, s ∈ R ∧ s ≠ 0 ∧ s⁻¹ ∈ L) ∧
  ∀ x ∈ L, ∃ s ∈ S, x * s ∈ R

def RightIdealIn (A : Subring D) (I : Set D) : Prop :=
  I ⊆ (A : Set D) ∧ 0 ∈ I ∧ (∀ x ∈ I, ∀ y ∈ I, x - y ∈ I) ∧
  ∀ x ∈ I, ∀ a ∈ A, x * a ∈ I

def Stops {X : Type} (C : ℕ → Set X) : Prop :=
  ∃ n, ∀ m ≥ n, C m = C n

def RightNoeth (A : Subring D) : Prop :=
  ∀ C : ℕ → Set D, Monotone C → (∀ n, RightIdealIn A (C n)) → Stops C

/-- ACC on integral submodules cut out by fractional linear forms.
In rank one these are intersections of fractional principal right ideals
inside A, giving the right divisorial ACC. -/
def DivACC (A : Subring D) (r : ℕ) : Prop :=
  ∀ C : ℕ → Set (Fin r → D), Monotone C →
    (∀ n, ∃ Q : Set (Fin r → D), ∀ x, x ∈ C n ↔
      (∀ j, x j ∈ A) ∧ ∀ q ∈ Q, (∑ j, q j * x j) ∈ A) → Stops C

def Sat (R L : Subring D) (I : Set D) : Set D :=
  {x | x ∈ R ∧ ∃ s ∈ R, s ≠ 0 ∧ s⁻¹ ∈ L ∧ x * s ∈ I}

/-- The second clause tests only chains indistinguishable after clearing
local denominators. It makes no extra covering assumption. -/
theorem main :
    ∀ (D : Type) [DivisionRing D] (R : Subring D),
    (∃ a ∈ R, ∃ b ∈ R, a * b ≠ b * a) →
    (∀ x : D, ∃ s ∈ R, s ≠ 0 ∧ x * s ∈ R) →
    ∀ (k : ℕ) (S : Fin k → Submonoid D) (L : Fin k → Subring D),
    (∀ i, RightLocalization R (L i) (S i)) →
    (⨅ i, L i) = R →
    (∀ r, (∀ i, DivACC (L i) r) → DivACC R r) ∧
    ((∀ i, RightNoeth (L i)) →
      (RightNoeth R ↔ ∀ C : ℕ → Set D, Monotone C →
        (∀ n, RightIdealIn R (C n)) →
        (∀ i n, Sat R (L i) (C n) = Sat R (L i) (C 0)) → Stops C)) := by sorry

end OMA.S_mo_90624_c2

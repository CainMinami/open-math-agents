-- corrects: mo-56749
import Mathlib

/-!
# Recognizing additive sets
https://mathoverflow.net/questions/56749

For arbitrary integer sets the maximal compatible second summand gives
a criterion even for infinite targets. For finite inputs the three Boolean
tests search bounded candidate families. The flag selects equality (true)
or containment (false). Positive size bounds allow singleton summands
to be excluded. The specifications quantify over unrestricted locations.
-/
namespace OMA.S_mo_56749_c2
open scoped Pointwise

def partners (S A : Set ℤ) : Set ℤ := {b | ∀ a ∈ A, a + b ∈ S}

def fits (exactMode : Bool) (S T : Finset ℤ) : Prop :=
  T ⊆ S ∧ (exactMode = true → S ⊆ T)

instance (e : Bool) (S T : Finset ℤ) : Decidable (fits e S T) := by
  unfold fits
  infer_instance

def sumTest (e : Bool) (S : Finset ℤ) (m n : ℕ) : Bool :=
  decide (∃ A ∈ (S - S).powerset, ∃ B ∈ S.powerset,
    m ≤ A.card ∧ n ≤ B.card ∧ fits e S (A + B))

def tripleTest (e : Bool) (S : Finset ℤ) (m : ℕ) : Bool :=
  decide (∃ A ∈ (S.image (fun x : ℤ => x / 3)).powerset,
    m ≤ A.card ∧ fits e S (A + A + A))

def diffTest (e : Bool) (S : Finset ℤ) (m : ℕ) : Bool :=
  decide (∃ A ∈ S.powerset,
    m ≤ A.card ∧ fits e S ((A + A) - (A + A)))

theorem main :
    (∀ S A : Set ℤ, (∃ B : Set ℤ, B.Nontrivial ∧ A + B = S) ↔
      (partners S A).Nontrivial ∧ S ⊆ A + partners S A) ∧
    ∀ (S : Finset ℤ) (e : Bool) (m n : ℕ), 0 < m → 0 < n →
      (sumTest e S m n = true ↔ ∃ A B : Finset ℤ,
        m ≤ A.card ∧ n ≤ B.card ∧ fits e S (A + B)) ∧
      (tripleTest e S m = true ↔ ∃ A : Finset ℤ,
        m ≤ A.card ∧ fits e S (A + A + A)) ∧
      (diffTest e S m = true ↔ ∃ A : Finset ℤ,
        m ≤ A.card ∧ fits e S ((A + A) - (A + A))) := by sorry

end OMA.S_mo_56749_c2

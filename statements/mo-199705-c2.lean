-- corrects: mo-199705
import Mathlib

/-! # Unramified extensions of a given degree
https://mathoverflow.net/questions/199705

The discriminant tower formula detects ramification at finite primes.
If real places are included, each real embedding must also have all n
extensions real. The catalogue depends only on two absolute integers.
-/
namespace OMA.S_mo_199705_c2
open NumberField Module Polynomial

abbrev Candidate := { F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F }

def catalogue (d D : ℕ) : Set Candidate :=
  { F | letI : NumberField F.val := @NumberField.mk _ _ inferInstance F.prop
        finrank ℚ F.val = d ∧ (discr F.val).natAbs = D }

noncomputable def realCount (E : Type) [Field E] [NumberField E] : ℕ :=
  Nat.card (E →ₐ[ℚ] ℝ)

variable (K : Type) [Field K] [NumberField K] (n : ℕ) (atInfinity : Bool)

def HasExtension : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
    finrank K L = n ∧ (discr L).natAbs = (discr K).natAbs ^ n ∧
    (atInfinity = true → realCount L = realCount K * n)

/-- A root test in a finite list of absolute fields, with no K-algebra input. -/
def RootTest (b : PowerBasis ℚ K) : Prop :=
  ∃ F ∈ catalogue (finrank ℚ K * n) ((discr K).natAbs ^ n),
    letI : NumberField F.val := @NumberField.mk _ _ inferInstance F.prop
    (atInfinity = true → realCount F.val = realCount K * n) ∧
    ∃ x : F.val, aeval x (minpoly ℚ b.gen) = 0

theorem main :
    (¬ ∀ (E : Type) [Field E] [NumberField E], 1 < finrank ℚ E →
      ∀ m : ℕ, 0 < m → HasExtension E m false) ∧
    (∀ d D : ℕ, (catalogue d D).Finite) ∧
    ∀ (E : Type) [Field E] [NumberField E], 1 < finrank ℚ E →
      ∀ m : ℕ, 0 < m → ∀ inf : Bool,
        HasExtension E m inf ↔ RootTest E m inf (Field.powerBasisOfFiniteOfSeparable ℚ E) := by sorry

end OMA.S_mo_199705_c2

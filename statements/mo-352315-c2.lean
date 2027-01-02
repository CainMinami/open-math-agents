-- corrects: mo-352315
import Mathlib

/-!
MathOverflow 352315. Three branch points, connected covers, with weight
one over the order of the automorphism group. The program counts labelled
pairs and recovers the third permutation from the product constraint.
-/
namespace OMA.S_mo_352315_c2

abbrev P (d : ℕ) := Equiv.Perm (Fin d)
abbrev T (d : ℕ) := P d × P d × P d

def admissible (d g : ℕ) (a b c : Multiset ℕ) : Prop :=
  1 ≤ d ∧ a.sum = d ∧ b.sum = d ∧ c.sum = d ∧ 0 ∉ a + b + c ∧
    a.card + b.card + c.card + 2 * g = d + 2

instance (d g a b c) : Decidable (admissible d g a b c) := by
  unfold admissible
  infer_instance

variable {d : ℕ}

/-- Include the fixed points omitted by cycleType. -/
def profile (p : P d) :=
  p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1

/-- A nonempty invariant subset must be the whole fibre. -/
def connected (t : T d) : Prop :=
  ∀ U : Finset (Fin d), (∀ i ∈ U, t.1 i ∈ U ∧ t.2.1 i ∈ U ∧ t.2.2 i ∈ U) →
    U = ∅ ∨ U = Finset.univ

def valid (a b c : Multiset ℕ) (t : T d) : Prop :=
  profile t.1 = a ∧ profile t.2.1 = b ∧ profile t.2.2 = c ∧
    t.1 * t.2.1 * t.2.2 = 1 ∧ connected t

def conjT (s : P d) (t : T d) : T d :=
  (s * t.1 * s⁻¹, s * t.2.1 * s⁻¹, s * t.2.2 * s⁻¹)

def related (x y : T d) := ∃ s : P d, conjT s x = y

def aut (t : T d) := (Finset.univ.filter fun s : P d => conjT s t = t).card

def transversal (a b c : Multiset ℕ) (R : Finset (T d)) : Prop :=
  (∀ r ∈ R, valid a b c r) ∧ (∀ t, valid a b c t → ∃! r, r ∈ R ∧ related r t)

def completePair (p : P d × P d) : T d := (p.1, p.2, (p.1 * p.2)⁻¹)

def passes (a b c : Multiset ℕ) (p : P d × P d) : Prop :=
  profile p.1 = a ∧ profile p.2 = b ∧ profile (p.1 * p.2)⁻¹ = c ∧ connected (completePair p)

instance (a b c) (p : P d × P d) : Decidable (passes a b c p) := by
  unfold passes connected
  infer_instance

def compute (d g : ℕ) (a b c : Multiset ℕ) : Option ℚ :=
  if admissible d g a b c then
    some (((Finset.univ.filter (passes (d := d) a b c)).card : ℚ) / d.factorial)
  else none

theorem main : ∀ (d g : ℕ) (a b c : Multiset ℕ),
    (compute d g a b c = none ↔ ¬ admissible d g a b c) ∧
    (admissible d g a b c →
      (∃ R : Finset (T d), transversal a b c R) ∧
      ∀ R : Finset (T d), transversal a b c R →
        compute d g a b c = some (∑ r ∈ R, (aut r : ℚ)⁻¹)) := by sorry

end OMA.S_mo_352315_c2

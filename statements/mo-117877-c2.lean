-- corrects: mo-117877
import Mathlib

/-!
MathOverflow 117877. We determine the sharp uniform relative gap.
Use the complete residue system 1,...,n. For positive n the difference
a+b-2c lies strictly between -2n and 2n, so the only extra forbidden
equalities modulo n correspond to the two multiples ±n.
-/
namespace OMA.S_mo_117877_c2

def Free (s : Finset ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → a+b ≠ 2*c

def CyclicFree (n : ℕ) (s : Finset ℕ) : Prop :=
  Free s ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
    a+b ≠ 2*c+n ∧ a+b+n ≠ 2*c

noncomputable def extremum (n : ℕ) (P : Finset ℕ → Prop) : ℕ :=
  sSup {k : ℕ | ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 n ∧ P s ∧ s.card = k}

noncomputable def e3Nat (n : ℕ) := extremum n Free
noncomputable def e3Mod (n : ℕ) := extremum n (CyclicFree n)

theorem main :
    (∀ n : ℕ, 1 ≤ n → e3Mod n ≤ e3Nat n ∧
      2 * (e3Nat n - e3Mod n) ≤ e3Nat n) ∧
    e3Nat 5 = 4 ∧ e3Mod 5 = 2 := by sorry

end OMA.S_mo_117877_c2

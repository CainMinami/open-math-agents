-- corrects: oeis-a147305
import Mathlib

/-!
A147305 lists B in the record search of A147306. We formalize the first
entry and the conditional finiteness claim of A147306. Indices are (C,A),
so separate improvements at the same C count separately.
-/
namespace OMA.S_oeis_a147305_c2

def rad (n : ℕ) : ℕ := n.primeFactors.prod id

noncomputable def merit (a b : ℕ) : ℝ :=
  Real.log (↑(a + b : ℕ)) / Real.log (↑(rad (a * b * (a + b))))

/-- The finite-exceptions formulation of ABC in logarithmic quality. -/
def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
      1 + ε < merit p.1 p.2}.Finite

def eligible (c a : ℕ) : Prop :=
  (∃ i j : ℕ, c = 6 * 2^i * 3^j) ∧
  0 < a ∧ a ≤ c / 2 ∧ Nat.Coprime a (c - a)

def recordAt (c a : ℕ) : Prop :=
  eligible c a ∧ ∀ d x, eligible d x → (d < c ∨ d = c ∧ x < a) →
    merit x (d - x) < merit a (c - a)

def entries : Set ((ℕ × ℕ) × ℕ) :=
  {t | recordAt t.1.1 t.1.2 ∧ t.2 = t.1.1 - t.1.2}

theorem main : ((6, 1), 5) ∈ entries ∧ (ABC → entries.Finite) := by sorry

end OMA.S_oeis_a147305_c2

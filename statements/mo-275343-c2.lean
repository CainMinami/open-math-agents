-- corrects: mo-275343
import Mathlib

/-!
MathOverflow 275343. The two copies of Fin n label points and lines separately.
G p l records incidence in either direction. Automorphisms preserve the two sorts.
A matching sends each line to a distinct incident point. Relabeling can interchange
the two parity classes, so the criterion allows either class to be larger.
-/
namespace OMA.S_mo_275343_c2

variable {n : ℕ}

def incidence (G : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if G i j then 1 else 0

def matchings (G : Fin n → Fin n → Bool) (s : ℤˣ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    Equiv.Perm.sign σ = s ∧ ∀ j, G (σ j) j = true).card

def pointTransitive (G : Fin n → Fin n → Bool) : Prop :=
  ∀ x y, ∃ p q : Equiv.Perm (Fin n), p x = y ∧ ∀ i j, G (p i) (q j) = G i j

def lineTransitive (G : Fin n → Fin n → Bool) : Prop :=
  ∀ x y, ∃ p q : Equiv.Perm (Fin n), q x = y ∧ ∀ i j, G (p i) (q j) = G i j

noncomputable def multiplicity (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℕ :=
  Nat.card {j // (fun i => A i j) = v}

def rowTest (A : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ x y, ∃ p : Equiv.Perm (Fin n), p x = y ∧
    ∀ v, multiplicity (A.submatrix p id) v = multiplicity A v

theorem main : ∀ (n : ℕ) (G : Fin n → Fin n → Bool),
    (((incidence G).det = 1 ∨ (incidence G).det = -1) ↔
      (matchings G 1 = matchings G (-1) + 1 ∨ matchings G (-1) = matchings G 1 + 1)) ∧
    (pointTransitive G ↔ rowTest (incidence G)) ∧
    (lineTransitive G ↔ rowTest (incidence G).transpose) := by sorry

end OMA.S_mo_275343_c2

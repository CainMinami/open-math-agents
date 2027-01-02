-- corrects: mo-364984
import Mathlib

/-!
For the nonnegative column-stochastic systems of the source, the obstruction
besides existence is an exact cycle of the unrounded linear map. Positive
diagonal rules it out. Unit rounding from ones finds the componentwise least
solution. Source https://mathoverflow.net/questions/364984
-/
namespace OMA.S_mo_364984_c2

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℕ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℚ

def lin (A : Mat n) (x : Vec n) (i : Fin n) : ℚ := ∑ j, A i j * x j

def Pos (x : Vec n) := ∀ i, 0 < x i
def Sol (A : Mat n) (x : Vec n) := Pos x ∧ ∀ i, lin A x i = x i

def step (A : Mat n) (d x : Vec n) : Vec n :=
  fun i => d i * ⌈lin A x i / d i⌉₊

def Works (A : Mat n) (d : Vec n) :=
  ∀ x : Vec n, Pos x → ∃ k : ℕ, Sol A ((step A d)^[k] x) ∧
    step A d ((step A d)^[k] x) = (step A d)^[k] x

def Rigid (A : Mat n) :=
  ∀ u : ℕ → Vec n, (∀ t, Pos (u t)) →
    (∀ t i, lin A (u t) i = u (t+1) i) →
    ∀ p : ℕ, 0 < p → (∀ t, u (t+p) = u t) → u 1 = u 0

theorem main : ∀ (n : ℕ) (A : Mat n) (d : Vec n),
    (∀ i j, 0 ≤ A i j) → (∀ j, ∑ i, A i j = 1) →
    Pos d → (∀ i j, ∃ a : ℕ, A i j * d i = a) →
    (Works A d ↔ (∃ v, Sol A v) ∧ Rigid A) ∧
    ((∀ i, 0 < A i i) → Rigid A) ∧
    ((∃ v, Sol A v) → ∃ k : ℕ,
      let y := (step A 1)^[k] 1
      Sol A y ∧ ∀ z, Sol A z → y ≤ z) := by sorry

end OMA.S_mo_364984_c2

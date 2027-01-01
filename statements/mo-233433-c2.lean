-- corrects: mo-233433
import Mathlib

/-!
https://mathoverflow.net/questions/233433

We address the question about local and global properties of the directed
shortest interpreter distance. No probability measure on hosts is specified.
For every ordered pair of distinct universal targets the largest possible
advantage of the first over the second is attained at every radius from
the first (measured from host to target). Swapping the pair reverses the
ranking. In contrast, each fixed host has only finitely many cheap targets.
-/
namespace OMA.S_mo_233433_c2

abbrev Bits := List Bool
abbrev Machine := Bits → Part Bits

def Chaitin (m : Machine) : Prop :=
  Partrec m ∧ ∃ viable : Set Bits,
    (∀ p, (m p).Dom → p ∈ viable) ∧
    (∀ ⦃p q : Bits⦄, p ∈ viable → q ∈ viable → p <+: q → p = q)

def Interprets (u v : Machine) (i : Bits) : Prop :=
  ∀ s : Bits, u (i ++ s) = v s

def Universal (u : Machine) : Prop :=
  Chaitin u ∧ ∀ v : Machine, Chaitin v → ∃ i, Interprets u v i

/-- Used only for universal hosts and Chaitin targets. -/
noncomputable def I (u v : Machine) : ℕ :=
  sInf {n : ℕ | ∃ i : Bits, Interprets u v i ∧ i.length = n}

theorem main :
    (∀ u, Universal u → ∀ n : ℕ, {v | Universal v ∧ I u v ≤ n}.Finite) ∧
    (∀ u, Universal u → ∀ n : ℕ, ∃ v, Universal v ∧ n < I u v) ∧
    (∀ u v, Universal u → Universal v → u ≠ v →
      0 < I u v ∧
      (∀ w, Universal w → I w v ≤ I w u + I u v) ∧
      (∀ n : ℕ, ∃ w, Universal w ∧ I w u = n ∧ I w v = n + I u v)) := by sorry

end OMA.S_mo_233433_c2

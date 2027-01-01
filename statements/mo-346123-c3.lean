-- corrects: mo-346123-c2
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic

/-!
# Distribution of Smith forms of lower triangular matrices with given diagonal

Source: https://mathoverflow.net/questions/346123
Credit: @yxchen-leo

The original question asks for the distribution and the possible forms. The first
edition computes an example. The second edition by @yhay81 treats realizability
and the follow-up for constant diagonal over the integers, explicitly leaving out
the distribution. We retain its matrix predicates and address that missing main
question. The existing proof of the second edition covers the separate follow-up.

Fix n and m positive and any diagonal d over Z/n, allowing zeros. Given any
divisibility chain of positive divisors of n (n denotes the zero entry), the
left hand side counts exactly the matrices with that Smith form. Thus nonzero
frequency also characterizes occurrence.

The right hand side uses Möbius inversion on the lattice of submodules of (Z/n)^m.
For a column condition P, gen is the transform of a product of counts of single
vectors in a submodule. A second inversion gives weights depending only on s.
The formula does not test Smith forms, enumerate matrices or use d in the weights.
-/

namespace OMA.S_mo_346123_c3

open scoped Classical

abbrev Vec (R : Type) (m : ℕ) := Fin m → R
abbrev Mat (R : Type) (m : ℕ) := Matrix (Fin m) (Fin m) R
abbrev Space (R : Type) [CommRing R] (m : ℕ) := Submodule R (Vec R m)

/-- The count is written in the integers for Möbius inversion. -/
noncomputable def number {X : Type} [Fintype X] (P : X → Prop) : ℤ :=
  ((Finset.univ.filter P).card : ℤ)

noncomputable abbrev spaces (R : Type) [CommRing R] [Fintype R] (m : ℕ) :
    Fintype (Space R m) :=
  Fintype.ofInjective (fun H => (H : Set (Vec R m))) SetLike.coe_injective

/-- Inversion on the finite lattice of submodules, with its inclusion order. -/
noncomputable def invert {R : Type} [CommRing R] [Fintype R] {m : ℕ}
    (g : Space R m → ℤ) (H : Space R m) : ℤ :=
  letI := spaces R m
  letI := Fintype.toLocallyFiniteOrder (α := Space R m)
  ∑ K ∈ Finset.Iic H, IncidenceAlgebra.mu ℤ K H * g K

/-- A product of single-vector counts followed by one lattice inversion. -/
noncomputable def gen {R : Type} [CommRing R] [Fintype R] {m : ℕ}
    (P : Fin m → Vec R m → Prop) (H : Space R m) : ℤ :=
  invert (fun K => ∏ j, number (fun x => x ∈ K ∧ P j x)) H

/-- The weights select exactly the submodules of the required type. -/
noncomputable def weight {R : Type} [CommRing R] [Fintype R] {m : ℕ}
    (s : Vec R m) (H : Space R m) : ℤ :=
  invert (fun K => gen (fun j x => s j • x ∈ K) ⊤) H

/-- Allowed columns in position j of a lower triangular matrix. -/
def column {R : Type} [CommRing R] {m : ℕ} (d : Vec R m) (j : Fin m) (x : Vec R m) : Prop :=
  (∀ i, i < j → x i = 0) ∧ x j = d j

/-- This expression uses only submodules, vectors and scalar multiplication. -/
noncomputable def frequency {R : Type} [CommRing R] [Fintype R] {m : ℕ}
    (d s : Vec R m) : ℤ :=
  letI := spaces R m
  ∑ H : Space R m, if weight s H ≠ 0 then gen (column d) H else 0

def IsLowerWithDiag {R : Type} [CommRing R] {m : ℕ} (A : Mat R m) (d : Vec R m) : Prop :=
  (∀ i j, i < j → A i j = 0) ∧ ∀ j, A j j = d j

def HasSmithForm {R : Type} [CommRing R] {m : ℕ} (A : Mat R m) (s : Fin m → ℕ) : Prop :=
  (∀ i j, i ≤ j → s i ∣ s j) ∧
    ∃ U V : Mat R m, IsUnit U.det ∧ IsUnit V.det ∧
      U * A * V = Matrix.diagonal (fun i => (s i : R))

theorem main :
    ∀ (n m : ℕ) [NeZero n], 1 ≤ m → ∀ (d : Vec (ZMod n) m) (s : Fin m → ℕ),
      (∀ i, s i ∣ n) → (∀ i j, i ≤ j → s i ∣ s j) →
        number (fun A : Mat (ZMod n) m => IsLowerWithDiag A d ∧ HasSmithForm A s) =
          frequency d (fun i => (s i : ZMod n)) := by
  sorry

end OMA.S_mo_346123_c3

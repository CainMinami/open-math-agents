-- corrects: mo-44807-c2
import Mathlib

/-!
In https://mathoverflow.net/questions/44807 the finite-type question has a negative
answer already for the inward Dynkin quiver D₄ with dimensions (2,2,2,3).
The rank-test implication persists under finite unions and intersections.
For the four inward arrows of dimension (1,1,1,1,2), we describe all closed
invariant sets of field-valued points over every field. They are finite unions of
the algebraic closures of explicit matrix families. Each family is taken from
a finite list of templates, with its parameter restricted to a finite set or
allowed to range over the whole field. The template with four distinct lines
uses the parameter of the fourth line after normalizing the first three.
Over infinite fields the equations are kernels of explicit polynomial
substitutions. Over finite fields the families already give closed sets.
The complex rank-test obstruction uses the two conjugate configurations
from mo-44807-c2.
-/
namespace OMA.S_mo_44807_c3

noncomputable section

abbrev Rep (F : Type*) (n d m : ℕ) := Matrix (Fin m) (Fin n × Fin d) F
abbrev Coord (n d m : ℕ) := Fin m × (Fin n × Fin d)
abbrev Vertex (n : ℕ) := Option (Fin n)
abbrev Axis (n d m : ℕ) := (Fin n × Fin d) ⊕ Fin m

def vertex {n d m : ℕ} : Axis n d m → Vertex n
  | .inl j => some j.1
  | .inr _ => none

/-- Entries of the path matrix of the inward star, including the empty paths. -/
def pathEntry {F : Type*} [Field F] {n d m : ℕ} (R : Rep F n d m) :
    Axis n d m → Axis n d m → F
  | .inl i, .inl j => if i = j then 1 else 0
  | .inr i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => R i j
  | .inl _, .inr _ => 0

/-- Padding unselected rows and columns with zeros preserves rank. -/
def pathMatrix {F : Type*} [Field F] {n d m : ℕ} (X Y : Finset (Vertex n))
    (R : Rep F n d m) : Matrix (Axis n d m) (Axis n d m) F :=
  Matrix.of fun i j => if vertex i ∈ Y ∧ vertex j ∈ X then pathEntry R i j else 0

def rankLocus {F : Type*} [Field F] {n d m : ℕ} (X Y : Finset (Vertex n))
    (k : ℕ) : Set (Rep F n d m) := {R | (pathMatrix X Y R).rank < k}

def value {F : Type*} [Field F] {n d m : ℕ} (p : MvPolynomial (Coord n d m) F)
    (R : Rep F n d m) : F := MvPolynomial.eval (fun a => R a.1 a.2) p

def zeroLocus {F : Type*} [Field F] {n d m : ℕ}
    (P : Set (MvPolynomial (Coord n d m) F)) : Set (Rep F n d m) :=
  {R | ∀ p ∈ P, value p R = 0}

def algebraic {F : Type*} [Field F] {n d m : ℕ} (S : Set (Rep F n d m)) : Prop :=
  ∃ P, S = zeroLocus P

def changeBasis {F : Type*} [Field F] {n d m : ℕ}
    (g : (Matrix (Fin m) (Fin m) F)ˣ)
    (u : Fin n → (Matrix (Fin d) (Fin d) F)ˣ)
    (R : Rep F n d m) : Rep F n d m :=
  Matrix.of fun i j => ∑ a : Fin m, ∑ b : Fin d, g.val i a * R a (j.1,b) * (u j.1).val b j.2

def invariant {F : Type*} [Field F] {n d m : ℕ} (S : Set (Rep F n d m)) : Prop :=
  ∀ g u R, R ∈ S ↔ changeBasis g u R ∈ S

abbrev Four (F : Type*) := Rep F 4 1 2

/-- A column of a template is zero, a coordinate vector, (1,1), or (1,t). -/
def palette {F : Type*} [Field F] (t : F) (c : Fin 5) : Fin 2 → F :=
  ![![0,0], ![1,0], ![0,1], ![1,1], ![1,t]] c

def template {F : Type*} [Field F] (c : Fin 4 → Fin 5) (t : F) : Four F :=
  Matrix.of fun i j => palette t (c j.1) i

def fourAction {F : Type*} [Field F] (g : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (s : Fin 4 → Fˣ) (R : Four F) : Four F :=
  Matrix.of fun i j => (g.val * R) i j * (s j.1).val

def fourInvariant {F : Type*} [Field F] (S : Set (Four F)) : Prop :=
  ∀ g s R, R ∈ S ↔ fourAction g s R ∈ S

/-- Equations for one template family. The polynomial test uses only the
explicit template columns, a two-by-two matrix, and four scalar factors. -/
def piece {F : Type*} [Field F] (c : Fin 4 → Fin 5) (U : Set F) : Set (Four F) :=
  zeroLocus {p | ∀ t ∈ U, ∀ g s, value p (fourAction g s (template c t)) = 0}

abbrev Parameters := (Fin 2 × Fin 2) ⊕ Fin 4

/-- Substitute the template after a generic two-by-two matrix and generic
column scalings. The four matrix entries and four scalings are indeterminates. -/
def substitution {F : Type*} [Field F] (c : Fin 4 → Fin 5) (t : F)
    (a : Coord 4 1 2) : MvPolynomial Parameters F :=
  (MvPolynomial.X (.inl (a.1,0)) * MvPolynomial.C (palette t (c a.2.1) 0) +
   MvPolynomial.X (.inl (a.1,1)) * MvPolynomial.C (palette t (c a.2.1) 1)) *
    MvPolynomial.X (.inr a.2.1)

def symbolicPiece {F : Type*} [Field F] (c : Fin 4 → Fin 5) (U : Set F) : Set (Four F) :=
  zeroLocus {p | ∀ t ∈ U, MvPolynomial.bind₁ (substitution c t) p = 0}

def orbitFamily {F : Type*} [Field F] (c : Fin 4 → Fin 5) (U : Set F) : Set (Four F) :=
  {R | ∃ t ∈ U, ∃ g s, R = fourAction g s (template c t)}

theorem main :
    (∃ S : Set (Rep ℚ 3 2 3), algebraic S ∧ invariant S ∧
      ∃ A ∈ S, ∃ B ∉ S, ∀ X Y k, 0 < k →
        (A ∈ rankLocus X Y k → B ∈ rankLocus X Y k)) ∧
    (∀ (F : Type*) [Field F] (S : Set (Four F)),
      (algebraic S ∧ fourInvariant S) ↔
        ∃ U : (Fin 4 → Fin 5) → Set F,
          (∀ c, (U c).Finite ∨ U c = Set.univ) ∧
          S = ⋃ c, piece c (U c)) ∧
    (∀ (F : Type*) [Field F] [Infinite F] (c : Fin 4 → Fin 5) (U : Set F),
      piece c U = symbolicPiece c U) ∧
    (∀ (F : Type*) [Field F] [Finite F] (c : Fin 4 → Fin 5) (U : Set F),
      piece c U = orbitFamily c U) ∧
    (∃ S : Set (Four ℂ), algebraic S ∧ fourInvariant S ∧
      ∃ A ∈ S, ∃ B ∉ S, ∀ X Y k, 0 < k →
        (A ∈ rankLocus X Y k ↔ B ∈ rankLocus X Y k)) := by sorry

end
end OMA.S_mo_44807_c3

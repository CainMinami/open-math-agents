-- corrects: mo-44807
import Mathlib

/-!
The explicit tame quiver in https://mathoverflow.net/questions/44807.
The four arrows are the columns of a 2 by 4 matrix. We work over ℂ.
-/
namespace OMA.S_mo_44807_c2

noncomputable section
abbrev Rep := Matrix (Fin 2) (Fin 4) ℂ
abbrev Coord := Fin 2 × Fin 4
abbrev Vertex := Option (Fin 4)
abbrev Axis := Fin 4 ⊕ Fin 2

def vertex : Axis → Vertex
  | .inl j => some j
  | .inr _ => none

/-- The only nonconstant paths are the four arrows. Empty paths give identity blocks. -/
def pathEntry (R : Rep) : Axis → Axis → ℂ
  | .inl i, .inl j => if i = j then 1 else 0
  | .inr i, .inr j => if i = j then 1 else 0
  | .inr i, .inl j => R i j
  | .inl _, .inr _ => 0

def T (X Y : Set Vertex) (R : Rep) :
    Matrix {i : Axis // vertex i ∈ Y} {j : Axis // vertex j ∈ X} ℂ :=
  Matrix.of fun i j => pathEntry R i.val j.val

def rankLocus (X Y : Set Vertex) (k : ℕ) : Set Rep :=
  {R | ∀ (r : Fin k ↪ {i : Axis // vertex i ∈ Y})
         (c : Fin k ↪ {j : Axis // vertex j ∈ X}),
        ((T X Y R).submatrix r c).det = 0}

def value (p : MvPolynomial Coord ℂ) (R : Rep) : ℂ :=
  MvPolynomial.eval (fun a => R a.1 a.2) p

def algebraic (S : Set Rep) : Prop :=
  ∃ P : Set (MvPolynomial Coord ℂ), ∀ R, R ∈ S ↔ ∀ p ∈ P, value p R = 0

/-- Irreducibility via primality of the vanishing ideal. -/
def irreducibleSet (S : Set Rep) : Prop :=
  S.Nonempty ∧ ∀ p q, (∀ R ∈ S, value (p * q) R = 0) →
    (∀ R ∈ S, value p R = 0) ∨ (∀ R ∈ S, value q R = 0)

def changeBasis (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (u : Fin 4 → ℂˣ) (R : Rep) : Rep :=
  Matrix.of fun i j => (g.val * R) i j * ((u j)⁻¹).val

/-- Even the full collection of determinantal tests cannot detect membership. -/
theorem main :
    ∃ S : Set Rep, algebraic S ∧ irreducibleSet S ∧
      (∀ g u R, R ∈ S ↔ changeBasis g u R ∈ S) ∧
      ∃ A ∈ S, ∃ B ∉ S, ∀ X Y k, 0 < k →
        (A ∈ rankLocus X Y k ↔ B ∈ rankLocus X Y k) := by sorry

end
end OMA.S_mo_44807_c2

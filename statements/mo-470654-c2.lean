-- corrects: mo-470654
import Mathlib

/-!
MathOverflow 470654. The three internally disjoint paths between terminals 0 and 1
have a, b, c interior vertices respectively. The first path is shared, so
e = a + 1, ℓ = a + b + 2 and m = a + c + 2. At most one path is a single edge.
The polynomial is specified by its values off the real axis. This retains roots
at poles of the individual path Green functions, with their multiplicities.
-/

namespace OMA.S_mo_470654_c2
open Matrix
noncomputable section

structure Theta where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : 0 < a + b
  ac : 0 < a + c
  bc : 0 < b + c

abbrev Interior (t : Theta) := Fin t.a ⊕ (Fin t.b ⊕ Fin t.c)
abbrev Vertex (t : Theta) := Fin 2 ⊕ Interior t

def path (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

def ends (n : ℕ) : Matrix (Fin 2) (Fin n) ℂ :=
  of fun i j => if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val + 1 = n) then 1 else 0

def direct (t : Theta) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => if i ≠ j ∧ (t.a = 0 ∨ t.b = 0 ∨ t.c = 0) then 1 else 0

def links (t : Theta) : Matrix (Fin 2) (Interior t) ℂ :=
  fromCols (ends t.a) (fromCols (ends t.b) (ends t.c))

def separate (t : Theta) (F : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Interior t) (Interior t) ℂ :=
  fromBlocks (F t.a) 0 0 (fromBlocks (F t.b) 0 0 (F t.c))

def adjacency (t : Theta) : Matrix (Vertex t) (Vertex t) ℂ :=
  fromBlocks (direct t) (links t) (links t)ᴴ (separate t path)

def pencil {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℂ) (M : Matrix ι ι ℂ) :=
  Matrix.scalar ι z - M

def green (z : ℂ) (n : ℕ) := (pencil z (path n))⁻¹
def response (z : ℂ) (n : ℕ) := ends n * green z n * (ends n)ᴴ

def terminal (t : Theta) (z : ℂ) :=
  pencil z (direct t) - (response z t.a + (response z t.b + response z t.c))

def secular (t : Theta) (z : ℂ) :=
  (pencil z (path t.a)).det * ((pencil z (path t.b)).det * (pencil z (path t.c)).det) *
    (terminal t z).det

def resolventFormula (t : Theta) (z : ℂ) : Matrix (Vertex t) (Vertex t) ℂ :=
  let G := separate t (green z)
  let E := links t
  let T := (terminal t z)⁻¹
  fromBlocks T (T * E * G) (G * Eᴴ * T) (G + G * Eᴴ * T * E * G)

theorem main :
    ∀ t : Theta,
      (∀ p : Polynomial ℂ, (∀ z : ℂ, z.im ≠ 0 → p.eval z = secular t z) ↔
        p = (adjacency t).charpoly) ∧
      (∀ p : Polynomial ℂ, (∀ z : ℂ, z.im ≠ 0 → p.eval z = secular t z) →
        ∀ w : ℂ, w ∈ spectrum ℂ (adjacency t) ↔ p.eval w = 0) ∧
      (∀ z : ℂ, z.im ≠ 0 → IsUnit (terminal t z) ∧
        IsUnit (pencil z (adjacency t)) ∧
        (pencil z (adjacency t))⁻¹ = resolventFormula t z) := by
  sorry

end
end OMA.S_mo_470654_c2

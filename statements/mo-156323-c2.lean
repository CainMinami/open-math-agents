-- corrects: mo-156323
import Mathlib

/-!
# Kuperberg pivoting and spectral information
https://mathoverflow.net/questions/156323

For a normalized pivot the missing spectral datum is exactly the characteristic
polynomial of the deleted principal minor. The identity iterates along the pivot
sequence. Neither endpoint spectrum determines the other, even for one pivot
on positive integral planar networks. Characteristic polynomials encode complex
eigenvalues with algebraic multiplicities.

The witnesses use two sources and two sinks on parallel sides, with direct
horizontal edges of weights a,b and a central transit vertex with incoming
weights u,v and outgoing weights g,h. The split bipartite graph consists of
two squares sharing the unit pivot edge. Each square has one negative edge,
so this is a Kasteleyn–Percus signing. Its three perfect matchings have weights
ab, b*u*g and a*v*h, exactly the three disjoint path families. Each LGV entry
counts the direct path if present and the path via the centre.
-/

namespace OMA.S_mo_156323_c2
open Matrix Polynomial
noncomputable section

variable {n : ℕ}

def split (D : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) Unit ℂ)
    (V : Matrix Unit (Fin n) ℂ) := fromBlocks 1 (-V) U D

def pivot (D : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) Unit ℂ)
    (V : Matrix Unit (Fin n) ℂ) := D + U * V

structure Net where
  a : ℕ+
  b : ℕ+
  u : ℕ+
  v : ℕ+
  g : ℕ+
  h : ℕ+

def direct (w : Net) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w.a : ℕ), 0; 0, (w.b : ℕ)]

def incoming (w : Net) : Matrix (Fin 2) Unit ℂ :=
  of fun i _ => ![(w.u : ℕ), (w.v : ℕ)] i

def outgoing (w : Net) : Matrix Unit (Fin 2) ℂ :=
  of fun _ i => ![(w.g : ℕ), (w.h : ℕ)] i

def K (w : Net) := split (direct w) (incoming w) (outgoing w)
def LGV (w : Net) := pivot (direct w) (incoming w) (outgoing w)

theorem main :
    (∀ (n : ℕ) (D : Matrix (Fin n) (Fin n) ℂ) (U : Matrix (Fin n) Unit ℂ)
      (V : Matrix Unit (Fin n) ℂ),
      (split D U V).charpoly + (pivot D U V).charpoly = X * D.charpoly) ∧
    (∃ p q r : Net,
      (K p).charpoly = (K q).charpoly ∧
      (LGV p).charpoly ≠ (LGV q).charpoly ∧
      LGV p = LGV r ∧ (K p).charpoly ≠ (K r).charpoly) := by
  sorry

end
end OMA.S_mo_156323_c2

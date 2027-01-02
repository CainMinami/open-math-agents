-- corrects: mo-124540
import Mathlib

/-!
Source: https://mathoverflow.net/questions/124540
Choose coordinates in each finite dimensional space. Number vertices and arrows
independently, so loops and parallel arrows impose separate equations.
The algorithms need a zero test on the input field (implemented via DecidableEq).
-/
namespace OMA.S_mo_124540_c2
open scoped Matrix

variable {K I : Type} [Field K] [DecidableEq K] [DecidableEq I]

structure Frame (K I : Type) where
  free : Finset I
  col : I → I → K

def reduceRow (order : List I) (B : Frame K I) (r : (I → K) → K) : Frame K I :=
  match order.find? (fun i => decide (i ∈ B.free ∧ r (B.col i) ≠ 0)) with
  | none => B
  | some p => ⟨B.free.erase p, fun i =>
      B.col i - (r (B.col i) / r (B.col p)) • B.col p⟩

def solve (order : List I) : List ((I → K) → K) → Frame K I
  | [] => ⟨order.toFinset, fun i j => if j = i then 1 else 0⟩
  | r :: rs => reduceRow order (solve order rs) r

variable {n m : ℕ} (d : Fin n → ℕ)
abbrev Ix := Σ v, Fin (d v)

def indices : List (Ix d) :=
  (List.finRange n).flatMap fun v => (List.finRange (d v)).map (Sigma.mk v)

variable (s t : Fin m → Fin n)
  (A : ∀ e, Matrix (Fin (d (t e))) (Fin (d (s e))) K)

/-- One constraint per target coordinate of each arrow. -/
def row (q : Ix (d ∘ t)) (x : Ix d → K) : K :=
  (∑ j, A q.1 q.2 j * x ⟨s q.1, j⟩) - x ⟨t q.1, q.2⟩

def limitFrame : Frame K (Ix d) :=
  solve (indices d) ((indices (d ∘ t)).map (row d s t A))

def colimitFrame : Frame K (Ix d) :=
  limitFrame d t s (fun e => (A e)ᵀ)

def projections (B : Frame K (Ix d)) (v : Fin n) :
    Matrix (Fin (d v)) B.free K :=
  Matrix.of fun j i => B.col i.val ⟨v, j⟩

def inclusions (B : Frame K (Ix d)) (v : Fin n) :
    Matrix B.free (Fin (d v)) K := (projections d B v)ᵀ

/-- The limit basis vectors are the columns restricted to free indices.
The colimit basis consists of the classes of the coordinate vectors at its
free indices. The two identity submatrices certify these normalizations.
The factorization tests use arbitrary families of columns and rows, i.e.
cones from the free space on J and cocones to the product K^J. -/
theorem main : ∀ {K : Type} [Field K] [DecidableEq K] {n m : ℕ}
    (d : Fin n → ℕ) (s t : Fin m → Fin n)
    (A : ∀ e, Matrix (Fin (d (t e))) (Fin (d (s e))) K),
    let L := limitFrame d s t A
    let C := colimitFrame d s t A
    let P := projections d L
    let Q := inclusions d C
    (∀ i j : L.free, P i.val.1 i.val.2 j = if i = j then 1 else 0) ∧
    (∀ i j : C.free, Q i.val.1 j i.val.2 = if i = j then 1 else 0) ∧
    (∀ (J : Type) (a : ∀ v, Matrix (Fin (d v)) J K),
      (∀ e, A e * a (s e) = a (t e)) ↔
        ∃! u : Matrix L.free J K, ∀ v, P v * u = a v) ∧
    (∀ (J : Type) (b : ∀ v, Matrix J (Fin (d v)) K),
      (∀ e, b (t e) * A e = b (s e)) ↔
        ∃! u : Matrix J C.free K, ∀ v, u * Q v = b v) := by sorry

end OMA.S_mo_124540_c2

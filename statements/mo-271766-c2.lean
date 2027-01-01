-- corrects: mo-271766
import Mathlib

/-!
MathOverflow 271766 asks whether the exact leading singular triplet costs O(mn).
We specify a unit-cost real arithmetic model. A tree for each shape has random
access to entries, rational constants and previous results. Each scalar operation
or comparison costs one. Division and square root use Lean's total conventions.
Output registers must contain actual real numbers, not symbolic root descriptions.
Nonuniform trees allow even the algorithm itself to depend on the dimensions.
-/
namespace OMA.S_mo_271766_c2

variable {m n : ℕ}

inductive Arg (m n : ℕ) where
  | input (i : Fin m) (j : Fin n)
  | const (q : ℚ)
  | reg (i : ℕ)

noncomputable def Arg.read (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ → ℝ) :
    Arg m n → ℝ
  | .input i j => A i j
  | .const q => q
  | .reg i => r i

inductive Op where
  | add | sub | mul | div | sqrt

noncomputable def Op.eval (x y : ℝ) : Op → ℝ
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y
  | .sqrt => Real.sqrt x

abbrev Triple (m n : ℕ) := ℝ × (Fin m → ℝ) × (Fin n → ℝ)

inductive Tree (m n : ℕ) where
  | out (s : Arg m n) (u : Fin m → Arg m n) (v : Fin n → Arg m n)
  | step (i : ℕ) (op : Op) (x y : Arg m n) (next : Tree m n)
  | branch (x y : Arg m n) (yes no : Tree m n)

def Tree.cost : Tree m n → ℕ
  | .out .. => 0
  | .step _ _ _ _ t => t.cost + 1
  | .branch _ _ t f => max t.cost f.cost + 1

noncomputable def Tree.run (A : Matrix (Fin m) (Fin n) ℝ) :
    Tree m n → (ℕ → ℝ) → Triple m n
  | .out s u v, r => (s.read A r, fun i => (u i).read A r, fun j => (v j).read A r)
  | .step i op x y t, r =>
    t.run A (Function.update r i (op.eval (x.read A r) (y.read A r)))
  | .branch x y t f, r => if x.read A r ≤ y.read A r then t.run A r else f.run A r

def sqLen {k : ℕ} (v : Fin k → ℝ) := ∑ i, v i ^ 2

def Leading (A : Matrix (Fin m) (Fin n) ℝ) (z : Triple m n) : Prop :=
  let (s, u, v) := z
  0 ≤ s ∧ sqLen u = 1 ∧ sqLen v = 1 ∧
  A.mulVec v = s • u ∧ A.transpose.mulVec u = s • v ∧
  ∀ x, sqLen (A.mulVec x) ≤ s ^ 2 * sqLen x

theorem main : ∃ C N : ℕ, ∀ m n : ℕ, 0 < m → 0 < n → N ≤ m → N ≤ n →
    ∃ t : Tree m n, t.cost ≤ C * m * n ∧
      ∀ A, Leading A (t.run A 0) := by sorry

end OMA.S_mo_271766_c2

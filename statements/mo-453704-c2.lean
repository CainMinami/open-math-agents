-- corrects: mo-453704
import Mathlib

namespace OMA.S_mo_453704_c2
open Asymptotics Filter
noncomputable section

/-!
https://mathoverflow.net/questions/453704

Put t = 1/Y, q = ε/√2, h = q² and R = √(1-t²/h) with R(0) = 1.
On the specified branch in the left half-plane t√(1-hY²) = -i q R.
Use real coordinates for the formal matrix
  2M = [[a+c, q b+d/q], [q b-d/q, a-c]].
After multiplying by t and solving for M, the inhomogeneous part is
  (t U, -R V, t V, -t² U/R),  U = u-v+ε²v, V = u+v.
Thus the decaying remainder is M minus its forced off-diagonal constant.
The quadratic term (M + σ₁ M σ₁) M / 2 gives the four convolutions below.
Each iteration gains one coefficient because derivatives and products carry
a factor t. Starting from the forcing, n iterations give the exact nth
coefficient, without any assumption of convergence.
-/

structure Coord where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Coefficients of 1/R by the binomial recurrence. -/
def invR (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => ((n:ℝ)+1) / (((n:ℝ)+2)*h) * invR h n

def shifted (h : ℝ) : ℕ → ℝ
  | 0 | 1 => 0
  | n+2 => invR h n

def force (u v e : ℝ) (n : ℕ) : Coord :=
  let h := e^2/2
  let U := u-v+e^2*v
  let V := u+v
  ⟨if n = 1 then U else 0, -(invR h n - shifted h n / h)*V,
    if n = 1 then V else 0, -shifted h n * U⟩

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), f j * g (n-j)

def matrixIter (u v : ℝ → ℝ) (e : ℝ) : ℕ → ℕ → ℝ → Coord
  | 0, n, x => force (u x) (v x) e n
  | _+1, 0, x => force (u x) (v x) e 0
  | k+1, n+1, x =>
    let m := matrixIter u v e k
    let F := force (u x) (v x) e (n+1)
    let a := fun j => (m j x).a
    let b := fun j => (m j x).b
    let c := fun j => (m j x).c
    let d := fun j => (m j x).d
    let h := e^2/2
    ⟨F.a + deriv (fun y => (m n y).a) x + (conv a a n + h * conv b b n)/2,
     F.b + deriv (fun y => (m n y).b) x + conv a b n,
     F.c + deriv (fun y => (m n y).c) x + (conv a c n - conv b d n)/2,
     F.d + deriv (fun y => (m n y).d) x + (conv a d n - h * conv b c n)/2⟩

def scalarIter (w : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, n, x => if n = 1 then w x else 0
  | _+1, 0, _ => 0
  | k+1, n+1, x =>
    let f := scalarIter w k
    (if n = 0 then w x else 0) + deriv (f n) x +
      conv (fun j => f j x) (fun j => f j x) n

theorem main : ∀ (u v : SchwartzMap ℝ ℝ) (n : ℕ) (x : ℝ),
    (fun e => ((matrixIter u v e n n x).a + (matrixIter u v e n n x).c)/2 -
      scalarIter u n n x) =O[nhdsWithin 0 (Set.Ioi 0)] (fun e : ℝ => e^2) ∧
    (fun e => ((matrixIter u v e n n x).a - (matrixIter u v e n n x).c)/2 -
      scalarIter (fun y => -v y) n n x) =O[nhdsWithin 0 (Set.Ioi 0)] (fun e : ℝ => e^2) := by sorry

end
end OMA.S_mo_453704_c2

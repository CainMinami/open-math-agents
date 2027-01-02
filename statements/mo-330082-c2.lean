-- corrects: mo-330082
import Mathlib

/-!
T. Amdeberhan, MathOverflow 330082, https://mathoverflow.net/questions/330082.

I counts involutions by distinguishing a fixed point from a transposition.
B i j counts involutions on i marked and j ordinary points in which no two
marked points are paired. A new marked point is fixed or takes one of the
j ordinary partners. Moving an ordinary point into the marked set instead
excludes exactly the pairings with one of the i previously marked points.

The row polynomials delete these forbidden pairs. The column polynomials
count the same objects at X = i+1 by exposing an ordinary point. Taking a
marked partner leaves i-1 marked points, hence the substitution X ↦ X-1.
-/

namespace OMA.S_mo_330082_c2
open Polynomial Matrix

def I : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k+2 => I (k+1) + (k+1) * I k

def B : ℕ → ℕ → ℚ
  | 0, j => I j
  | i+1, j => B i j + j * B i (j-1)

noncomputable def R : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | i+2 => X * R (i+1) - C (i+1 : ℚ) * R i

noncomputable def P : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | j+2 => P (j+1) + (X-1) * (P (j+1)).comp (X-1) + C (j+1 : ℚ) * P j

abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℚ

def rows (f : ℕ → ℚ[X]) (n : ℕ) : Mat n := fun i k => (f i.val).coeff k.val
def H (n : ℕ) : Mat n := fun i j => I (i.val + j.val)
def V (n : ℕ) : Mat n := fun i j => (i.val + 1 : ℚ) ^ j.val
def marked (n : ℕ) : Mat n := fun i j => B i.val j.val

theorem main :
    (∀ k, (R k).Monic ∧ (R k).natDegree = k ∧ (P k).Monic ∧ (P k).natDegree = k) ∧
    ∀ n, rows R n * H n = marked n ∧ V n * (rows P n).transpose = marked n ∧
      (H n).det = (V n).det := by sorry

end OMA.S_mo_330082_c2

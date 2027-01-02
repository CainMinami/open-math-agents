-- corrects: oeis-a183690
import Mathlib

/-!
# A183690: (n+1) X 2 arrays over 0..2 with nonsingular 2 X 2 blocks, counted on the arrays

Source: https://oeis.org/A183690 (R. H. Hardin, 2011; Colin Barker, 2018)
Credit: completing edition by @pankajarm (former edition by @vlad-ds).

**The entry.** A183690: number of (n+1) X 2 0..2 arrays with every 2 X 2 subblock nonsingular.
Data 50, 314, 1970, 12362, ... (offset 1). Barker conjectured the g.f.
2x(25 + 32x)/(1 - 5x - 8x^2) and the closed form with sqrt(57); these are the site question.

**The former edition** (statement by @vlad-ds) defines a(n) by a list program: `extensions n r`
lists the ways to append n rows after the row `r`, each new row having nonzero determinant with
the row above it, and `a n` is the total number of such row lists. It proves Barker's g.f. and
closed form for that program. It does not define the arrays that the entry counts.

**What is stated here.** An m X 2 array is `A : Fin m → Fin 2 → Fin 3`. It is `Nonsingular` when
each 2 X 2 subblock, formed by two consecutive rows i and i' = i + 1, has nonzero integer
determinant A(i,0) A(i',1) - A(i,1) A(i',0). `count m` is the number of such arrays. `main` says
that `count (n + 1) = a n` for every n (the entry's a(n) counts arrays with n + 1 rows), and
then states the former edition's theorem word for word.
-/

namespace OMA.S_oeis_a183690_c2

abbrev Row := Fin 3 × Fin 3

def rows : List Row :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => (i, j)

def neighbors (r : Row) : List Row :=
  rows.filter fun s => r.1.val * s.2.val != r.2.val * s.1.val

/-- All ways to append n rows after r. -/
def extensions : Nat → Row → List (List Row)
  | 0, _ => [[]]
  | n + 1, r =>
    (neighbors r).flatMap fun s => (extensions n s).map (s :: ·)

def a (n : Nat) : Nat :=
  (rows.flatMap fun r => (extensions n r).map (r :: ·)).length

/-- The OEIS series starts at index one, so its constant coefficient is zero. -/
noncomputable def series : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ))

/-- Every 2 X 2 subblock of two consecutive rows has nonzero determinant. -/
def Nonsingular {m : Nat} (A : Fin m → Fin 2 → Fin 3) : Prop :=
  ∀ i i' : Fin m, (i' : Nat) = i + 1 →
    ((A i 0 : Nat) : ℤ) * (A i' 1 : Nat) - ((A i 1 : Nat) : ℤ) * (A i' 0 : Nat) ≠ 0

/-- The number of m X 2 arrays over 0..2 with every 2 X 2 subblock nonsingular. -/
noncomputable def count (m : Nat) : Nat :=
  Set.ncard {A : Fin m → Fin 2 → Fin 3 | Nonsingular A}

/-- The first equality gives the generating function by clearing its denominator,
whose constant term is one. In the second equality, division by 2^(n-1)
is the factor 2^(1-n) in Barker's formula for n ≥ 1. -/
theorem main :
    (∀ n : ℕ, count (n + 1) = a n) ∧
    series * (1 - 5 * PowerSeries.X - 8 * PowerSeries.X ^ 2) =
      2 * PowerSeries.X * (25 + 32 * PowerSeries.X) ∧
    ∀ n : ℕ, 1 ≤ n →
      (a n : ℝ) =
        ((5 - Real.sqrt 57) ^ n * (-15 + 2 * Real.sqrt 57) +
          (5 + Real.sqrt 57) ^ n * (15 + 2 * Real.sqrt 57)) /
          (2 ^ (n - 1) * Real.sqrt 57) := by
  sorry

end OMA.S_oeis_a183690_c2

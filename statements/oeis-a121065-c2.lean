-- corrects: oeis-a121065
import Mathlib

namespace OMA.S_oeis_a121065_c2

def unitEs (n : ℕ) : ℕ :=
  ([1, 1, 0, 2, 0, 1, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 2, 4, 3, 3] : List ℕ)[n]?.getD 0

def tensEs (n : ℕ) : ℕ :=
  ([0, 0, 1, 0, 0, 0, 0, 2, 1, 1] : List ℕ)[n]?.getD 0

def belowHundredEs (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n < 20 then unitEs n else
    tensEs (n / 10) + (if n % 10 = 0 then 0 else unitEs (n % 10))

def blockEs (n : ℕ) : ℕ :=
  (if n < 100 then 0 else unitEs (n / 100) + 1) + belowHundredEs (n % 100)

/-- E counts for one group of the short-scale -illion index.
Use the conventional names through nonillion, then Conway–Wechsler
units (tre, se, septe, nove), tens and hundreds roots.
Connecting consonants and the endings -illi-, -illion, -nillion add no E. -/
def rootEs (d : ℕ) : ℕ :=
  if d < 10 then (if d = 6 ∨ d = 7 then 1 else 0) else
    ([0,0,0,1,0,0,1,2,0,1] : List ℕ)[d % 10]?.getD 0 +
    ([0,1,0,0,0,0,1,1,0,0] : List ℕ)[d / 10 % 10]?.getD 0 +
    ([0,1,1,2,1,1,2,2,1,1] : List ℕ)[d / 100]?.getD 0

/-- At position i ≥ 2 the -illion index is i - 1. -/
def scaleEs (i : ℕ) : ℕ :=
  ((Nat.digits 1000 (i - 1)).map rootEs).sum

def higherEs (i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    let d := n % 1000
    blockEs d + (if d = 0 then 0 else scaleEs i) +
      higherEs (i + 1) fuel (n / 1000)

/-- The first seven positions have E-free scale words. -/
def lowEs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => blockEs (n % 1000) + lowEs k (n / 1000)

/-- American short scale, counting the word zero only for zero itself. -/
def letterCount (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    lowEs 7 n + if n < 1000^7 then 0 else
      higherEs 7 (Nat.log 1000 (n / 1000^7) + 1) (n / 1000^7)

noncomputable def leastWord (n : ℕ) : ℕ :=
  sInf {m | letterCount m = n}

theorem main :
      (∀ n : ℕ, 9 < n →
        (leastWord n : ℤ) = leastWord (n - 1) +
          1000 * leastWord (n - 7) - 1000 * leastWord (n - 8)) ∧
      (PowerSeries.mk (fun n => (leastWord n : ℤ)) *
        ((PowerSeries.X - 1) * (1000 * PowerSeries.X^7 - 1)) =
        PowerSeries.mk (fun n =>
          ([2, -2, 3, 8, 6, 94, 6, -1800, 3000, -1000] : List ℤ)[n]?.getD 0)) := by
  sorry

end OMA.S_oeis_a121065_c2

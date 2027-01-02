-- corrects: oeis-a359217
import Mathlib

/-!
Hans G. Oberlack, https://oeis.org/A359217 (CC BY-SA 4.0).
Walk from Rémy Sigrist's PARI generator, following the parent by @jatin6.
Proposed emendation of T10: multiply T9 by floor(T4/2), so that
T9 selects the first quarter just as T14, T19 and T18 select the others.
All remaining terms and the zero offset are unchanged.
-/

namespace OMA.S_oeis_a359217_c2

abbrev Point := ℤ × ℤ

def move (p : Point) : Point :=
  let (x, y) := p
  if x % 2 = y % 2 then (if y ≤ 0 then x+1 else x-1, y)
  else (x, if x > 0 ∨ (x = 0 ∧ y > 0) then y+1 else y-1)

def walk : ℕ → Point
  | 0 => (0, 0)
  | n+1 => move (walk n)

/-- T3 is floor((sqrt(8*floor(n/16)+1)-1)/2). Integer square root
followed by integer division gives the same floor. -/
def ringIndex (n : ℕ) : ℕ := (Nat.sqrt (8*(n/16)+1)-1)/2

def claimed (n : ℕ) : ℤ :=
  let r : ℤ := ringIndex n
  let t := (n : ℤ) - 8*r*(r+1)
  let s := r+1
  let a := (t+12*s-1)/(16*s)
  let b := (t+8*s-1)/(16*s)
  let c := (t+4*s-1)/(16*s)
  (1-a)*(t/2) + (a-b)*((8*s-t+1)/2) - (b-c)*((t-8*s)/2) - c*((16*s-t+1)/2)

theorem main : ∀ n : ℕ, (walk n).2 = claimed n := by
  sorry

end OMA.S_oeis_a359217_c2


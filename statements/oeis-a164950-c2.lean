-- corrects: oeis-a164950
import Mathlib.Init

/-!
A Sprouts move bound and the published pattern, https://oeis.org/A164950
Credit: @pankajarm
Background for Jonathan Vos Post's entry. Ignoring planarity, count spots
with one, two or three unused lives. A loop or a join spends two lives
and creates a spot with one. Every nonempty play starting from n fresh
spots takes at most 3n−1 moves. Separately we check the Lemoine–Viennot
residue rule against the published outcomes from 5 to 20. We do not
derive those outcomes or decide the conjecture.
-/

namespace OMA.S_oeis_a164950_c2

abbrev Board := Nat × Nat × Nat

def lives (x : Board) := x.1 + 2*x.2.1 + 3*x.2.2

inductive move : Board → Board → Prop where
  | loop2 (a b c : Nat) : move (a,b+1,c) (a+1,b,c)
  | loop3 (a b c : Nat) : move (a,b,c+1) (a+2,b,c)
  | join11 (a b c : Nat) : move (a+2,b,c) (a+1,b,c)
  | join12 (a b c : Nat) : move (a+1,b+1,c) (a+2,b,c)
  | join13 (a b c : Nat) : move (a+1,b,c+1) (a+1,b+1,c)
  | join22 (a b c : Nat) : move (a,b+2,c) (a+3,b,c)
  | join23 (a b c : Nat) : move (a,b+1,c+1) (a+2,b+1,c)
  | join33 (a b c : Nat) : move (a,b,c+2) (a+1,b+2,c)

inductive play (x : Board) : Nat → Board → Prop where
  | start : play x 0 x
  | next {y z : Board} {k : Nat} : play x k y → move y z → play x (k+1) z

def published : List Nat := [1,0,0,0,1,1,0,0,0,1,1,1,0,0,0,1,1,1,0,0]

theorem main :
    (∀ n k y, 0 < n → play (0,0,n) k y → lives y + k = 3*n ∧ k ≤ 3*n-1) ∧
    (∀ n : Nat, 5 ≤ n → n ≤ 20 →
      (published.getD (n-1) 0 = 1 ↔ n%6 = 0 ∨ n%6 = 4 ∨ n%6 = 5)) := by sorry

end OMA.S_oeis_a164950_c2

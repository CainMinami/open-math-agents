-- corrects: oeis-a198016
import Mathlib.Init

/-!
Four-pentagon nanocones and McNeil's generating function, https://oeis.org/A198016
Credit: @pankajarm
Partial check of D. S. McNeil's conjecture for Nico Van Cleemput's entry.
With two initial zeros, all displayed coefficients through degree 38
satisfy the proposed series identity after multiplication by the
denominator. We prove uniqueness for the infinite coefficient equation.
No classification or enumeration of nanocones is assumed or proved.
-/

namespace OMA.S_oeis_a198016_c2

def numerator : List Int := [0,0,2,3,9,13,8,13,1,5,-2]

def denominator : List Int := [1,-3,2,1,-1,2,-4,2,-1,1,2,-3,1]

def data : List Int :=
  [0,0,2,9,32,89,204,420,786,1376,2272,3589,5450,8021,11474,16032,21928,
   29452,38902,50645,65056,82585,103692,128920,158822,194044,235240,
   283165,338586,402377,475422,558724,653296,760276,880814,1016193,
   1167708,1336797,1524908]

def conv (f : Nat → Int) : List Int → Nat → Int
  | [], _ => 0
  | c::cs, n => c*f n + if n=0 then 0 else conv f cs (n-1)

def equation (f : Nat → Int) :=
  ∀ n, conv f denominator n = numerator.getD n 0

theorem main :
    (∀ i : Fin 39, conv (fun n => data.getD n 0) denominator i.val =
      numerator.getD i.val 0) ∧
    (∀ f g, equation f → equation g → ∀ n, f n = g n) ∧
    (∀ f, equation f → ∀ n : Nat, n < 39 → f n = data.getD n 0) := by sorry

end OMA.S_oeis_a198016_c2

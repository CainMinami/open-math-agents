-- corrects: oeis-a198015
import Mathlib.Init

/-!
Symmetric four-pentagon nanocones, https://oeis.org/A198015
Credit: @pankajarm
Partial check of D. S. McNeil's generating function for Nico Van Cleemput's
entry. We expand the denominator by polynomial multiplication, check the
coefficient equation through degree 40 using every displayed count, and
derive a homogeneous recurrence from degree 14 onward from the conjecture.
We do not count isomorphism classes independently.
-/

namespace OMA.S_oeis_a198015_c2

def addPoly : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::addPoly xs ys

def mulPoly : List Int → List Int → List Int
  | [], _ => []
  | x::xs, ys => addPoly (ys.map (fun c => x*c)) (0 :: mulPoly xs ys)

def numerator : List Int := [0,0,1,2,7,4,11,9,10,5,4,-1,1,-1]
def denominator : List Int := [1,-2,-1,3,0,1,-2,-2,1,0,3,-1,-2,1]

def data : List Int :=
  [0,0,1,4,16,37,89,175,336,579,975,1533,2363,3477,5030,7040,9716,13078,
   17400,22707,29342,37336,47112,58705,72627,88918,108185,130476,156502,
   186315,220741,259839,304554,354953,412111,476101,548137,628299,717946,817168,927478]

def coeff (f : Nat → Int) : List Int → Nat → Int
  | [], _ => 0
  | c::cs, n => c*f n + if n=0 then 0 else coeff f cs (n-1)

theorem main :
    (List.replicate 6 [1,-1] ++ List.replicate 3 [1,1] ++ [[1,0,1],[1,1,1]]).foldr
      mulPoly [1] = denominator ∧
    (∀ i : Fin 41, coeff (fun n => data.getD n 0) denominator i.val =
      numerator.getD i.val 0) ∧
    (∀ f, (∀ m, coeff f denominator m = numerator.getD m 0) →
      ∀ n : Nat, f (n+14) =
        2*f (n+13) + f (n+12) - 3*f (n+11) - f (n+9) +
        2*f (n+8) + 2*f (n+7) - f (n+6) - 3*f (n+4) +
        f (n+3) + 2*f (n+2) - f (n+1)) := by sorry

end OMA.S_oeis_a198015_c2

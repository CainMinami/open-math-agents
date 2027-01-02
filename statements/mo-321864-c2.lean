-- corrects: mo-321864
import Mathlib.Init

/-!
A cyclic quotient of the three-strand image, https://mathoverflow.net/questions/321864
Credit: @pankajarm
Partial answer to Joseph Van Name. Label the transpositions in S₃ by their
fixed points, so conjugation is x*y = 2x−y modulo 3. For three strands
the generator maps satisfy the braid relation and cube to the identity.
A function of the resulting transformation recovers word length modulo 3
and gives a surjective additive map onto C₃. Other factors and higher
strand counts are outside this result.
-/

namespace OMA.S_mo_321864_c2

abbrev Triple := Fin 3 × Fin 3 × Fin 3

def gen (b : Bool) (p : Triple) : Triple :=
  let (x,y,z) := p
  if b then (x,2*y-z,y) else (2*x-y,x,z)

def run : List Bool → Triple → Triple
  | [], p => p
  | b :: w, p => gen b (run w p)

theorem main :
    (∀ b p, gen b (gen b (gen b p)) = p) ∧
    (∀ p, gen false (gen true (gen false p)) = gen true (gen false (gen true p))) ∧
    ∃ deg : (Triple → Triple) → Nat,
      (∀ w, deg (run w) = w.length % 3) ∧
      (∀ u v, deg (fun p => run u (run v p)) = (deg (run u) + deg (run v)) % 3) ∧
      ∀ i : Nat, i < 3 → ∃ w, deg (run w) = i := by sorry

end OMA.S_mo_321864_c2

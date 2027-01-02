-- corrects: oeis-a111338
import Mathlib.Data.Nat.Prime.Defs

/-!
Positive values in Cald’s sequence, https://oeis.org/A111338
Credit: @pankajarm
The parent tests its literal table against its own range. For Klaus
Brockhaus's conjecture we implement Francis Cald's A006509 rule. Positive
outputs cannot repeat for finite positive step lists. With prime steps
through 71, the positive outputs at most 19 match the listed entries in
that interval. We do not exclude later new values there.
-/

namespace OMA.S_oeis_a111338_c2

def next (x p : Nat) (seen : List Nat) :=
  if p < x ∧ x-p ∉ seen then x-p else if x+p ∉ seen then x+p else 0

def generate (x : Nat) (seen : List Nat) : List Nat → List Nat
  | [] => seen
  | p::ps =>
    let y := next x p seen
    generate y (y::seen) ps

def positive (L : List Nat) := L.filter (fun x => decide (0 < x))

def steps := (List.range 72).filter (fun p => decide (Nat.Prime p))

theorem main :
    (∀ ps : List Nat, (∀ p ∈ ps, 0 < p) → (positive (generate 1 [1] ps)).Nodup) ∧
    ((List.range 20).filter (fun x =>
      decide (x ∈ positive (generate 1 [1] steps))) = [1,2,3,4,6,11,12,15,16,18,19]) := by sorry

end OMA.S_oeis_a111338_c2

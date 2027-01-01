-- corrects: mo-509066
import Mathlib.Init

/-!
Signed enlargement for products of long cycles, https://mathoverflow.net/questions/509066
Credit: @pankajarm
For Pranav Jain's surgery, hold the first cycle fixed. Keep one base copy
of each long τ and add two oppositely signed copies of every permutation
for each cut label. We prove fiberwise cancellation and construct an involution
that sends each base copy to the negative copy after its prescribed cut.
Moving pairs have opposite signs. This addresses closure and counting,
without classifying fixed points or computing coalescence probabilities.
-/

namespace OMA.S_mo_509066_c2

abbrev MapN (n : Nat) := Fin n → Fin n
abbrev Pair (n : Nat) := Fin n × Fin n
abbrev State (n : Nat) := MapN n × Option (Pair n × Bool)

def Perm {n : Nat} (f : MapN n) : Prop :=
  ∃ g : MapN n, ∀ i, g (f i) = i ∧ f (g i) = i

def steps {n : Nat} (f : MapN n) : Nat → MapN n
  | 0 => fun i => i
  | k + 1 => fun i => f (steps f k i)

def Long {n : Nat} (f : MapN n) : Prop :=
  ∀ i j : Fin n, ∃ k : Nat, steps f k i = j

def exchange {n : Nat} (e : Pair n) (i : Fin n) : Fin n :=
  if i = e.1 then e.2 else if i = e.2 then e.1 else i

def cut {n : Nat} (f : MapN n) (e : Pair n) : MapN n :=
  fun i => f (exchange e i)

def valid {n : Nat} (s : State n) : Prop :=
  Perm s.1 ∧ (s.2 = none → Long s.1)

def sign {n : Nat} : State n → Int
  | (_, some (_, false)) => -1
  | _ => 1

open Classical in
noncomputable def fiber {n : Nat} (f : MapN n) : List (Pair n) → Int
  | [] => if Long f then sign (f, none) else 0
  | e :: es => sign (f, some (e, true)) + sign (f, some (e, false)) + fiber f es

open Classical in
theorem main : ∀ n : Nat, 2 ≤ n → ∀ pick : MapN n → Pair n,
    (∀ f, (pick f).1 ≠ (pick f).2) →
    (∀ (f : MapN n) (es : List (Pair n)), fiber f es = if Long f then 1 else 0) ∧
    ∃ J : State n → State n,
      (∀ s, valid s → valid (J s) ∧ J (J s) = s ∧ (J s ≠ s → sign (J s) = -sign s)) ∧
      (∀ f : MapN n, Perm f → Long f →
        J (f, none) = (cut f (pick f), some (pick f, false)) ∧ cut f (pick f) ≠ f) := by sorry

end OMA.S_mo_509066_c2

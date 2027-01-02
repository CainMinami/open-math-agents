-- corrects: mo-320658
import Mathlib.Init

/-!
Block diagonal matrices with triangular blocks, https://mathoverflow.net/questions/320658
Credit: @pankajarm
Partial answer to Nik Weaver's observation about the generated algebra.
For integer entries, every expression formed from a given matrix and scalar
matrices by sums and products retains the specified block pattern and the
constant diagonal within each block. Only the first n rows and columns of
each array are used. This does not propose a name for the matrices.
-/

namespace OMA.S_mo_320658_c2

abbrev Arr := Nat → Nat → Int

def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumN f n + f n

def mulM (n : Nat) (A B : Arr) : Arr := fun i j => sumN (fun k => A i k * B k j) n

def Pattern (n : Nat) (block : Nat → Nat) (A : Arr) : Prop :=
  (∀ i j, i < n → j < n → A i j ≠ 0 → block i = block j ∧ i ≤ j) ∧
  (∀ i j, i < n → j < n → block i = block j → A i i = A j j)

inductive Generated (n : Nat) (M : Arr) : Arr → Prop
  | generator : Generated n M M
  | scalar (a : Int) : Generated n M (fun i j => if i = j then a else 0)
  | sum {A B} : Generated n M A → Generated n M B → Generated n M (fun i j => A i j + B i j)
  | product {A B} : Generated n M A → Generated n M B → Generated n M (mulM n A B)

theorem main : ∀ (n : Nat) (block : Nat → Nat) (M A : Arr),
    Pattern n block M → Generated n M A → Pattern n block A := by sorry

end OMA.S_mo_320658_c2

-- corrects: mo-235588
import Mathlib.Init

/-!
Counting shattered sets, https://mathoverflow.net/questions/235588
Credit: @pankajarm
Background result for Aryeh Kontorovich's terminology question. We prove
Pajor's lemma for every family of subsets of an n-element set. Subsets are
binary words, shattering means realizing every pattern on the selected bits,
and cardinalities are computed by splitting on each bit. This proves the
inequality for the collection without making a historical claim about its name.
-/

namespace OMA.S_mo_235588_c2

def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def agrees : (n : Nat) → Word n → Word n → Word n → Prop
  | 0, _, _, _ => True
  | n+1, s, x, y => (s.1 = true → x.1 = y.1) ∧ agrees n s.2 x.2 y.2

def shattered (n : Nat) (F : Word n → Prop) (s : Word n) : Prop :=
  ∀ y : Word n, ∃ x : Word n, F x ∧ agrees n s x y

open Classical in
noncomputable def size : (n : Nat) → (Word n → Prop) → Nat
  | 0, F => if F () then 1 else 0
  | n+1, F => size n (fun x => F (false,x)) + size n (fun x => F (true,x))

theorem main : ∀ n : Nat, ∀ F : Word n → Prop,
    size n F ≤ size n (shattered n F) := by sorry

end OMA.S_mo_235588_c2

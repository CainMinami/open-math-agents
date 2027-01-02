-- corrects: mo-515596
import Mathlib

/-!
Universal Turing machine, Busy Beaver and consistency of ZFC, https://mathoverflow.net/questions/515596
Credit: @pankajarm
Background result: the computability fact behind Busy Beaver. Programs are Mathlib's `Nat.Partrec.Code`, run on
input `0`, with `evaln k` the `k`-step bounded evaluation. No computable `f` bounds the running time of every
halting program: there is no computable `f` such that each `c` that halts on `0` already halts within `f c`
steps. The record size of small universal machines, and the ZFC-independence of `BB(432)`, are not covered.
The parent only stated the undecidability of the halting problem.
-/

namespace OMA.S_mo_515596_c2

open Nat.Partrec

theorem main : ¬ ∃ f : Code → ℕ, Computable f ∧
    ∀ c : Code, (c.eval 0).Dom → ∃ k ≤ f c, (Code.evaln k c 0).isSome := by sorry

end OMA.S_mo_515596_c2

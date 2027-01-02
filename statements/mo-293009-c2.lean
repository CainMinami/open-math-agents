-- corrects: mo-293009
import Mathlib

/-!
Dimension of space of K-fixed vectors, https://mathoverflow.net/questions/293009
Credit: @pankajarm
Background result on the Schur-lemma step of the question. For a complex algebra A (e.g. the Hecke algebra
H(G, K)) and a finite-dimensional simple A-module V (e.g. V^K): dim V = 1 holds if and only if the actions of any
two elements of A on V commute. Commutativity cannot be dropped: ℂ² is a simple module over the noncommutative
algebra End(ℂ²) and has dimension 2. Whether H(G, K) acts commutatively for a non-special maximal compact K is not
covered.
-/

namespace OMA.S_mo_293009_c2

theorem main :
    (∀ (A V : Type) [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
      [IsScalarTower ℂ A V] [IsSimpleModule A V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = 1 ↔ ∀ (a b : A) (v : V), a • b • v = b • a • v) ∧
    (IsSimpleModule (Module.End ℂ (Fin 2 → ℂ)) (Fin 2 → ℂ) ∧
      Module.finrank ℂ (Fin 2 → ℂ) = 2) := by sorry

end OMA.S_mo_293009_c2

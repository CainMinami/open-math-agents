-- corrects: mo-309658
import Mathlib.Init

/-!
Moving nonzero matrices by linear automorphisms, https://mathoverflow.net/questions/309658
Credit: @pankajarm
Partial answer following Robert Bryant's k = 0 observation. Over any field,
two nonzero square matrices lie in the same orbit of the full linear group
of the matrix space. We construct mutually inverse linear maps on the d²
entries. Rank greater than zero is represented by a nonzero entry. The proof
concerns algebraic transitivity and omits Lie group smoothness and k > 0.
-/

namespace OMA.S_mo_309658_c2

abbrev Mat (d : Nat) (K : Type) := (Fin d × Fin d) → K

def Linear {d : Nat} {K : Type} [Lean.Grind.Field K] (T : Mat d K → Mat d K) : Prop :=
  ∀ (a b : K) (u v : Mat d K),
    T (fun j => a*u j + b*v j) = fun j => a*T u j + b*T v j

theorem main : ∀ (d : Nat) (K : Type) [Lean.Grind.Field K] (x y : Mat d K),
    (∃ i, x i ≠ 0) → (∃ j, y j ≠ 0) →
    ∃ T S : Mat d K → Mat d K, Linear T ∧ Linear S ∧
      (∀ z, S (T z) = z) ∧ (∀ z, T (S z) = z) ∧ T x = y := by sorry

end OMA.S_mo_309658_c2

-- corrects: mo-429995
import Mathlib

/-!
For complex matrices we use Procesi's description of the invariant ring as
the algebra of traces of words. We give two other presentations of that
same subalgebra of functions, without assuming any change of generators.

Take the elementary and complete homogeneous symmetric functions of the
eigenvalues of each primitive word product. We use their Newton recursions
in the power sums (traces of powers), with the last summand split off.
For one letter the only primitive word is the letter itself, so these are
exactly the usual e and h families (including zero terms above n for e).

https://mathoverflow.net/questions/429995
-/

namespace OMA.S_mo_429995_c2

abbrev Tuple (m n : ℕ) := Fin m → Matrix (Fin n) (Fin n) ℂ

def primitive {m : ℕ} (w : List (Fin m)) : Prop :=
  w ≠ [] ∧ ∀ (v : List (Fin m)) (r : ℕ),
    w = (List.replicate r v).flatten → w.length ≤ v.length

def powerSum {m n : ℕ} (w : List (Fin m)) (r : ℕ) (A : Tuple m n) : ℂ :=
  Matrix.trace ((w.map A).prod ^ r)

noncomputable def newton {m n : ℕ} (s : ℂ) (w : List (Fin m)) : ℕ → Tuple m n → ℂ
  | 0 => 1
  | k + 1 => ((k : ℂ) + 1)⁻¹ •
      (s ^ k • (powerSum w (k + 1) : Tuple m n → ℂ) +
        ∑ i : Fin k, s ^ i.val • (powerSum w (i.val + 1) * newton s w (k - i.val)))
termination_by r => r
decreasing_by omega

def generators (m n : ℕ) (s : ℂ) : Subalgebra ℂ (Tuple m n → ℂ) :=
  Algebra.adjoin ℂ {f | ∃ w : List (Fin m), primitive w ∧
    ∃ k : ℕ, f = newton s w (k + 1)}

def traceAlgebra (m n : ℕ) : Subalgebra ℂ (Tuple m n → ℂ) :=
  Algebra.adjoin ℂ {f | ∃ w : List (Fin m), w ≠ [] ∧ f = powerSum w 1}

theorem main : (∀ w : List (Fin 1), primitive w ↔ w = [0]) ∧
    ∀ m n : ℕ, generators m n (-1) = traceAlgebra m n ∧
    generators m n 1 = traceAlgebra m n := by sorry

end OMA.S_mo_429995_c2

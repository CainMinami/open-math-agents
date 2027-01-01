-- corrects: mo-509401
import Mathlib

/-!
MathOverflow 509401. We take zeta polynomials over ℚ at integer arguments ≥ 2.
Convergence is in the ordinary order, including conditionally convergent series.
The criterion only uses rational sequences, finite convolutions and a
first difference with vanishing boundary values.
-/

namespace OMA.S_mo_509401_c2

open Filter Topology Finset

noncomputable def zetaPolys : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ {z | ∃ s : ℕ, 1 < s ∧ z = riemannZeta s}

inductive Model : (ℕ → ℂ) → Prop
  | scalar (q : ℚ) : Model (fun n => if n = 0 then (q : ℂ) else 0)
  | power (s : ℕ) (hs : 1 < s) : Model (fun n => 1 / (n + 1 : ℂ) ^ s)
  | add {a b} : Model a → Model b → Model (fun n => a n + b n)
  | mul {a b} : Model a → Model b →
      Model (fun n => ∑ i ∈ range (n + 1), a i * b (n - i))

def Produces (f : ℂ → ℂ) (k : ℕ) : Prop :=
  ∃ z ∈ zetaPolys, Tendsto (fun N : ℕ => ∑ n ∈ range N, iteratedDeriv k f (n : ℂ))
    atTop (𝓝 z)

theorem main :
    (∀ (f : ℂ → ℂ) (k : ℕ), (∀ n : ℕ, ContDiffAt ℂ k f (n : ℂ)) →
      (Produces f k ↔ ∃ a r : ℕ → ℂ, Model a ∧ r 0 = 0 ∧ Tendsto r atTop (𝓝 0) ∧
        ∀ n : ℕ, iteratedDeriv k f (n : ℂ) = a n + (r (n+1) - r n))) ∧
    Set.Infinite {f : ℂ → ℂ | ∀ k : ℕ,
      (∀ n : ℕ, ContDiffAt ℂ k f (n : ℂ)) ∧ Produces f k} := by sorry

end OMA.S_mo_509401_c2

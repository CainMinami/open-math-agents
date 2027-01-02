-- corrects: mo-302718
import Mathlib

/-!
MathOverflow 302718. We interpret "beats" in the asymptotic exponent sense
discussed in the comments. Compare with doing the two products separately,
allowing fast multiplication in each. The same exponent must be unavailable
to that strategy. This does not ask about leading constants.

We count online real scalar arithmetic operations. Arbitrary constants
(including preprocessing of A), copying and selecting wires are free.
A wire is represented by its value as a function of the varying input.
-/
namespace OMA.S_mo_302718_c2

abbrev Sq (I : Type) := Matrix I I ℝ

def Inputs {I : Type} (f : Sq I → ℝ) : Prop :=
  (∃ c, f = fun _ => c) ∨ ∃ i j, f = fun X => X i j

inductive Gate : (ℝ → ℝ → ℝ) → Prop
  | add : Gate (· + ·)
  | sub : Gate (· - ·)
  | mul : Gate (· * ·)

/-- A sequence of k gates, retaining all previous wires for reuse. -/
inductive Program {I : Type} : ℕ → Set (Sq I → ℝ) → Prop
  | start : Program 0 {f | Inputs f}
  | step {k S f g op} : Program k S → f ∈ S → g ∈ S → Gate op →
      Program (k+1) (insert (fun X => op (f X) (g X)) S)

def Computes {I : Type} (k : ℕ) (F : Sq I → Sq I) : Prop :=
  ∃ S, Program k S ∧ ∀ i j, (fun X => F X i j) ∈ S

def Direct {I : Type} [Fintype I] (A : Sq I) (k : ℕ) : Prop :=
  Computes k (fun X : Sq I => A * X * A.transpose)

def TwoProducts {I : Type} [Fintype I] (A : Sq I) (k : ℕ) : Prop :=
  ∃ l r : ℕ, l + r = k ∧ Computes l (fun X : Sq I => A * X) ∧
    Computes r (fun Y : Sq I => Y * A.transpose)

/-- Uniform worst-case bound over fixed matrices, with a separate circuit
for each A working for every input. Index sets may have any finite shape. -/
def Bound (P : {I : Type} → [Fintype I] → Sq I → ℕ → Prop) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) [Fintype I] (A : Sq I),
    ∃ k : ℕ, P A k ∧ (k : ℝ) ≤ C * (Fintype.card I : ℝ) ^ α

theorem main : ∃ α : ℝ, 0 ≤ α ∧ Bound (@Direct) α ∧ ¬ Bound (@TwoProducts) α := by
  sorry

end OMA.S_mo_302718_c2

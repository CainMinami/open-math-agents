-- corrects: mo-121302
import Mathlib

namespace OMA.S_mo_121302_c2

/-!
MathOverflow 121302. For the general Jacobi recurrence the signed error at
degree N+1 is expressed using backward weights of the unperturbed recurrence.
The identity allows even unrestricted coefficient changes and initial errors.
The quantitative question concerns the Chebyshev normalization T₀=1, T₁=x.
We give a uniform perturbative estimate and a matching pointwise lower bound.
For fixed positive ε even the squared unweighted L² error can grow exponentially.
-/

noncomputable section

def weights (a c : ℕ → ℝ) (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | i+1 =>
    let w := weights a c N i
    (w.1 * a (N-1-i) + w.2, w.1 * c (N-1-i))

def seq (b c : ℕ → ℝ) (g h x : ℝ) : ℕ → ℝ
  | 0 => g
  | 1 => h*x
  | k+2 => b k*x*seq b c g h x (k+1) + c k*seq b c g h x k

def T (x : ℝ) := seq (fun _ => 2) (fun _ => -1) 1 1 x

def err (b c : ℕ → ℝ) (g h : ℝ) (n : ℕ) (x : ℝ) :=
  seq b c g h x n - T x n

def relative (ε : ℝ) (b c : ℕ → ℝ) (g h : ℝ) : Prop :=
  |g-1| ≤ ε ∧ |h-1| ≤ ε ∧ ∀ k, |b k-2| ≤ 2*ε ∧ |c k+1| ≤ ε

theorem main :
    (∀ (A B C A' B' C' J J' : ℕ → ℝ) (x : ℝ) (N : ℕ),
      (∀ k, J (k+2) = (A k + B k*x)*J (k+1) + C k*J k) →
      (∀ k, J' (k+2) = (A' k + B' k*x)*J' (k+1) + C' k*J' k) →
      let w := weights (fun k => A k + B k*x) C N
      let r := fun k => (A' k-A k + (B' k-B k)*x)*J' (k+1) + (C' k-C k)*J' k
      J' (N+1) - J (N+1) = (w N).1*(J' 1-J 1) + (w N).2*(J' 0-J 0) +
        ∑ i ∈ Finset.range N, (w i).1*r (N-1-i)) ∧
    (∀ (ε : ℝ) (b c : ℕ → ℝ) (g h : ℝ) (n : ℕ),
      0 ≤ ε → relative ε b c g h → 4*ε*((n:ℝ)+1)^2 ≤ 1 →
      let E := 4*ε*((n:ℝ)+1)^2
      (∀ x ∈ Set.Icc (-1:ℝ) 1, |err b c g h n x| ≤ E) ∧
      (∫ x in (-1:ℝ)..1, (err b c g h n x)^2) ≤ 2*E^2) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (b c : ℕ → ℝ) (g h : ℝ), relative ε b c g h ∧
      ∀ n : ℕ, ε*(n:ℝ)^2 / 2 ≤ err b c g h n 1 ∧
      ε/4 * ((1+ε/2)^n - 1)^2 ≤ ∫ x in (-1:ℝ)..1, (err b c g h n x)^2) := by sorry

end
end OMA.S_mo_121302_c2

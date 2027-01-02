-- corrects: mo-432649
import Mathlib

/-!
MathOverflow 432649 and its linked graph question 432018.
A stationary draw of a vertex gives one random sign. The proposed CLT instead
sums the fixed signs over every vertex once. Its law on any probability space
is the point mass below. We test even the weaker claim of convergence in law.
The walk starts at size two since the singleton graph has no edges.
-/
namespace OMA.S_mo_432649_c2
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

abbrev V (n : ℕ) := ↥(Finset.Icc 1 n)

def graph (n : ℕ) : SimpleGraph (V n) :=
  SimpleGraph.fromRel fun x y => ∃ p : ℕ, p.Prime ∧ y.val = x.val * p

def bits {n : ℕ} (x : V n) (i : Fin (n+1) × Fin n) : Bool :=
  decide (i.2.val < x.val.factorization i.1.val)

def spin (v : ℕ) : ℝ := (-1) ^ ArithmeticFunction.cardFactors v

open Classical in
def edge {n : ℕ} (x y : V n) : ℝ := if (graph n).Adj x y then 1 else 0

def deg {n : ℕ} (x : V n) : ℝ := ∑ y, edge x y

def step {n : ℕ} (x y : V n) : ℝ := edge x y / deg x

/-- The total degree counts each undirected edge twice. -/
def mass {n : ℕ} (x : V n) : ℝ := deg x / ∑ y : V n, deg y

def sumLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac ((∑ v ∈ Finset.Icc 1 n, spin v) / Real.sqrt n), inferInstance⟩

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (graph n).Connected ∧
      Function.Injective (@bits n) ∧
      (∀ x y : V n, (graph n).dist x y = hammingDist (bits x) (bits y)) ∧
      (∀ x y : V n, (graph n).Adj x y → spin x.val = -spin y.val) ∧
      (∀ x : V n, 0 < mass x ∧ ∑ y, step x y = 1) ∧
      (∑ x : V n, mass x) = 1 ∧
      (∀ y : V n, ∑ x, mass x * step x y = mass y) ∧
      (∑ x : V n, mass x * spin x.val) = 0 ∧
      (∑ x : V n, mass x * (spin x.val)^2) = 1 ∧
      (Nat.primeCounting n : ℝ) = - ∑ v ∈ Finset.Icc 2 n,
        ((Nat.primeCounting (n / v) : ℝ) + v.primeFactors.card) * spin v) ∧
    ¬ Tendsto sumLaw atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  sorry

end
end OMA.S_mo_432649_c2

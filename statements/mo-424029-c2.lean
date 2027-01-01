-- corrects: mo-424029
import Mathlib

/-!
MathOverflow 424029. We evaluate the given Weyl quotient, using coroots
(the root-length factors cancel between numerator and denominator).
The general formula uses the based root system of a complex semisimple
Lie algebra. The explicit family is type A_(n-1), i.e. sl_n.
-/
namespace OMA.S_mo_424029_c2
open Finset
noncomputable section

variable {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing ι ℂ M N}

def positives (b : P.Base) : Finset ι := by
  classical
  exact univ.filter b.IsPos

def rho (b : P.Base) : M :=
  (2 : ℂ)⁻¹ • ∑ i ∈ positives b, P.root i

def omegaWeight [P.IsRootSystem] (b : P.Base) (x : b.support) : M :=
  P.toPerfPair.symm (b.toCoweightBasis.coord x)

def weyl (b : P.Base) (w : M) : ℂ :=
  (∏ i ∈ positives b, P.coroot' i (w + rho b)) /
    (∏ i ∈ positives b, P.coroot' i (rho b))

/- Coordinates 0,...,n-1 in the trace-zero model. Positive roots and
coroots are e_i - e_j for i < j. The fundamental weight is the projection
of e_0 + ... + e_(k-1) onto the trace-zero hyperplane. -/
def weightA (n k i : ℕ) : ℂ := (if i < k then 1 else 0) - (k : ℂ) / n

def rhoA (n t : ℕ) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ j ∈ range n, ∑ i ∈ range j,
    ((if t = i then (1 : ℂ) else 0) - (if t = j then 1 else 0))

def numeratorA (n : ℕ) (v : ℕ → ℂ) : ℂ :=
  ∏ j ∈ range n, ∏ i ∈ range j, (v i - v j)

theorem main :
    (∀ {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℂ M]
      [AddCommGroup N] [Module ℂ N] (P : RootPairing ι ℂ M N)
      [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
      (b : P.Base) (x : b.support),
      let c := fun i => b.toCoweightBasis.repr (P.coroot i) x
      weyl b (omegaWeight b x) =
        ∏ i ∈ (positives b).filter (fun i => c i ≠ 0),
          (1 + c i / (b.flip.height i : ℂ))) ∧
    (∀ n k : ℕ, 0 < k → k < n →
      (∀ i : ℕ, i + 1 < n → weightA n k i - weightA n k (i+1) =
        if i + 1 = k then 1 else 0) ∧
      numeratorA n (weightA n k + rhoA n) / numeratorA n (rhoA n) =
        (n.choose k : ℂ)) := by sorry

end
end OMA.S_mo_424029_c2

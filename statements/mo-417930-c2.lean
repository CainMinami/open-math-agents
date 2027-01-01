-- corrects: mo-417930
import Mathlib

/-!
For any finite reduced crystallographic root system, translate a point of the
dual root space by the i-th fundamental coweight. Count affine root walls
α(x) = k by their positive root and integral level, excluding the departure
point and including the arrival point. For regular points this counts exactly
the separating walls. The count is the i-th simple coefficient of 2ρ.
https://mathoverflow.net/questions/417930
-/

namespace OMA.S_mo_417930_c2

noncomputable section

variable {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N}

open Classical in
def positives (b : P.Base) : Finset ι := Finset.univ.filter b.IsPos

def twoRho (b : P.Base) : P.rootSpan ℤ :=
  ∑ a ∈ positives b, P.rootSpanMem ℤ a

abbrev Point (P : RootPairing ι ℝ M N) := P.rootSpan ℤ →ₗ[ℤ] ℝ

def walls (b : P.Base) (x y : Point P) : Finset (Σ _ : ι, ℤ) :=
  (positives b).sigma fun a =>
    Finset.Ioc ⌊x (P.rootSpanMem ℤ a)⌋ ⌊y (P.rootSpanMem ℤ a)⌋

open Classical in
theorem main : ∀ (ι M N : Type) [Fintype ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N)
    [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
    (b : P.Base) (i : b.support) (x y : Point P),
    (∀ j : b.support, y (P.rootSpanMem ℤ j) =
      x (P.rootSpanMem ℤ j) + if j = i then 1 else 0) →
    b.toWeightBasisInt.coord i (twoRho b) = ((walls b x y).card : ℤ) := by
  sorry

end
end OMA.S_mo_417930_c2

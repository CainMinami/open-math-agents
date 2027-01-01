-- corrects: mo-337221
import Mathlib

/-!
A weighted assembly interpretation of https://mathoverflow.net/questions/337221.

Use ordinary monomial coordinates for the triangular arrays. An edge from n to k
groups n atoms into k ordered blocks. The profile records each block size.
Empty blocks have weight zero. For labelled atoms with block weights i! [x^i]f,
the multinomial count cancels the individual factorials, and forgetting block
order divides by k!. Thus the Sheffer entry is n!/k! times the edge weight.
These factors telescope along a chain of successive groupings.

The inverse sums signed strictly descending chains, dividing by the weight of
the all-singleton grouping at each visited vertex. Finally point one atom in
the resulting assemblies and remove all decompositions into a pointed connected
part and a nonempty remainder. This computes the logarithmic derivative in x,
column by column in t. The theorem identifies the entire chain array and shows
that the connected weights vanish outside t-degree one, where unpointing gives
precisely the Taylor coefficients of the compositional inverse.
-/
namespace OMA.S_mo_337221_c2
open PowerSeries Finset Finset.HasAntidiagonal
noncomputable section

def blocks (f : PowerSeries ℚ) (n k : ℕ) : ℚ :=
  ∑ l ∈ finsuppAntidiag (range k) n, ∏ i ∈ range k, coeff (l i) f

def chains (f : PowerSeries ℚ) (j n : ℕ) : ℚ :=
  ((if n = j then 1 else 0) -
    ∑ i ∈ range n, if _h : i < n then blocks f n i * chains f j i else 0) /
    (coeff 1 f) ^ n
termination_by n

/-- Column of the inverse assembly series, in exponential generating coordinates in x. -/
def moment (f : PowerSeries ℚ) (j : ℕ) : PowerSeries ℚ :=
  C ((j.factorial : ℚ)⁻¹) * mk (chains f j)

def pointed (f : PowerSeries ℚ) (j : ℕ) : PowerSeries ℚ :=
  derivative ℚ (moment f j) -
    ∑ i ∈ range j, if _h : i < j then pointed f i * moment f (j - i) else 0
termination_by j

theorem main : ∀ f : PowerSeries ℚ, constantCoeff f = 0 → coeff 1 f ≠ 0 →
    ∃ g : PowerSeries ℚ, constantCoeff g = 0 ∧ subst f g = X ∧ subst g f = X ∧
      (∀ n j, chains f j n = blocks g n j) ∧
      (∀ n j : ℕ, coeff n (pointed f j) / (n + 1 : ℚ) =
        if j = 1 then coeff (n + 1) g else 0) := by sorry

end
end OMA.S_mo_337221_c2

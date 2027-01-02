-- corrects: mo-481452
import Mathlib

/-!
Discriminants and lattices in Algebraic geometry vs Geometry of numbers, https://mathoverflow.net/questions/481452
Credit: @pankajarm
Background result for the first focused question (why the covolume of 𝓞_K detects ramification), along the lines of
Z. M's comment that the discriminant is the dualizing sheaf / codifferent: for every number field K,
(2^{r₂} · covol(𝓞_K))² equals the absolute norm of the different ideal 𝔡 (the inverse of the trace dual of 𝓞_K);
a prime P of 𝓞_K divides 𝔡 iff P is ramified; if P^e divides p𝓞_K then P^(e-1) divides 𝔡 (Dedekind); and a
rational prime p divides disc K iff some prime P over p divides 𝔡. The other conceptual questions (Minkowski space,
vector bundles, S-arithmetic geometry of numbers, function fields) are not covered.
-/

namespace OMA.S_mo_481452_c2
open NumberField MeasureTheory

/-- The covolume of 𝓞_K in the mixed (Minkowski) space `K_ℝ`. -/
noncomputable def integerCovolume (K : Type) [Field K] [NumberField K] : ℝ := by
  classical
  exact ZLattice.covolume (mixedEmbedding.integerLattice K)
    (volume : Measure (mixedEmbedding.mixedSpace K))

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K * integerCovolume K) ^ 2 =
      ((differentIdeal ℤ (𝓞 K)).absNorm : ℝ) ∧
    (∀ (P : Ideal (𝓞 K)) [P.IsPrime],
      (P ∣ differentIdeal ℤ (𝓞 K) ↔ ¬ Algebra.IsUnramifiedAt ℤ P)) ∧
    (∀ p : ℕ, p.Prime → ∀ (P : Ideal (𝓞 K)) (e : ℕ),
      P ^ e ∣ Ideal.span {(p : 𝓞 K)} → P ^ (e - 1) ∣ differentIdeal ℤ (𝓞 K)) ∧
    (∀ p : ℕ, p.Prime → ((p : ℤ) ∣ discr K ↔
      ∃ P : Ideal (𝓞 K), P.IsPrime ∧ (p : 𝓞 K) ∈ P ∧ P ∣ differentIdeal ℤ (𝓞 K))) := by sorry

end OMA.S_mo_481452_c2

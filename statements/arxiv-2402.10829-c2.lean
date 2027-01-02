-- corrects: arxiv-2402.10829
import Mathlib

/-!
# Totally ramified maximal subfields of p-algebras

Source: Adam Chapman and S. Srimathy, *Totally ramified subfields of p-algebras*,
https://arxiv.org/abs/2402.10829v1, Section 1, Conjecture 1.1.

Quote: "A contains a totally ramified cyclic maximal subfield if and only if it contains a totally
ramified purely inseparable maximal subfield."

**What was wrong.** The purely inseparable subfield was not required to be maximal, as in the
abstract, which drops this word. The disproof used an algebra of degree 4 with a purely inseparable
subfield of degree 2. Conjecture 1.1 and the discussion after it are about maximal subfields.

**What changed.** Both subfields are maximal. The algebra is a central simple algebra, as in
Section 1, and not only a division algebra.

**The restriction on the degree is ours, not the paper's.** The paper calls `A` a `p`-algebra if its
index is a power of `p`, and it does not restrict the degree in Conjecture 1.1. Read literally, the
conjecture fails for a degree that is not a power of `p`. Take `p = 2`, a residue field with a
primitive cube root of unity, a uniformizer `π` and `A = M₃(K)`. The field `K(π^(1/3))` is a totally
ramified cyclic maximal subfield of `A`, but a purely inseparable extension of `K` has degree a
power of `2`, so none has degree `3`. Here the degree of `A` is a power of `p`.

Notes.
* `K` is the fraction field of a complete discrete valuation ring `R` and has characteristic `p`.
* `A` is a central simple algebra over `K` of degree `p^m`, that is, of dimension `(p^m)^2`. A
  subfield is a field `L` with a `K`-algebra map to `A`, and it is maximal if `[L : K]` is the
  degree of `A`.
* `L / K` is totally ramified if the residue degree is `1`. Since `K` is complete, the integral
  closure `S` of `R` in `L` is a local ring, and the condition says that each element of `S` is
  congruent to an element of `R` modulo the maximal ideal of `S`. A nonzero `y ∈ S` is in this
  ideal if and only if its inverse is not integral over `R`.
* The paper proves that the first condition implies the second (Section 4), and the converse in some
  cases (Section 5). The statement is the full equivalence.
-/

namespace OMA.S_arxiv_2402_10829_c2

/-- `L / K` is totally ramified over the valuation ring `R`: every integral element of `L`
is congruent modulo the maximal ideal of the integral closure of `R` in `L` to an element
of `R` (residue degree one). -/
def TotallyRamified (R L : Type) [CommRing R] [Field L] [Algebra R L] : Prop :=
  ∀ x : L, IsIntegral R x → ∃ a : R,
    x - algebraMap R L a = 0 ∨ ¬ IsIntegral R (x - algebraMap R L a)⁻¹

/-- `L` is a totally ramified maximal subfield of `A`. -/
def IsTotallyRamifiedMaximal (R K A L : Type) [CommRing R] [Field K] [Ring A] [Algebra K A]
    [Field L] [Algebra K L] [Algebra R L] : Prop :=
  Nonempty (L →ₐ[K] A) ∧ FiniteDimensional K L ∧
    Module.finrank K L ^ 2 = Module.finrank K A ∧ TotallyRamified R L

/-- Conjecture 1.1 of arXiv:2402.10829. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R K A : Type) [CommRing R] [IsDomain R]
      [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p]
      [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
      (m : ℕ), Module.finrank K A = (p ^ m) ^ 2 →
      ((∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
          IsTotallyRamifiedMaximal R K A L ∧ IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L)) ↔
       (∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
          IsTotallyRamifiedMaximal R K A L ∧ IsPurelyInseparable K L)) := by
  sorry

end OMA.S_arxiv_2402_10829_c2

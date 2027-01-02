-- corrects: arxiv-2411.12652
import Mathlib

/-!
# Exponential growth of the compactly supported cohomology of the moduli spaces of curves

Source: https://arxiv.org/abs/2411.12652 (version 1), Introduction: "the conjecture that dim
H_c^{2g+k}(M_g) grows at least exponentially with g for all but finitely many non-negative
integers k". Cohomology has rational coefficients. The conjecture is Conjecture 1.3 of
arXiv:2302.04204.

**What was wrong.** The statement was Lemma 3.1 with equations (3.1) and (3.2) of the source, a
count of edges and legs of graphs, which is proved there.

**What changed.** The conjecture is stated. Moduli spaces of curves are not in Mathlib, so the
cohomology is written as group cohomology, in these classical steps.

Notes.
* M_g is a smooth orbifold of real dimension 6g - 6, so H_c^{2g+k}(M_g; ℚ) is dual to
  H^{4g-6-k}(M_g; ℚ) by Poincaré duality. The second space is the cohomology of the mapping class
  group of a closed oriented surface of genus g, in the same degree, with trivial coefficients ℚ.
* By the theorem of Dehn, Nielsen and Baer, for g ≥ 1 the mapping class group is the group of
  outer automorphisms of the surface group that preserve the orientation.
* An automorphism preserves the orientation if and only if it preserves the intersection form on
  the first homology (the other automorphisms change its sign). The form is written with the
  exponent sums of the generators a_i and b_i.
* These automorphisms form a subgroup, and the inner automorphisms are normal in it. So the words
  closure and normalClosure below add no elements. They are there to avoid proofs in definitions.
* The dimensions are finite. Growth at least exponentially means: for some c > 1 the dimension is
  at least c^g for all large g. A constant factor is not needed, since c can be made smaller.
* For a fixed k, only large g matter, so that 4g - 6 - k is a true difference.
* The growth is known for all k ≤ 73 with the possible exception of 1, 4, 7 and 71 (Corollary 7.4
  of the source).
-/

namespace OMA.S_arxiv_2411_12652_c2

open Filter
open scoped commutatorElement

/-- The product of the commutators of a_i = (i, false) and b_i = (i, true). -/
def relator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  (List.ofFn fun i : Fin g => ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

/-- The fundamental group of the closed oriented surface of genus g. -/
abbrev SurfaceGroup (g : ℕ) : Type := PresentedGroup ({relator g} : Set (FreeGroup (Fin g × Bool)))

/-- e s is the exponent sum of the generator s, as a homomorphism to the integers. -/
def IsExponentSum {g : ℕ} (e : Fin g × Bool → (SurfaceGroup g →* Multiplicative ℤ)) : Prop :=
  ∀ s t, (e s (PresentedGroup.of t)).toAdd = if s = t then 1 else 0

/-- The intersection form, for given exponent sums. -/
def intersection {g : ℕ} (e : Fin g × Bool → (SurfaceGroup g →* Multiplicative ℤ))
    (x y : SurfaceGroup g) : ℤ :=
  ∑ i : Fin g, ((e (i, false) x).toAdd * (e (i, true) y).toAdd -
    (e (i, true) x).toAdd * (e (i, false) y).toAdd)

/-- The automorphisms of the surface group that preserve the orientation. -/
def orientedAut (g : ℕ) : Subgroup (MulAut (SurfaceGroup g)) :=
  Subgroup.closure {φ | ∀ e, IsExponentSum e →
    ∀ x y, intersection e (φ x) (φ y) = intersection e x y}

/-- The inner automorphisms, as a normal subgroup. -/
def inner (g : ℕ) : Subgroup (orientedAut g) :=
  Subgroup.normalClosure
    {φ | ∃ h : SurfaceGroup g, (φ : MulAut (SurfaceGroup g)) = MulAut.conj h}

instance (g : ℕ) : (inner g).Normal := Subgroup.normalClosure_normal

/-- The mapping class group of the closed oriented surface of genus g. -/
abbrev MappingClassGroup (g : ℕ) : Type := orientedAut g ⧸ inner g

/-- The dimension of the rational cohomology in degree n of the mapping class group. -/
noncomputable def betti (g n : ℕ) : ℕ :=
  Module.finrank ℚ (groupCohomology (Rep.trivial ℚ (MappingClassGroup g) ℚ) n)

/-- For all but finitely many k, the dimension of H_c^{2g+k}(M_g) grows at least exponentially. -/
theorem main :
    {k : ℕ | ¬ ∃ c : ℝ, 1 < c ∧
      ∀ᶠ g : ℕ in atTop, c ^ g ≤ (betti g (4 * g - 6 - k) : ℝ)}.Finite := by
  sorry

end OMA.S_arxiv_2411_12652_c2

-- corrects: arxiv-2402.16974
import Mathlib

/-!
# Split F-regular rings in function fields are Noetherian

Source: https://arxiv.org/abs/2402.16974 (version 3), Introduction, Conjecture: "Suppose K is a
function field over a perfect field k of characteristic p > 0. If a k-algebra R ⊆ K is
split-F-regular, then R is Noetherian."

**What was wrong.** The statement was Proposition 2.6.5 of the source, a lemma on convex cones. No
ring appeared.

**What changed.** The conjecture of the introduction is stated.

Notes.
* A function field over k is a finitely generated field extension of k. Its transcendence degree
  may be 0. R is a k-subalgebra of K, and its fraction field may be smaller than K.
* Definition (Introduction and Definition 3.1.1 of the source): a domain R of characteristic p is
  split-F-regular if for every c ≠ 0 in R there are an integer e > 0 and an R-linear map
  φ : R^(1/p^e) → R with φ(c^(1/p^e)) = 1. Here R^(1/p^e) is written as R with the action
  r · x = r^(p^e) x. So φ is an additive map from R to R with φ(r^(p^e) x) = r φ(x) and φ(c) = 1.
* The source notes that the ring of polynomials in infinitely many variables over F_p is
  split-F-regular and not Noetherian, so the field K must be finitely generated; and that
  "Frobenius split" instead of "split-F-regular" makes the analogous statement false.
* Known cases in the source: valuation rings, and monoid algebras k[S] where S is a submonoid of a
  free abelian group of finite rank.
-/

namespace OMA.S_arxiv_2402_16974_c2

/-- The ring R of characteristic p is split-F-regular: for every c ≠ 0 the map from R to R, with
the action of R through the e-th power of the Frobenius, that sends 1 to c splits for some
e > 0. -/
def SplitFRegular (p : ℕ) (R : Type) [CommRing R] : Prop :=
  ∀ c : R, c ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ φ : R →+ R,
    (∀ r x : R, φ (r ^ p ^ e * x) = r * φ x) ∧ φ c = 1

/-- Every split-F-regular k-subalgebra of a function field over a perfect field k of positive
characteristic is Noetherian. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k]
    (K : Type) [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
    ∀ R : Subalgebra k K, SplitFRegular p R → IsNoetherianRing R := by
  sorry

end OMA.S_arxiv_2402_16974_c2

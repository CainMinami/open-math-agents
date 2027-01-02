-- corrects: arxiv-2602.07220
import Mathlib

/-!
On the symplectic capacity and mean width of convex bodies, https://arxiv.org/abs/2602.07220
Credit: @Harry-Jing

What the source asks. Jonghyeon Ahn and Ely Kerman, Conjecture 3.8 (the conjectural solution of their Problem 3.2):
a convex body K in R^(2n) satisfies nlmw(K) = mw(K), where mw is the mean width and nlmw(K) is the infimum of
mw(phi(K)) over all symplectomorphisms phi of R^(2n), if and only if QK is toric for some unitary matrix Q in U(n).

What this edition states. The question itself, with the answer NO in every dimension 2n with n at least 2. The first
half says that the conjectured equivalence is false for each such n. Translations do not change the mean width and are
symplectic, so the conjecture can only be meant up to translation, and it is the version up to translation that is
refuted here. The second half says which direction fails, and how badly: for every n at least 2 and every e > 0 there
is a convex body K which is itself toric (no unitary map and no translation is needed, so the literal wording of the
conjecture fails as well) and has nlmw(K) < e * mw(K). Hence a toric body need not have minimal mean width among its
symplectic images, and no constant repairs the claim.

Whose result. The conjecture is due to Ahn and Kerman. The counterexample is not in the paper; the argument is our own:
a product of one unit disc and n-1 very thin discs is carried into a tiny ball by an explicit composition of linear
symplectic maps, translations and one twist.

What the earlier statement got wrong. It asked for a unitary image which is toric about the origin and allowed no
translation, so that a translated ball refuted it; that says nothing about the conjecture.

What is NOT covered. The case n = 1, where the paper says that the minimizers are exactly the round discs (so that the
conjecture holds); and, for n at least 2, the other direction of the conjecture, whether a convex body of minimal mean
width must be toric up to a unitary map and a translation.

Conventions. R^(2n) is C^n with the real part of the Hermitian product as scalar product and its imaginary part as
symplectic form; a convex body is a compact convex set with nonempty interior; the mean width is, as in the paper, the
integral of h_K(u) + h_K(-u) over the unit sphere for the rotation invariant probability measure, where h_K is the
support function (also for images phi(K) which are not convex); symplectomorphisms are smooth (C infinity) bijections
with smooth inverse which preserve the symplectic form.
-/

namespace OMA.S_arxiv_2602_07220_c2

open Set MeasureTheory Metric
open scoped InnerProductSpace ContDiff

/-- The space `R^(2n)`, written as `C^n` with its Hermitian inner product. -/
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The standard symplectic form, `dx_1 ∧ dy_1 + ... + dx_n ∧ dy_n`: the imaginary part of the Hermitian product. -/
noncomputable def symplecticForm {n : ℕ} (v w : Space n) : ℝ :=
  (inner ℂ v w).im

/-- Symplectomorphisms of `R^(2n)`: smooth maps with a smooth two-sided inverse whose derivative at every point
preserves the standard symplectic form. -/
def IsSymplectomorphism {n : ℕ} (f : Space n → Space n) : Prop :=
  ContDiff ℝ ∞ f ∧
  (∃ g : Space n → Space n, ContDiff ℝ ∞ g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
  ∀ x v w, symplecticForm (fderiv ℝ f x v) (fderiv ℝ f x w) = symplecticForm v w

/-- Convex bodies: compact convex sets with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Space n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The rotation invariant probability measure on the unit sphere of `R^(2n)`: the normalized surface measure. -/
noncomputable def sphereProbability (n : ℕ) : Measure (sphere (0 : Space n) 1) :=
  ((volume : Measure (Space n)).toSphere univ)⁻¹ • (volume : Measure (Space n)).toSphere

/-- The support function `h_K(u)`, the supremum over `k` in `K` of the real scalar product of `k` and `u`. -/
noncomputable def supportFunction {n : ℕ} (K : Set (Space n)) (u : Space n) : ℝ :=
  sSup ((fun k : Space n => (inner ℂ k u).re) '' K)

/-- The mean width `mw(K)`: the average over the unit sphere of `h_K(u) + h_K(-u)`. -/
noncomputable def meanWidth {n : ℕ} (K : Set (Space n)) : ℝ :=
  ∫ u : sphere (0 : Space n) 1,
    (supportFunction K (u : Space n) + supportFunction K (-(u : Space n))) ∂sphereProbability n

/-- The quantity `nlmw(K)`: the infimum of the mean widths of the images of `K` under all symplectomorphisms. -/
noncomputable def symplecticMeanWidth {n : ℕ} (K : Set (Space n)) : ℝ :=
  ⨅ f : {f : Space n → Space n // IsSymplectomorphism f}, meanWidth (f.1 '' K)

/-- Toric sets: invariant under `(z_1, ..., z_n) ↦ (c_1 z_1, ..., c_n z_n)` for all complex numbers `c_i` of
modulus one. -/
def IsToric {n : ℕ} (K : Set (Space n)) : Prop :=
  ∀ c : Fin n → ℂ, (∀ i, ‖c i‖ = 1) →
    (fun z : Space n => (WithLp.toLp 2 (fun i => c i * z i) : Space n)) '' K = K

/-- The conjectured characterization for `C^n`, up to translation: a convex body has minimal mean width among its
symplectic images if and only if some unitary map followed by a translation makes it toric. -/
def ToricCharacterization (n : ℕ) : Prop :=
  ∀ K : Set (Space n), IsConvexBody K →
    (symplecticMeanWidth K = meanWidth K ↔
      ∃ (Q : Space n ≃ₗᵢ[ℂ] Space n) (a : Space n), IsToric ((fun z => Q z + a) '' K))

theorem main : ∀ n : ℕ, 2 ≤ n →
    ¬ ToricCharacterization n ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (Space n), IsConvexBody K ∧ IsToric K ∧
      symplecticMeanWidth K < ε * meanWidth K := by sorry

end OMA.S_arxiv_2602_07220_c2

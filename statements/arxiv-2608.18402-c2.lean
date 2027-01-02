-- corrects: arxiv-2608.18402
import Mathlib

/-!
Algorithms for adaptive and heteroskedastic linear regression at the computational threshold
(Spencer Compton, Tselil Schramm), https://arxiv.org/abs/2608.18402
Credit: @Harry-Jing

What the source asks. In planted linear regression (the paper's definition def:planted) the
covariates X_i are i.i.d. N(0, I_d), the labels are Y_i = <X_i, beta> + eps_i, and the noise vector is
exchangeable with exactly m entries equal to zero and the other n - m entries i.i.d. N(0, 1). The
paper conjectures that recovering beta exactly (or with error far below sqrt(d/n)) has an
information-computation gap between m = d + 1 and m ~ d^(3/4) n^(1/4).

What this edition states: a PARTIAL ANSWER, namely two facts that the paper itself settles about this
gap, for the very model of the conjecture.
(1) The information side (stated in the paper's introduction, right after the definition): as soon as
m >= d + 1, almost surely beta is the one and only vector b whose hyperplane y = <x, b> contains at
least d + 1 of the samples. So beta is determined exactly by the data.
(2) The barrier for convex M-estimation (the paper's theorem thm:no-m-est): there are universal
constants c, C > 0 such that for every finite convex loss rho, every beta and all n, d, m with
m <= min(c sqrt(n d), n / 2), the probability that beta is the unique minimizer of
b |-> sum_i rho(Y_i - <X_i, b>) is at most C (exp(-c d) + exp(-c m)).
Together: for m between d + 1 and min(c sqrt(n d), n / 2), exact recovery is information-theoretically
possible, while every convex M-estimator fails, except with probability O(exp(-c d) + exp(-c m)).
Both results are due to Compton and Schramm, https://arxiv.org/abs/2608.18402 .

What the earlier statement got wrong: it only stated an auxiliary measure fact (a ball of mass more
than one half contains the center of symmetry), which says nothing about planted linear regression.

What is NOT covered: the conjecture itself (that NO polynomial-time algorithm recovers beta when m is
far below d^(3/4) n^(1/4)), which remains open; the paper's polynomial-time estimator above that
threshold; its statistical query lower bound; the variant of the model with i.i.d. mixture noise.

Conventions. Vectors of R^d are functions Fin d -> R, and <x, b> is the dot product. The law of
(X, eps) is written out: a set S of m noiseless samples is drawn uniformly among the m-element subsets
of the n samples, and given S everything is independent, the entries of X being N(0, 1), eps_i = 0 for
i in S and eps_i ~ N(0, 1) for i not in S. This is the exchangeable noise of the paper. The
probability of an event is its measure (outer measure, if the event were not measurable), and the
loss rho is fixed before the sample is drawn.
-/

namespace OMA.S_arxiv_2608_18402_c2

open MeasureTheory ProbabilityTheory

/-- The law of the design: `n` independent covariates `X i`, each a standard Gaussian vector
`N(0, I_d)`, that is, with `d` independent `N(0, 1)` coordinates. -/
noncomputable def designLaw (n d : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-- The law of the noise vector when `S` is the set of noiseless samples: the entries are
independent, `0` for `i ∈ S` and `N(0, 1)` for `i ∉ S`. -/
noncomputable def noiseLaw (n : ℕ) (S : Finset (Fin n)) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => if i ∈ S then Measure.dirac 0 else gaussianReal 0 1

/-- The law of the pair (design, noise) in planted linear regression with `n` samples in dimension
`d`, exactly `m` of them noiseless: the set `S` of noiseless samples is uniform among the `m`-element
subsets of `Fin n`, and the design is independent of `S` and of the noise. -/
noncomputable def plantedLaw (n d m : ℕ) :
    Measure ((Fin n → Fin d → ℝ) × (Fin n → ℝ)) :=
  ((n.choose m : ENNReal))⁻¹ •
    ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)),
      (designLaw n d).prod (noiseLaw n S)

/-- The observed labels `Y i = ⟨X i, β⟩ + ε i`. -/
def labels {n d : ℕ} (β : Fin d → ℝ) (X : Fin n → Fin d → ℝ) (ε : Fin n → ℝ) : Fin n → ℝ :=
  fun i => X i ⬝ᵥ β + ε i

/-- The samples `(X i, Y i)` that lie on the hyperplane `y = ⟨x, b⟩`. -/
noncomputable def fitted {n d : ℕ} (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) (b : Fin d → ℝ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => Y i = X i ⬝ᵥ b

/-- The objective of the `M`-estimator with loss `ρ`: `L_ρ(b) = ∑ i, ρ (Y i - ⟨X i, b⟩)`. -/
noncomputable def objective {n d : ℕ} (ρ : ℝ → ℝ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ)
    (b : Fin d → ℝ) : ℝ :=
  ∑ i, ρ (Y i - X i ⬝ᵥ b)

/-- The set of global minimizers over `ℝ^d` of the objective of the `M`-estimator with loss `ρ`. -/
def argminSet {n d : ℕ} (ρ : ℝ → ℝ) (X : Fin n → Fin d → ℝ) (Y : Fin n → ℝ) :
    Set (Fin d → ℝ) :=
  {b | ∀ b', objective ρ X Y b ≤ objective ρ X Y b'}

theorem main :
    (∀ (n d m : ℕ) (β : Fin d → ℝ), d + 1 ≤ m → m ≤ n →
      ∀ᵐ ω ∂(plantedLaw n d m), ∀ b : Fin d → ℝ,
        d + 1 ≤ (fitted ω.1 (labels β ω.1 ω.2) b).card ↔ b = β) ∧
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n d m : ℕ) (β : Fin d → ℝ) (ρ : ℝ → ℝ),
      ConvexOn ℝ Set.univ ρ →
      (m : ℝ) ≤ min (c * Real.sqrt (n * d)) (n / 2) →
      plantedLaw n d m {ω | argminSet ρ ω.1 (labels β ω.1 ω.2) = {β}} ≤
        ENNReal.ofReal (C * (Real.exp (-c * d) + Real.exp (-c * m))) := by sorry

end OMA.S_arxiv_2608_18402_c2

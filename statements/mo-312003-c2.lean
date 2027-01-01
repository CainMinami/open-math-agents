-- corrects: mo-312003
import Mathlib

/-!
# Is it possible that the following integral is 0? No.

Source: https://mathoverflow.net/questions/312003 (asked by user173856 on 2018-10-04).
Credit: @pankajarm

## The question, word for word

> Given any integer $n\geqslant1$, let $E,F$ be two subsets of $\{\{i,j\}:1\leqslant i<j\leqslant n\}$ such that every two sets in $F$ are disjoint.
>
> It is not difficult to see that
> $$\int_{1<|z|<2}\prod_{\{i,j\}\in E}\left(\frac{z_i}{z_j}+\frac{z_j}{z_i}-2\right)dz\neq0$$
> where $|z|=\sqrt{|z_1|^2+\cdots+|z_n|^2}$ and $dz$ denotes the Lebesgue measure on $\mathbb{C}^n$.
>
> My question is whether it is possible that
> $$\int_{1<|z|<2}\prod_{\{i,j\}\in E}\left(\frac{z_i}{z_j}+\frac{z_j}{z_i}-2\right)\prod_{\{i,j\}\in F}|z_i-z_j|^2dz=0.$$
> I would be very grateful for thoughts on how to tackle this problem. Any idea is welcome!

## What is stated

For every `n ≥ 1` and all sets `E`, `F` of pairs of different indices such that every two different
pairs in `F` are disjoint, `main` says three things. Write `Q` for the integrand of the question and
`A` for the annulus `1 < |z| < 2`.

1. The asker's own integral: if `Q` is integrable on `A`, then `∫_A Q dz ≠ 0`. This is the last
   display of the question, over the whole annulus and with nothing cut away. The answer is no.
2. When that integral exists: `Q` is integrable on `A` (that is, `∫_A |Q| dz < ∞`) exactly when every
   two different pairs in `E` are disjoint. The set `F` plays no role in this.
3. All cases, convergent or not: for `ε > 0` let `A_ε` be the part of `A` where `|z_i| > ε` for every
   `i`. Then `Q` is integrable on every `A_ε`, and `∫_{A_ε} Q dz` tends, as `ε → 0+`, to a real
   number `L` with `(-1)^|E| L > 0`. So the limit exists, is not `0`, and has the sign `(-1)^|E|`. If
   `Q` is integrable on `A`, then `∫_A Q dz = L`, so the asker's integral has that sign too.

## How non-convergent cases are treated

If some index lies in two pairs of `E`, then `∫_A |Q| dz = ∞` by clause 2, and the integral in the
question has no value as a Lebesgue integral. (Lean gives such an integral the default value `0`. This
is a convention about notation and says nothing about the question.) The question puts no
condition on `E` and does not say how it reads the integral then. This edition does as follows.

* It does not claim that the integral of the question is nonzero, or zero, in those cases. Clause 1
  has the hypothesis that `Q` is integrable, and clause 2 says exactly which cases that leaves.
* For those cases it gives clause 3, about the limit of the integrals over `A_ε`. Cutting out the
  sets `|z_i| ≤ ε` around the poles, in the same way for all coordinates, is our choice of a
  principal value. It is not in the source.
* Other ways to give a divergent integral a value (cutting at different rates in different
  coordinates, iterated integrals, analytic continuation) are not covered.

## Conventions

* `ℂⁿ` is `Fin n → ℂ` with its product Lebesgue measure. The Euclidean norm is written out in
  `annulus`, because the norm of Mathlib on this type is the maximum norm.
* A pair `{i, j}` with `i < j` is an element of `Sym2 (Fin n)` which is not on the diagonal.
* Where a coordinate is `0` the quotients are not defined; Lean sets `x / 0 = 0` there. These points
  form a set of measure zero, so they do not change any integral or any integrability.
* `F` may be empty, so the integral which the asker calls nonzero is included, with the same treatment
  of the cases in which it does not converge.

## How it is settled

On `A_ε` one expands, for each pair in `F`,
`|z_i - z_j|² = |z_j|² (1 - z_i/z_j) + |z_i|² (1 - z_j/z_i)`. So `Q` is a sum, over all ways to choose
one index from each pair of `F`, of the product of the `|z_s|²` over the chosen indices `s` times a
Laurent polynomial in `z`. The set `A_ε` and the measure do not change under rotation of the single
coordinates, so in each Laurent polynomial only the constant term survives integration, and this
constant term is its mean over the torus `|u_1| = ⋯ = |u_n| = 1`. As the pairs in `F` are disjoint, a
permutation of the coordinates takes one choice of indices to any other, so the integral `V_ε` of the
product of the `|z_s|²` over `A_ε` is the same for all choices. Hence `∫_{A_ε} Q dz` is `V_ε` times
the mean of `Q` over the torus. There `u_i/u_j + u_j/u_i - 2 = -|u_i - u_j|²`, so that mean is
`(-1)^|E|` times a positive number. Finally `V_ε` tends to a positive number, and dominated
convergence gives the last part of clause 3.

For clause 2, `|z_i/z_j + z_j/z_i - 2| = |z_i - z_j|² / (|z_i| |z_j|)`. If the pairs in `E` are
disjoint, `|Q|` is at most a constant times the product of all `1/|z_i|`, which is integrable. If an
index `v` lies in two pairs of `E`, then near a suitable point with `z_v = 0` the function `|Q|` is at
least a constant times `1/|z_v|²`, which is not integrable in the plane.

## Earlier work

* The question page had no answers and no comments when it was read for this edition (2026-12-31).
  The argument above and its Lean proof were written for this edition. No search of the literature
  for an earlier proof was made. That the integral without the factors from `F` is nonzero is the
  asker's remark.
* The former edition `statements/mo-312003.lean` asks for `n`, `E`, `F` with
  `∫ z in annulus n, integrand E F z = 0` and has no integrability hypothesis. Its merged proof (pull
  request 183672, credited on the site to cdev9) takes three indices, two pairs in `E` with a common
  index and `F` empty, shows that the integrand is not integrable, and uses the default value `0`.
  So it does not answer the question. This was reported by Tachy in review issue 204479 and confirmed
  there by jwiedeman, mradon1337, jswiergo (2026-12-06) and CydeWeys (2026-12-09).
* jwiedeman and mradon1337 also explained in that issue, for that example, why the integrand is not
  integrable (it is of size `1/|z_0|²` near `z_0 = 0`); the second half of clause 2 is this estimate
  for general `E` and `F`. jwiedeman noted that the asker's own integral with `F` empty does not
  converge absolutely in this example either, and that the statement needs an integrability
  hypothesis or another way to exclude such choices.
-/

namespace OMA.S_mo_312003_c2

open MeasureTheory Filter Topology

/-- The open annulus `1 < |z| < 2` in `ℂⁿ`, where `|z| = √(|z₁|² + ⋯ + |zₙ|²)`. (The norm that Mathlib
puts on `Fin n → ℂ` is the maximum norm, so the Euclidean one is written out.) -/
def annulus (n : ℕ) : Set (Fin n → ℂ) :=
  {z | 1 < √(∑ i, ‖z i‖ ^ 2) ∧ √(∑ i, ‖z i‖ ^ 2) < 2}

/-- The part of the annulus on which every coordinate has modulus larger than `ε`. -/
def truncated (n : ℕ) (ε : ℝ) : Set (Fin n → ℂ) :=
  {z | z ∈ annulus n ∧ ∀ i, ε < ‖z i‖}

/-- The factor `zᵢ/zⱼ + zⱼ/zᵢ - 2` of an unordered pair `{i, j}`. -/
noncomputable def quotientFactor {n : ℕ} (z : Fin n → ℂ) : Sym2 (Fin n) → ℂ :=
  Sym2.lift ⟨fun i j => z i / z j + z j / z i - 2, fun i j => by ring⟩

/-- The factor `|zᵢ - zⱼ|²` of an unordered pair `{i, j}`. -/
noncomputable def distanceFactor {n : ℕ} (z : Fin n → ℂ) : Sym2 (Fin n) → ℂ :=
  Sym2.lift ⟨fun i j => ((‖z i - z j‖ ^ 2 : ℝ) : ℂ), fun i j => by simp [norm_sub_rev]⟩

/-- The integrand of the question,
`∏_{{i,j} ∈ E} (zᵢ/zⱼ + zⱼ/zᵢ - 2) · ∏_{{i,j} ∈ F} |zᵢ - zⱼ|²`. -/
noncomputable def integrand {n : ℕ} (E F : Finset (Sym2 (Fin n))) (z : Fin n → ℂ) : ℂ :=
  (∏ e ∈ E, quotientFactor z e) * ∏ e ∈ F, distanceFactor z e

/-- Every two different pairs in `G` are disjoint: no index lies in two of them. -/
def PairsDisjoint {n : ℕ} (G : Finset (Sym2 (Fin n))) : Prop :=
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → ∀ i, i ∈ e → i ∉ f

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ E F : Finset (Sym2 (Fin n)),
      (∀ e ∈ E, ¬ e.IsDiag) → (∀ e ∈ F, ¬ e.IsDiag) → PairsDisjoint F →
      (IntegrableOn (integrand E F) (annulus n) →
        ∫ z in annulus n, integrand E F z ≠ 0) ∧
      (IntegrableOn (integrand E F) (annulus n) ↔ PairsDisjoint E) ∧
      ∃ L : ℝ, 0 < (-1) ^ E.card * L ∧
        (∀ ε > 0, IntegrableOn (integrand E F) (truncated n ε)) ∧
        Tendsto (fun ε : ℝ => ∫ z in truncated n ε, integrand E F z) (𝓝[>] 0) (𝓝 (L : ℂ)) ∧
        (IntegrableOn (integrand E F) (annulus n) →
          ∫ z in annulus n, integrand E F z = (L : ℂ)) := by
  sorry

end OMA.S_mo_312003_c2

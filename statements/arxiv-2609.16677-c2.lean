-- corrects: arxiv-2609.16677
import Mathlib

/-!
Newton geometry of Bogdanov-Takens degeneracies in integrable dilatonic models: invariant divisors and boundary
multiplicity, https://arxiv.org/abs/2609.16677 (E. Chan-Lopez, A. Martin-Ruiz, J. M. Paulin Fuentes)
Credit: @pankajarm

Question: "establishing a general Bernstein-Kushnirenko multiplicity theorem for non-convenient Newton diagrams is left
open". For convenient germs the multiplicity is at least the mixed covolume of the diagrams, with equality under
nondegeneracy (Theorem 7.3 of the paper, quoted there). For a non-convenient g the paper regularizes the diagram with
g + x^N + y^N, and its Remark 7.5(ii) says it has not shown that this leaves the multiplicity of the germs unchanged.

Partial answer. Multiplicity means `dim_K K[[x,y]]/(f,g)`, for formal power series over any field K.
(1) For ALL f, g with finite multiplicity mu, and all M, N > mu, the ideals (f + x^M + y^M, g + x^N + y^N) and
(f, g + x^N + y^N) are both equal to (f, g). So regularizing keeps the multiplicity: every pair of finite multiplicity,
convenient or not, has the same multiplicity as a convenient pair (f + x^M + y^M is convenient for all but at most two M). This settles the point of Remark 7.5(ii).
(2) If g = x^a y^b U with U a unit and f is convenient, with diagram edges (p_k, -q_k), then the multiplicity is finite
and equals a * sum q_k + b * sum p_k, and for all large N it equals sum_{k,i} min(p_k q'_i, p'_i q_k), where
(p'_i, -q'_i) are the edges of a diagram of g + x^N + y^N. No nondegeneracy is assumed. This second part is
Propositions 7.1 and 7.4 of the paper; it contains both of its equilibria (a, b) = (1, 1) and (1, 0).
Not proved: the lower bound by the mixed covolume, or the equality under nondegeneracy, for general non-convenient pairs;
over C, (1) reduces these to Theorem 7.3 applied to the regularized pair, but that deduction is not part of `main`.
The mixed covolume enters through the closed edge formula of Proposition 7.2, not as an area.
We did not check whether (1) is in the literature (finite determinacy arguments of this kind are standard).
The parent stated Proposition 3.1 of the paper, on first integrals, which does not concern this question.
-/

namespace OMA.S_arxiv_2609_16677_c2

open MvPowerSeries Filter

/-- The exponent `(i, j)` of the monomial `x^i y^j`, where `x = X 0` and `y = X 1`. -/
noncomputable def pt (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

/-- The local multiplicity `dim K⟦x,y⟧ / (f, g)`. -/
noncomputable def mult {K : Type} [Field K] (f g : MvPowerSeries (Fin 2) K) : ℕ :=
  Module.finrank K (MvPowerSeries (Fin 2) K ⧸ Ideal.span {f, g})

/-- The regularization `f + x^N + y^N`, which makes the Newton diagram convenient. -/
noncomputable def reg {K : Type} [Field K] (N : ℕ) (f : MvPowerSeries (Fin 2) K) :
    MvPowerSeries (Fin 2) K := f + X 0 ^ N + X 1 ^ N

/-- `E = [(p₁,q₁), (p₂,q₂), ...]` lists the edge vectors `(pₖ, -qₖ)` of a convenient Newton diagram of `f`, from the
`y`-axis to the `x`-axis: every vertex is in the support of `f`, and no support point is below the line of an edge. -/
structure IsDiagram {K : Type} [Field K] (f : MvPowerSeries (Fin 2) K) (E : List (ℕ × ℕ)) : Prop where
  pos : ∀ e ∈ E, 0 < e.1 ∧ 0 < e.2
  vertex : ∀ k ≤ E.length, coeff (pt ((E.take k).map Prod.fst).sum ((E.drop k).map Prod.snd).sum) f ≠ 0
  above : ∀ i j, coeff (pt i j) f ≠ 0 → ∀ (k : ℕ) (h : k < E.length),
    E[k].2 * ((E.take k).map Prod.fst).sum + E[k].1 * ((E.drop k).map Prod.snd).sum ≤ E[k].2 * i + E[k].1 * j

/-- The closed formula `∑ min(p q', p' q)` for the mixed covolume of two convenient diagrams. -/
def mixedCovol (E E' : List (ℕ × ℕ)) : ℕ :=
  (E.map fun e => (E'.map fun e' => min (e.1 * e'.2) (e'.1 * e.2)).sum).sum

theorem main : ∀ (K : Type) [Field K],
    (∀ f g : MvPowerSeries (Fin 2) K, Module.Finite K (MvPowerSeries (Fin 2) K ⧸ Ideal.span {f, g}) →
      ∀ M N, mult f g < M → mult f g < N →
        Ideal.span {reg M f, reg N g} = Ideal.span {f, g} ∧ mult (reg M f) (reg N g) = mult f g ∧
        Ideal.span {f, reg N g} = Ideal.span {f, g} ∧ mult f (reg N g) = mult f g) ∧
    (∀ (f U : MvPowerSeries (Fin 2) K) (E : List (ℕ × ℕ)) (a b : ℕ), IsDiagram f E → IsUnit U →
      Module.Finite K (MvPowerSeries (Fin 2) K ⧸ Ideal.span {f, X 0 ^ a * X 1 ^ b * U}) ∧
      mult f (X 0 ^ a * X 1 ^ b * U) = a * (E.map Prod.snd).sum + b * (E.map Prod.fst).sum ∧
      ∀ᶠ N in atTop, ∃ E', IsDiagram (reg N (X 0 ^ a * X 1 ^ b * U)) E' ∧
        mult f (X 0 ^ a * X 1 ^ b * U) = mixedCovol E E') := by sorry

end OMA.S_arxiv_2609_16677_c2

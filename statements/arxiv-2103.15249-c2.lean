-- corrects: arxiv-2103.15249
import Mathlib

/-!
Phase transition in noisy high-dimensional random geometric graphs, https://arxiv.org/abs/2103.15249
Credit: @Harry-Jing

What the source asks. Liu and Racz study when the latent geometry of the soft random geometric graph
G(n,p,d,q) can be detected, that is, how the total variation distance TV(G(n,p), G(n,p,d,q)) behaves.
In G(n,p,d,q) the points x_1, ..., x_n are independent and uniform on the sphere S^(d-1), and, given
the points, the pairs i < j are joined independently with probability phi_q(<x_i, x_j>), where
phi_q(x) = (1 - q) p + q 1{x ≥ t} and the threshold t = t_(p,d) is fixed by P(<x_1, x_2> ≥ t) = p.
Their Theorem 1.1 shows TV → 0 if n q → 0 or n^3 q^2 / d → 0, and TV → 1 if n^3 q^6 / d → ∞; the
regime in between is left open.

What this edition states: a PARTIAL answer (kind B), namely Theorem 3.3 of the paper (Liu and Racz,
arXiv 2103.15249v1, Section 3.1, label th:upper_a1), in the generality in which the paper proves it:
for all n, every dimension d ≥ 1, every p in [0,1] and every 0 ≤ q ≤ 1/2,
  TV(G(n,p), G(n,p,d,q)) ≤ n q / 2.
This is the quantitative form of the large-noise half of the impossibility statement of Theorem 1.1:
if n q → 0 then geometry cannot be detected, whatever the dimension.

What the earlier statement got wrong: it stated an integral estimate from inside the proof of
Lemma 4.5 (a second moment of an angle), which says nothing about detection or total variation.

NOT covered: the open intermediate regime n^3 q^6 ≪ d ≪ n^3 q^2 (the paper has no conjecture for the
critical exponent), the other impossibility regime n^3 q^2 / d → 0, the possibility result
n^3 q^6 / d → ∞, and the random dot product variant of the paper. The existence of the threshold
t_(p,d) is not proved here either: the theorem is stated for every real t with the defining property
P(<x_1, x_2> ≥ t) = p (such t exists for all p when d ≥ 2, since the inner product then has a
continuous distribution).

Conventions. The vertex set is Fin n. A graph on it is encoded by its edge indicators
a : Pair n → Bool on the pairs i < j, exactly the entries a_(i,j), i < j, of the adjacency matrix
used in the paper; the graphs on n labelled vertices correspond bijectively to these indicator
functions. The law of each model is given by its probability mass function, as in the displays
labelled eq:P_srgg and eq:gnp of the paper, and TV is half the l^1 distance of the two mass functions. The uniform
distribution on the sphere is the surface measure `Measure.toSphere` of Mathlib normalized to mass 1.
The hypothesis d ≥ 1 only excludes the empty sphere.
-/

namespace OMA.S_arxiv_2103_15249_c2

open MeasureTheory

/-- The unit sphere S^(d-1) of the Euclidean space R^d. -/
abbrev Sph (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The uniform probability distribution on the sphere S^(d-1): the surface measure of Mathlib,
divided by its total mass. -/
noncomputable def unif (d : ℕ) : Measure (Sph d) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- The pairs i < j of vertices of Fin n (the possible edges). -/
abbrev Pair (n : ℕ) : Type := {e : Fin n × Fin n // e.1 < e.2}

/-- The connection function of the paper: phi_q(x) = (1 - q) p + q 1{x ≥ t}. -/
noncomputable def phi (p q t x : ℝ) : ℝ := (1 - q) * p + q * (if t ≤ x then 1 else 0)

/-- The probability that the Erdos-Renyi graph G(n,p) equals the graph with edge indicators a:
the product over the pairs i < j of p (edge) or 1 - p (non-edge). -/
noncomputable def probER (n : ℕ) (p : ℝ) (a : Pair n → Bool) : ℝ :=
  ∏ e : Pair n, if a e then p else 1 - p

/-- The probability that the soft random geometric graph G(n,p,d,q) with threshold t equals the
graph with edge indicators a: the expectation, over independent uniform points x_1, ..., x_n of the
sphere, of the product over the pairs i < j of k_(i,j) (edge) or 1 - k_(i,j) (non-edge), where
k_(i,j) = phi_q(<x_i, x_j>). -/
noncomputable def probSoft (n d : ℕ) (p q t : ℝ) (a : Pair n → Bool) : ℝ :=
  ∫ x : Fin n → Sph d,
    ∏ e : Pair n,
      (if a e then
        phi p q t (inner ℝ (x e.1.1 : EuclideanSpace ℝ (Fin d)) (x e.1.2 : EuclideanSpace ℝ (Fin d)))
      else
        1 - phi p q t
          (inner ℝ (x e.1.1 : EuclideanSpace ℝ (Fin d)) (x e.1.2 : EuclideanSpace ℝ (Fin d))))
    ∂(Measure.pi fun _ : Fin n => unif d)

/-- The total variation distance between G(n,p) and G(n,p,d,q) (with threshold t): half the sum,
over all graphs on n labelled vertices, of the absolute difference of the two probabilities. -/
noncomputable def tv (n d : ℕ) (p q t : ℝ) : ℝ :=
  (1 / 2) * ∑ a : Pair n → Bool, |probER n p a - probSoft n d p q t a|

theorem main :
    ∀ (n d : ℕ) (p q t : ℝ), 1 ≤ d → 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 / 2 →
      ((unif d).prod (unif d))
          {z : Sph d × Sph d |
            t ≤ inner ℝ (z.1 : EuclideanSpace ℝ (Fin d)) (z.2 : EuclideanSpace ℝ (Fin d))}
        = ENNReal.ofReal p →
      tv n d p q t ≤ n * q / 2 := by sorry

end OMA.S_arxiv_2103_15249_c2

-- corrects: arxiv-2107.00216
import Mathlib

/-!
Almost-Orthogonal Bases for Inner Product Polynomials (C. Jones, A. Potechin), https://arxiv.org/abs/2107.00216
Credit: @Harry-Jing

What the source asks. For independent uniform unit vectors `d_u` in `ℝ^n` the paper orthogonalizes the monomials
`m_G = ∏_{uv ∈ E(G)} ⟨d_u, d_v⟩` (one for each loopless multigraph `G`) by degree, which gives polynomials `p_G`, and
studies the sign of `E[p_G p_H]`. In the spherical case the paper shows that this expectation can be negative, for
arbitrarily large `n`, and conjectures (abstract and Conjecture 3.21, an asymptotic statement for `n → ∞`) that this
cannot happen when `G ∪ H` is planar.

What this edition states: a PARTIAL ANSWER, namely the part which the paper settles. For the decomposition of the
complete graph `K_5` into the 5-cycle `G` and the complementary 5-cycle `H`, in every dimension `n ≥ 1`,
`E[p_G p_H] = -8 (n-1)(n-2)(n-4) / (n^8 (n+2)^4)`, which is negative for every `n ≥ 5`. So the inner product can be
negative even for a fixed pair of graphs and all large `n`, and the planarity hypothesis of the conjecture cannot be
dropped. This is the result of Jones and Potechin (Section 3.1 of the paper, with the computation in its appendix `Inner product of K_5 in the spherical case`).

What is NOT covered: the conjecture itself, that is, any statement about all planar `G ∪ H`. It remains open.

What the earlier statement got wrong: it asserted nonnegativity for all planar pairs in every fixed dimension,
including very small ones, while the conjecture is about `n → ∞`; its disproof in dimension 3 says nothing about the
paper's question. Here nothing is claimed about planar pairs, and the sign statement holds for all `n ≥ 5`.

Conventions. Vertices are `0, …, 4` instead of `1, …, 5`. A loopless multigraph is a multiset of non-diagonal unordered
pairs. `p_G` is characterized as in the paper (Fact 1.2 and Lemma 3.15: the output of the degree-orthogonal Gram-Schmidt
process): `p_G` is `m_G` plus a linear combination of monomials with fewer edges, and it is orthogonal to every
monomial with fewer edges. The theorem includes the existence of `p_G` and `p_H` and holds for all functions with these
two properties (any two of them agree almost everywhere). The uniform distribution on the sphere is the surface
measure divided by its total mass.
-/

open MeasureTheory

namespace OMA.S_arxiv_2107_00216_c2

/-- The unit sphere `S^{n-1}` of `ℝ^n`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The uniform probability distribution on `S^{n-1}`: the surface measure divided by its total mass. -/
noncomputable def unif (n : ℕ) : Measure (Sph n) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- The expectation of `f (d)` when the vectors `d_u`, `u ∈ V`, are independent and uniform on `S^{n-1}`. -/
noncomputable def expect {V : Type} [Fintype V] (n : ℕ) (f : (V → Sph n) → ℝ) : ℝ :=
  ∫ d, f d ∂(Measure.pi fun _ : V => unif n)

/-- A loopless multigraph on the vertex set `V`: a finite multiset of unordered pairs of distinct vertices. -/
structure Multigraph (V : Type) where
  /-- the edges, with multiplicity -/
  edges : Multiset (Sym2 V)
  /-- there are no self-loops -/
  loopless : ∀ e ∈ edges, ¬ e.IsDiag

/-- The inner product variable `x_{uv} = ⟨d_u, d_v⟩` attached to an unordered pair `uv`. -/
noncomputable def edgeVar {V : Type} {n : ℕ} (d : V → Sph n) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => inner ℝ (d u : EuclideanSpace ℝ (Fin n)) (d v : EuclideanSpace ℝ (Fin n)),
    fun u v => (real_inner_comm _ _)⟩ e

/-- The monomial `m_G = ∏_{uv ∈ E(G)} ⟨d_u, d_v⟩`, as a function on `(S^{n-1})^V`. -/
noncomputable def mono {V : Type} (n : ℕ) (G : Multigraph V) (d : V → Sph n) : ℝ :=
  (G.edges.map (edgeVar d)).prod

/-- `p` is the polynomial `p_G` of the degree-orthogonal basis in dimension `n`: it is `m_G` plus a linear combination
of monomials `m_K` with fewer edges than `G`, and it is orthogonal to all these `m_K`. -/
def IsBasisPoly {V : Type} [Fintype V] (n : ℕ) (G : Multigraph V) (p : (V → Sph n) → ℝ) : Prop :=
  (p - mono n G ∈ Submodule.span ℝ {f | ∃ K : Multigraph V, K.edges.card < G.edges.card ∧ f = mono n K}) ∧
    ∀ K : Multigraph V, K.edges.card < G.edges.card → expect n (fun d => p d * mono n K d) = 0

/-- The 5-cycle `0 1 2 3 4` (the outer pentagon of `K_5`). -/
def pentagon : Multigraph (Fin 5) where
  edges := {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(0, 4)}
  loopless := by decide

/-- The complementary 5-cycle `0 2 4 1 3` (the inner pentagram of `K_5`). -/
def pentagram : Multigraph (Fin 5) where
  edges := {s(0, 2), s(0, 3), s(1, 3), s(1, 4), s(2, 4)}
  loopless := by decide

theorem main :
    (∀ e : Sym2 (Fin 5), ¬ e.IsDiag → (pentagon.edges + pentagram.edges).count e = 1) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∃ p, IsBasisPoly n pentagon p) ∧ (∃ q, IsBasisPoly n pentagram q) ∧
      ∀ p q : (Fin 5 → Sph n) → ℝ, IsBasisPoly n pentagon p → IsBasisPoly n pentagram q →
        expect n (fun d => p d * q d) =
            -8 * ((n : ℝ) - 1) * (n - 2) * (n - 4) / ((n : ℝ) ^ 8 * (n + 2) ^ 4) ∧
          (5 ≤ n → expect n (fun d => p d * q d) < 0) := by sorry

end OMA.S_arxiv_2107_00216_c2

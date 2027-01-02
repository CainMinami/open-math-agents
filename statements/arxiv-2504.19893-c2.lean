-- corrects: arxiv-2504.19893
import Mathlib

/-!
Separator-based derivations of graphic arrangements (main theorem), https://arxiv.org/abs/2504.19893
Credit: @Harry-Jing

What the source asks: the paper of Leonie Mühlherr sets out to describe an explicit generating set of the module
D(A(G)) of logarithmic derivations of the graphic arrangement A(G) of an arbitrary graph G, beyond the free (chordal)
case. Its answer is the main theorem, quoted here from the introduction (Theorem 1.3):

> Let G be a graph, then there exists a minimal generating set for D(A(G)) which consists of θ_0, …, θ_κ for κ the
> connectivity of G and a finite set of separator-based A-derivations.

Here θ_k = ∑_i x_i^k D_i, and the separator-based derivation of a separator T of G and a connected component C of
G ∖ T is θ_C^T = ∑_{i ∈ C} ∏_{t ∈ T} (x_i − x_t) D_i (Definition 1.2).

What this edition states: exactly this main theorem, for every field K and every graph G on the vertices 1, …, ℓ
with ℓ ≥ 1. It is the result of the paper named above (Leonie Mühlherr, https://arxiv.org/abs/2504.19893).

Kind: a partial answer to the programme of the abstract (the non-free case in general), namely the theorem by which
the paper itself settles the question of explicit generators. NOT covered: the bounds on the derivation degree
sequence (Section 4 of the paper), the finer version with descending chains over minimal separators only
(Theorem 3.14), and the further problems listed at the end of the paper (projective dimension, freeness subclasses,
other classes of arrangements).

What the earlier statement got wrong: it stated only the routine Lemma 3.4, that each θ_C^T lies in D(A(G)), and said
nothing about generating D(A(G)), which is the content of the paper.

Conventions:
* The vertex set {1, …, ℓ} is `Fin ℓ`, S = K[x_1, …, x_ℓ] is `MvPolynomial (Fin ℓ) K`, D_i is `pderiv i`.
* D(A(G)) is `logDer K G`, the S-submodule of Der_K(S) of all θ with θ(x_i − x_j) ∈ (x_i − x_j)·S for every edge
  {i, j} of G; the hyperplanes of A(G) are the kernels of x_i − x_j for the edges {i, j}.
* G ∖ T is the induced subgraph on the complement of T. T is a separator when G ∖ T has two vertices that are not
  joined by a path. Separators are not assumed to be minimal, as in Definition 1.2.
* G is k-connected when ℓ > k and G ∖ X is connected for every X with fewer than k vertices, and κ(G) is the greatest
  such k (Definition 2.5). So κ(K_ℓ) = ℓ − 1, and κ(G) = 0 for a disconnected graph.
* The paper assumes throughout that G is connected. The theorem is stated here without that assumption (only ℓ ≥ 1 is
  needed), which contains the connected case.
* A minimal generating set is a generating set no proper subset of which generates.
-/

namespace OMA.S_arxiv_2504_19893_c2

open MvPolynomial

/-- The `S`-module `Der_K(S)` of `K`-linear derivations of `S = K[x_1, …, x_ℓ]`. -/
abbrev Der (K : Type*) [Field K] (ℓ : ℕ) : Type _ :=
  Derivation K (MvPolynomial (Fin ℓ) K) (MvPolynomial (Fin ℓ) K)

/-- The module `D(A(G))` of logarithmic derivations of the graphic arrangement
`A(G) = {ker (x_i − x_j) : {i, j} an edge of G}`: all `θ` with `θ(x_i − x_j) ∈ (x_i − x_j)·S` for every edge. -/
def logDer (K : Type*) [Field K] {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) :
    Submodule (MvPolynomial (Fin ℓ) K) (Der K ℓ) where
  carrier := {θ | ∀ i j, G.Adj i j → (X i - X j : MvPolynomial (Fin ℓ) K) ∣ θ (X i - X j)}
  add_mem' := fun ha hb i j h => by
    rw [Derivation.add_apply]
    exact dvd_add (ha i j h) (hb i j h)
  zero_mem' := fun i j _ => by
    rw [Derivation.zero_apply]
    exact dvd_zero _
  smul_mem' := fun c θ hθ i j h => by
    rw [Derivation.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_left (hθ i j h) c

/-- The graph `G ∖ T`: remove the vertices in `T` and all edges that contain one of them. -/
abbrev removeVerts {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) (T : Finset (Fin ℓ)) :
    SimpleGraph ((T : Set (Fin ℓ))ᶜ : Set (Fin ℓ)) :=
  G.induce ((T : Set (Fin ℓ))ᶜ)

/-- `T` is a separator of `G`: some two vertices outside `T` are not joined by a path that avoids `T`. -/
def IsSeparator {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) (T : Finset (Fin ℓ)) : Prop :=
  ∃ a b : ((T : Set (Fin ℓ))ᶜ : Set (Fin ℓ)), ¬ (removeVerts G T).Reachable a b

/-- `C` is the vertex set of a connected component of `G ∖ T`. -/
def IsComponentOf {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) (T C : Finset (Fin ℓ)) : Prop :=
  ∃ c : (removeVerts G T).ConnectedComponent, (C : Set (Fin ℓ)) = Subtype.val '' c.supp

/-- `G` is `k`-connected: it has more than `k` vertices, and `G ∖ X` is connected for every set `X` of fewer than
`k` vertices. -/
def IsKConnected {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) (k : ℕ) : Prop :=
  k < ℓ ∧ ∀ X : Finset (Fin ℓ), X.card < k → (removeVerts G X).Connected

/-- The connectivity `κ(G)`: the greatest `k` such that `G` is `k`-connected (the set of such `k` is bounded by `ℓ`,
and it contains `0` as soon as `ℓ ≥ 1`). -/
noncomputable def connectivity {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) : ℕ :=
  sSup {k | IsKConnected G k}

/-- The derivation `θ_k = ∑_i x_i^k D_i`. -/
noncomputable def powDer (K : Type*) [Field K] (ℓ k : ℕ) : Der K ℓ :=
  ∑ i : Fin ℓ, (X i ^ k : MvPolynomial (Fin ℓ) K) • pderiv i

/-- The separator-based derivation `θ_C^T = ∑_{i ∈ C} ∏_{t ∈ T} (x_i − x_t) D_i`. -/
noncomputable def sepDer (K : Type*) [Field K] {ℓ : ℕ} (T C : Finset (Fin ℓ)) : Der K ℓ :=
  ∑ i ∈ C, (∏ t ∈ T, (X i - X t) : MvPolynomial (Fin ℓ) K) • pderiv i

/-- All separator-based derivations of `G`: the `θ_C^T` with `T` a separator of `G` and `C` a connected component
of `G ∖ T`. -/
def separatorDerivations (K : Type*) [Field K] {ℓ : ℕ} (G : SimpleGraph (Fin ℓ)) : Set (Der K ℓ) :=
  {θ | ∃ T C : Finset (Fin ℓ), IsSeparator G T ∧ IsComponentOf G T C ∧ θ = sepDer K T C}

/-- `B` is a minimal generating set of the submodule `N`: it generates `N`, and no proper subset of `B` does. -/
def IsMinimalGeneratingSet {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) (B : Set M) : Prop :=
  Submodule.span R B = N ∧ ∀ B' : Set M, B' ⊂ B → Submodule.span R B' ≠ N

/-- Main theorem of the paper: `θ_0, …, θ_κ`, with `κ` the connectivity of `G`, together with a suitable finite set
`F` of separator-based derivations, form a minimal generating set of `D(A(G))`. -/
theorem main : ∀ (K : Type*) [Field K] (ℓ : ℕ), 0 < ℓ → ∀ G : SimpleGraph (Fin ℓ),
    ∃ F : Set (Der K ℓ), F.Finite ∧ F ⊆ separatorDerivations K G ∧
      IsMinimalGeneratingSet (logDer K G) ({θ | ∃ k ≤ connectivity G, θ = powDer K ℓ k} ∪ F) := by sorry

end OMA.S_arxiv_2504_19893_c2

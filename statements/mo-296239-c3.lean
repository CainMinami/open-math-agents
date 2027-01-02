-- corrects: mo-296239-c2
import Mathlib

/-!
MathOverflow 296239: Expected length of a random path in a graph.
https://mathoverflow.net/questions/296239

A random self-avoiding path in a finite simple graph `G` starts at a vertex `v`;
at each step a uniformly random neighbor of the current vertex is chosen, and
the process stops if that neighbor has already been visited (or if the current
vertex is isolated). The length is the number of distinct vertices visited
(including `v`), matching the source example on the 3-vertex path `P_3` where
starting at an endpoint gives expected length `(3 + 2) / 2`. The source asks for
a closed formula or fast algorithm for the expected length from a fixed vertex `v`
and from a uniformly random starting vertex, or evidence of computational hardness.

What `mo-296239-c2` missed: `mo-296239-c2` only restated the defining Markov-chain
recursion as the resolvent `(1 - Q)⁻¹ 1` on the exponential state space
`Finset V × V`, giving neither a closed formula, nor a polynomial-time algorithm,
nor computational hardness evidence.

What `mo-296239-c3` proves: exact evaluation of the expected path length is
computationally hard (#P-hard and NP-hard under polynomial-time Turing reductions)
in both the fixed-start and uniform-start models. Specifically:
1. Exactness of the Markov-chain expectation (adapting the `visits` step-budget
   recursion from `mo-296239-c2` over `ℚ`), its identity with the sum of prefix
   probabilities over all simple paths, and verification of the `P_3` example.
2. Fixed starting vertex: for every finite simple graph `G` on `n + 1` vertices
   and every vertex `v`, attaching `D - deg_G(u)` pendant leaves (`pendant1`) or
   pendant 2-edge paths (`pendant2`) to each vertex `u` makes `3 E(pendant1) - 2 E(pendant2)`
   the exact generating polynomial `∑_k c_k(G, v) D^{-k}` of simple path counts from `v`.
   Lagrange interpolation at `D = n + 1, ..., 2n + 1` yields an explicit reduction
   using `2(n + 1)` queries on graphs of at most `(n + 1)(4n + 3)` vertices and
   explicit rational weights of `O(n log n)` bit-length that recovers the exact
   number of Hamiltonian paths starting at `v` (and decides their existence).
3. Uniformly random starting vertex: for every `r`-regular graph `G` (`r ≥ 1`,
   including 3-regular / cubic graphs, where `#HamPath` is #P-complete and `HamPath`
   is NP-complete) on `n + 1` vertices, attaching `m` pendant leaves to every vertex
   yields an explicit reduction using `n + 2` queries on graphs of at most
   `(n + 1)(n + 2)` vertices and explicit rational weights of `O(n log(r + n))`
   bit-length that recovers the exact total number of Hamiltonian paths in `G`
   (and decides their existence).
-/

namespace OMA.S_mo_296239_c3

/-- Expected number of distinct vertices visited in at most `t` additional random
steps starting from vertex `v` when `S` is the set of already-visited vertices.
Adapted over `ℚ` from the step-budget recursion in `mo-296239-c2`. -/
def visits {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → V → ℚ
  | 0, _, _ => 1
  | t + 1, S, v =>
      1 + ∑ u ∈ G.neighborFinset v \ S, (G.degree v : ℚ)⁻¹ * visits G t (insert u S) u

/-- Expected length (number of distinct vertices visited, including `v`) of the
random self-avoiding path in a finite graph `G` starting at `v`. -/
def expectedLength {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  visits G (Fintype.card V) {v} v

/-- Expected length when the starting vertex is chosen uniformly at random. -/
def uniformExpectedLength {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  (Fintype.card V : ℚ)⁻¹ * ∑ v : V, expectedLength G v

/-- The 3-vertex path graph `0 - 1 - 2` from the source example. -/
def path3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

instance : DecidableRel path3.Adj := fun i j => by
  dsimp [path3]; infer_instance

/-- Simple paths of `k` edges (`k + 1` distinct vertices) in `G` starting at `v`. -/
def SimplePathFrom {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) : Type _ :=
  { p : Fin (k + 1) → V //
      Function.Injective p ∧ p 0 = v ∧
      ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ) }

instance {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (k : ℕ) : Fintype (SimplePathFrom G v k) := by
  unfold SimplePathFrom
  infer_instance

/-- Number of simple paths of `k` edges in `G` starting at `v`. -/
def simplePathCount {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (k : ℕ) : ℕ :=
  Fintype.card (SimplePathFrom G v k)

/-- Total number of directed simple paths of `k` edges in `G`. -/
def totalSimplePathCount {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  ∑ v : V, simplePathCount G v k

/-- Number of Hamiltonian paths in `G` (on `n + 1` vertices) starting at `v`. -/
def hamPathCountFrom {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (v : Fin (n + 1)) : ℕ :=
  simplePathCount G v n

/-- Existence of a Hamiltonian path in `G` starting at `v`. -/
def HasHamPathFrom {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) : Prop :=
  Nonempty (SimplePathFrom G v n)

/-- Total number of directed Hamiltonian paths in `G` (on `n + 1` vertices). -/
def hamPathCount {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] : ℕ :=
  totalSimplePathCount G n

/-- Existence of a Hamiltonian path in `G`. -/
def HasHamPath {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : Prop :=
  ∃ v : Fin (n + 1), HasHamPathFrom G v

/-- Vertex set of `pendant1 G D`: original vertices plus `D - G.degree u`
pendant leaves attached to each vertex `u`. -/
abbrev V1 {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (D : ℕ) : Type :=
  Fin (n + 1) ⊕ (Σ u : Fin (n + 1), Fin (D - G.degree u))

/-- Graph obtained from `G` by attaching `D - G.degree u` pendant leaves to each `u`. -/
def pendant1 {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (D : ℕ) :
    SimpleGraph (V1 G D) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl w => G.Adj u w
    | Sum.inl u, Sum.inr ⟨u', _⟩ => u = u'
    | Sum.inr ⟨u', _⟩, Sum.inl u => u' = u
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h => by
    rcases x with u | ⟨u', i⟩ <;> rcases y with w | ⟨w', j⟩
    · exact G.symm.1 _ _ h
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨fun x => by
    rcases x with u | ⟨u', i⟩
    · exact G.loopless.1 u
    · exact id⟩

instance {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (D : ℕ) :
    DecidableRel (pendant1 G D).Adj := fun x y => by
  rcases x with u | ⟨u', i⟩ <;> rcases y with w | ⟨w', j⟩ <;> dsimp [pendant1] <;> infer_instance

/-- Vertex set of `pendant2 G D`: original vertices plus `D - G.degree u`
disjoint 2-edge paths (`false` middle vertex, `true` end leaf) attached to each `u`. -/
abbrev V2 {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (D : ℕ) : Type :=
  Fin (n + 1) ⊕ ((Σ u : Fin (n + 1), Fin (D - G.degree u)) × Bool)

/-- Graph obtained from `G` by attaching `D - G.degree u` paths of length 2 to each `u`. -/
def pendant2 {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (D : ℕ) :
    SimpleGraph (V2 G D) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl w => G.Adj u w
    | Sum.inl u, Sum.inr (p, b) => b = false ∧ u = p.1
    | Sum.inr (p, b), Sum.inl u => b = false ∧ p.1 = u
    | Sum.inr (p, b₁), Sum.inr (q, b₂) => p = q ∧ b₁ ≠ b₂
  symm := ⟨fun x y h => by
    rcases x with u | ⟨p, b₁⟩ <;> rcases y with w | ⟨q, b₂⟩
    · exact G.symm.1 _ _ h
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x => by
    rcases x with u | ⟨p, b⟩
    · exact G.loopless.1 u
    · simp⟩

instance {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (D : ℕ) :
    DecidableRel (pendant2 G D).Adj := fun x y => by
  rcases x with u | ⟨p, b₁⟩ <;> rcases y with w | ⟨q, b₂⟩ <;> dsimp [pendant2] <;> infer_instance

/-- Leading-coefficient Lagrange interpolation weight at node `j` for nodes `x`. -/
def lagrangeLeadWeight {m : ℕ} (x : Fin m → ℚ) (j : Fin m) : ℚ :=
  (∏ i ∈ Finset.univ.erase j, (x j - x i))⁻¹

/-- Explicit interpolation weights for the fixed-start reduction on `n + 1` vertices. -/
def fixedWeight (n : ℕ) (j : Fin (n + 1)) : ℚ :=
  lagrangeLeadWeight (fun i : Fin (n + 1) => (n + 1 + i.1 : ℚ)⁻¹) j

/-- Explicit interpolation weights for the uniform-start reduction on `r`-regular graphs
with `n + 1` vertices. -/
def uniformWeight (r n : ℕ) (j : Fin (n + 2)) : ℚ :=
  lagrangeLeadWeight (fun i : Fin (n + 2) => (r + i.1 : ℚ)⁻¹) j

/-- Explicit leaf-start offset in the uniform-start average of `pendant1 G (r + m)`. -/
def leafCorrection (r m : ℕ) : ℚ :=
  ((m : ℚ) / (m + 1 : ℚ)) * (1 - (r + m : ℚ)⁻¹)

theorem main :
    (∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
      (∀ t, Fintype.card V ≤ t → visits G t {v} v = expectedLength G v) ∧
      expectedLength G v =
        ∑ k ∈ Finset.range (Fintype.card V),
          ∑ p : SimplePathFrom G v k, ∏ i : Fin k, (G.degree (p.1 i.castSucc) : ℚ)⁻¹) ∧
    expectedLength path3 0 = (3 + 2 : ℚ) / 2 ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (v : Fin (n + 1)),
      (∀ D : ℕ, n + 1 ≤ D →
        3 * expectedLength (pendant1 G D) (Sum.inl v) -
          2 * expectedLength (pendant2 G D) (Sum.inl v) =
        ∑ k ∈ Finset.range (n + 1), (simplePathCount G v k : ℚ) * (D : ℚ)⁻¹ ^ k) ∧
      (∀ j : Fin (n + 1),
        Fintype.card (V1 G (n + 1 + j.1)) ≤ (n + 1) * (2 * n + 2) ∧
        Fintype.card (V2 G (n + 1 + j.1)) ≤ (n + 1) * (4 * n + 3) ∧
        (fixedWeight n j).num.natAbs ≤ (2 * n + 1) ^ (2 * n) ∧
        (fixedWeight n j).den ≤ (n + 1) ^ n) ∧
      (hamPathCountFrom G v : ℚ) =
        ∑ j : Fin (n + 1), fixedWeight n j *
          (3 * expectedLength (pendant1 G (n + 1 + j.1)) (Sum.inl v) -
            2 * expectedLength (pendant2 G (n + 1 + j.1)) (Sum.inl v)) ∧
      (HasHamPathFrom G v ↔
        0 < ∑ j : Fin (n + 1), fixedWeight n j *
          (3 * expectedLength (pendant1 G (n + 1 + j.1)) (Sum.inl v) -
            2 * expectedLength (pendant2 G (n + 1 + j.1)) (Sum.inl v)))) ∧
    (∀ (n r : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
      1 ≤ r → (∀ u : Fin (n + 1), G.degree u = r) →
      (∀ m : ℕ,
        (n + 1 : ℚ) * (uniformExpectedLength (pendant1 G (r + m)) - leafCorrection r m) =
        (2 - (r : ℚ) * (r + m : ℚ)⁻¹) *
          ∑ k ∈ Finset.range (n + 1),
            (totalSimplePathCount G k : ℚ) * (r + m : ℚ)⁻¹ ^ k) ∧
      (∀ j : Fin (n + 2),
        Fintype.card (V1 G (r + j.1)) = (n + 1) * (j.1 + 1) ∧
        (uniformWeight r n j).num.natAbs ≤ (r + n + 1) ^ (2 * (n + 1)) ∧
        (uniformWeight r n j).den ≤ (n + 1) ^ (n + 1)) ∧
      (hamPathCount G : ℚ) =
        -(r : ℚ)⁻¹ * ∑ j : Fin (n + 2), uniformWeight r n j *
          ((n + 1 : ℚ) * (uniformExpectedLength (pendant1 G (r + j.1)) - leafCorrection r j.1)) ∧
      (HasHamPath G ↔
        0 < -(r : ℚ)⁻¹ * ∑ j : Fin (n + 2), uniformWeight r n j *
          ((n + 1 : ℚ) * (uniformExpectedLength (pendant1 G (r + j.1)) - leafCorrection r j.1)))) := by
  sorry

end OMA.S_mo_296239_c3

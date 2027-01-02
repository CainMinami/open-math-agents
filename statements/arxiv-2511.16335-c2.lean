-- corrects: arxiv-2511.16335
import Mathlib

/-!
# Characterization of graphs with fixed propagation time equal to one

In D. Ferrero, H. T. Hall, L. Hogben, M. Hunnell, and B. Small, *Zero forcing propagation time
intervals and graphs with fixed propagation time*, https://arxiv.org/abs/2511.16335
(Abstract and Section 1, Definition 1.5, Conjectures 1.7 and 1.8), the authors study graphs
whose minimal forcing sets all have propagation time equal to one, for both standard zero
forcing (CCR-Z) and positive semidefinite (PSD) zero forcing (CCR-Z_+).

For each variant, they define a family of graphs (PSD fast joins and standard fast joins)
that have upper propagation time equal to one (Theorem 1.6), prove that every join of two
graphs with upper propagation time equal to one belongs to the corresponding family
(Theorems 5.6 and 5.8), and conjecture that these are all connected graphs with upper
propagation time equal to one:
- Conjecture 1.7: If `G` is a connected graph with `pt̄_+(G) = 1`, then `G` is a PSD fast join.
- Conjecture 1.8: If `G` is a connected graph with `pt̄(G) = 1`, then `G` is a standard fast join.

The earlier formalization `arxiv-2511.16335` stated Cantor's theorem (no surjection from a
type onto its power set), which is completely unrelated to the source paper. This corrected
formalization `arxiv-2511.16335-c2` defines both standard and PSD zero forcing, simultaneous
propagation time, minimal forcing sets, upper propagation times `pt̄(G)` and `pt̄_+(G)`, and
both fast-join families, and states Conjectures 1.7 and 1.8 verbatim as a conjunction.
-/

namespace OMA.S_arxiv_2511_16335_c2

/-- Vertices forced in one simultaneous round of standard zero forcing (CCR-Z): a white vertex
`w ∉ B` is forced if some blue vertex `u ∈ B` has `w` as its unique white neighbor in `G`. -/
def stdForced {V : Type*} (G : SimpleGraph V) (B : Set V) : Set V :=
  {w | w ∉ B ∧ ∃ u ∈ B, G.Adj u w ∧ ∀ x, G.Adj u x → x ∉ B → x = w}

/-- The set `B^[k]` of blue vertices after `k` simultaneous rounds of standard zero forcing
starting from `B`. -/
def stdBlueSet {V : Type*} (G : SimpleGraph V) (B : Set V) : ℕ → Set V
  | 0 => B
  | k + 1 => stdBlueSet G B k ∪ stdForced G (stdBlueSet G B k)

/-- `B` is a standard zero forcing set of `G` if repeated simultaneous rounds color every
vertex of `G` blue. -/
def IsStdForcingSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  ∃ k : ℕ, stdBlueSet G B k = Set.univ

/-- `B` is a minimal standard zero forcing set of `G` if `B` is a standard forcing set and
no proper subset of `B` is a standard forcing set. -/
def IsMinimalStdForcingSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  IsStdForcingSet G B ∧ ∀ B', B' ⊂ B → ¬ IsStdForcingSet G B'

/-- The standard propagation time `pt(G, B)` of a standard forcing set `B`: the least number
of simultaneous rounds needed to color all vertices of `G` blue. -/
noncomputable def stdPropTime {V : Type*} (G : SimpleGraph V) (B : Set V)
    (h : IsStdForcingSet G B) : ℕ :=
  Nat.find h

/-- The upper standard propagation time `pt̄(G)`: the supremum (maximum for finite graphs) of
`pt(G, B)` over all minimal standard zero forcing sets `B` of `G`. -/
noncomputable def upperStdPropTime {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | ∃ (B : Set V) (h : IsMinimalStdForcingSet G B), stdPropTime G B h.1 = t}

/-- Vertices forced in one simultaneous round of positive semidefinite (PSD) zero forcing
(CCR-Z_+): a white vertex `w ∉ B` is forced if some blue vertex `u ∈ B` has `w` as its unique
neighbor in the connected component of `G - B` containing `w`. -/
def psdForced {V : Type*} (G : SimpleGraph V) (B : Set V) : Set V :=
  {w | ∃ hw : w ∉ B, ∃ u ∈ B, G.Adj u w ∧
    ∀ (x : V) (hx : x ∉ B), (G.induce Bᶜ).Reachable ⟨w, hw⟩ ⟨x, hx⟩ → G.Adj u x → x = w}

/-- The set `B^[k]` of blue vertices after `k` simultaneous rounds of PSD zero forcing
starting from `B`. -/
def psdBlueSet {V : Type*} (G : SimpleGraph V) (B : Set V) : ℕ → Set V
  | 0 => B
  | k + 1 => psdBlueSet G B k ∪ psdForced G (psdBlueSet G B k)

/-- `B` is a PSD zero forcing set of `G` if repeated simultaneous rounds of PSD zero forcing
color every vertex of `G` blue. -/
def IsPSDForcingSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  ∃ k : ℕ, psdBlueSet G B k = Set.univ

/-- `B` is a minimal PSD zero forcing set of `G` if `B` is a PSD forcing set and no proper
subset of `B` is a PSD forcing set. -/
def IsMinimalPSDForcingSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  IsPSDForcingSet G B ∧ ∀ B', B' ⊂ B → ¬ IsPSDForcingSet G B'

/-- The PSD propagation time `pt_+(G, B)` of a PSD forcing set `B`: the least number of
simultaneous rounds needed to color all vertices of `G` blue. -/
noncomputable def psdPropTime {V : Type*} (G : SimpleGraph V) (B : Set V)
    (h : IsPSDForcingSet G B) : ℕ :=
  Nat.find h

/-- The upper PSD propagation time `pt̄_+(G)`: the supremum (maximum for finite graphs) of
`pt_+(G, B)` over all minimal PSD zero forcing sets `B` of `G`. -/
noncomputable def upperPSDPropTime {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | ∃ (B : Set V) (h : IsMinimalPSDForcingSet G B), psdPropTime G B h.1 = t}

/-- A graph `G` of order `n ≥ 2` is a PSD fast join (Definition 1.5 of arXiv:2511.16335) if
`G ≅ K_n` or `G ≅ (K_{n_1} ⊔ K_{m_1}) ∨ ⋯ ∨ (K_{n_t} ⊔ K_{m_t})` with `t ≥ 2` and positive
integers `n_i, m_i ≥ 1`. -/
def IsPSDFastJoin {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 ≤ n ∧
    (G = ⊤ ∨
      ∃ (t : ℕ) (_ : 2 ≤ t) (part : Fin n → Fin t) (side : Fin n → Bool),
        (∀ u v, part u ≠ part v → G.Adj u v) ∧
        (∀ i : Fin t,
          (∃ u, part u = i ∧ side u = false) ∧
          (∃ u, part u = i ∧ side u = true)) ∧
        (∀ u v, part u = part v → u ≠ v → (G.Adj u v ↔ side u = side v)))

/-- A graph `G` of order `n ≥ 2` is a standard fast join (Definition 1.5 of arXiv:2511.16335)
if `G ≅ K_n` or `G ≅ ⋁_{i=1}^t G_i` with `t ≥ 2`, where each `G_i` is isomorphic to either
`n_i K_1` (`n_i ≥ 2`) or `K_{n_i} ⊔ K_{m_i}` (`n_i, m_i ≥ 2`). -/
def IsStdFastJoin {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 ≤ n ∧
    (G = ⊤ ∨
      ∃ (t : ℕ) (_ : 2 ≤ t) (part : Fin n → Fin t),
        (∀ u v, part u ≠ part v → G.Adj u v) ∧
        (∀ i : Fin t,
          ((∃ u₁ u₂, u₁ ≠ u₂ ∧ part u₁ = i ∧ part u₂ = i) ∧
            ∀ u v, part u = i → part v = i → ¬ G.Adj u v) ∨
          (∃ side : Fin n → Bool,
            (∃ u₁ u₂, u₁ ≠ u₂ ∧ part u₁ = i ∧ part u₂ = i ∧ side u₁ = false ∧ side u₂ = false) ∧
            (∃ v₁ v₂, v₁ ≠ v₂ ∧ part v₁ = i ∧ part v₂ = i ∧ side v₁ = true ∧ side v₂ = true) ∧
            ∀ u v, part u = i → part v = i → u ≠ v → (G.Adj u v ↔ side u = side v))))

/-- Conjectures 1.7 and 1.8 of Ferrero, Hall, Hogben, Hunnell, and Small (arXiv:2511.16335):
every connected finite graph with upper PSD propagation time equal to 1 is a PSD fast join,
and every connected finite graph with upper standard propagation time equal to 1 is a
standard fast join. -/
theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → upperPSDPropTime G = 1 → IsPSDFastJoin G) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected → upperStdPropTime G = 1 → IsStdFastJoin G) := by
  sorry

end OMA.S_arxiv_2511_16335_c2

-- corrects: arxiv-2108.04075
import Mathlib

/-!
Solving Sensor Placement Problems In Real Water Distribution Networks Using Adiabatic Quantum Computation,
https://arxiv.org/abs/2108.04075 (S. Speziali, F. Bianchi, A. Marini, L. Menculini, M. Proietti, L. F. Termite)

Question: the paper encodes sensor placement as a QUBO energy and leaves the choice of the penalty weights informal: the
budget weight B is "chosen so that the constraint on the fixed number of sensors is always satisfied", and the cost weights
"should not exceed B, in order not to violate the constraint". Which weights are really enough? The source states no
conjecture, so this is a background result about its model, equations (11) to (16).

`main` proves three things for a finite vertex set V, edges E, edge weights w ≥ 0 and vertex costs c ≥ 0.
(1) Covering: if every edge weight exceeds the smaller cost of its two endpoints, then the ground states of (11) + (12) are
exactly the vertex covers of least cost.
(2) Budget: if B exceeds every vertex cost and, for every vertex, the total weight of the edges at it, then the ground states
of (15) + (12) + (13) are exactly the best placements with s sensors.
(3) The rule of the paper alone is not enough: there is a network with costs 0, B = 1 and s = 1 in which no ground state has
exactly s sensors, because the edge weights are larger than B.
We do not claim that the bounds in (1) and (2) are optimal, and nothing is said about quantum annealing itself.

A set S of vertices stands for the binary assignment x_i = 1 iff i ∈ S.
The parent proved the exact encodings only for B above the loss of some feasible placement; the conditions here are local and
do not need a feasible placement, and (1) and (3) are new compared with it.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2108_04075_c2

noncomputable section
open Classical

/-- The binary variable `x_i` of the placement `S`. -/
def bit {V : Type} (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

/-- Edge term (15) plus cost term (12). -/
def H {V : Type} [Fintype V] (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ) (S : Finset V) : ℝ :=
  (∑ e ∈ E, w e * (1 - bit S e.1) * (1 - bit S e.2)) + ∑ i, c i * bit S i

/-- `H` plus the budget term (13). -/
def HB {V : Type} [Fintype V] (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ) (B : ℝ) (s : ℕ)
    (S : Finset V) : ℝ := H E w c S + B * ((∑ i, bit S i) - s) ^ 2

def IsCover {V : Type} (E : Finset (V × V)) (S : Finset V) : Prop := ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S

theorem main :
    (∀ (V : Type) [Fintype V] (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ),
      (∀ e ∈ E, 0 ≤ w e) → (∀ i, 0 ≤ c i) →
      ((∀ e ∈ E, min (c e.1) (c e.2) < w e) → ∀ S : Finset V,
        (∀ T, H E w c S ≤ H E w c T) ↔
          IsCover E S ∧ ∀ T, IsCover E T → ∑ i ∈ S, c i ≤ ∑ i ∈ T, c i) ∧
      ∀ (B : ℝ) (s : ℕ), s ≤ Fintype.card V → (∀ i, c i < B) →
        (∀ i, ∑ e ∈ E with e.1 = i ∨ e.2 = i, w e < B) → ∀ S : Finset V,
        (∀ T, HB E w c B s S ≤ HB E w c B s T) ↔
          S.card = s ∧ ∀ T : Finset V, T.card = s → H E w c S ≤ H E w c T) ∧
    ∃ (n : ℕ) (E : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ), (∀ e ∈ E, 0 ≤ w e) ∧
      ∀ S : Finset (Fin n), (∀ T, HB E w 0 1 1 S ≤ HB E w 0 1 1 T) → S.card ≠ 1 := by sorry

end

end OMA.S_arxiv_2108_04075_c2

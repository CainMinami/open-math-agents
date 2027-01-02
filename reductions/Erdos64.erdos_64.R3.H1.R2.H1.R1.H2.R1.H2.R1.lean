import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1

/-!
Cap-split reduction of `Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1.H2`
(non-cubic, minDegree >= 3, 9 <= |V|, C4-free, C8-free, 2-connected, odd-cycle-covered,
mixed-triangle):

Splits on `Fintype.card V ≤ 11` vs `11 < Fintype.card V`:
- `H1` (`9 ≤ |V| ≤ 11`): vacuous (proved in `...R1.H1.lean` via an elementary Moore-layer
  analysis around a vertex `v0` of degree `≥ 4`, yielding an explicit `C_4` or `C_8`
  contradiction for all `|V| ∈ {9, 10, 11}`).
- `H2` (`11 < |V|`): open unbounded non-cubic tail.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    9 ≤ Fintype.card V →
    Fintype.card V ≤ 11 →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ v, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∃ a b t, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
    (∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b)) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    11 < Fintype.card V →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ v, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∃ a b t, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
    (∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b)) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ h9 hmin hhi hbound hcut hcov hcn hc8 hext htri hnotri
  by_cases hle : Fintype.card V ≤ 11
  · exact h1 V G h9 hle hmin hhi hbound hcut hcov hcn hc8 hext htri hnotri
  · exact h2 V G (by omega) hmin hhi hbound hcut hcov hcn hc8 hext htri hnotri

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H2_R1

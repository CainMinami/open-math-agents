import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-
Split `Erdos64.erdos_64.R2.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1` (`29 ≤ n ≤ 75`) at `n ≤ 44` vs `45 ≤ n`.
Rooting the 3-hop BFS tree at a vertex `r` of degree `d ≥ 4` (whose neighbors all have degree 3 by
independence of vertices of degree ≥ 4) gives disjoint shells `{r}` (1), `N1` (`d`), `N2` (`2d`),
and `N3` (`≥ 4d`). By no-C3/C4/C5/C6/C8, every vertex in `N3` has at most 1 neighbor inside `N3`,
hence at least 1 neighbor in `N4 = univ \ Base`, and no two vertices in `N3` share a neighbor in `N4`.
Thus `n ≥ 1 + 3d + 2|N3| ≥ 1 + 11d ≥ 45`, making `H1` (`n ≤ 44`) vacuous.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset Function
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 44 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    29 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 45 ≤ n → n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ x : Fin n, 2 + ∑ u ∈ G.neighborFinset x, G.degree u ≤ n) →
    (∀ x : Fin n, 3 * G.degree x + 2 ≤ n) →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ C : (G.induce {x : Fin n | G.degree x = 3}).ConnectedComponent, 4 ≤ C.supp.ncard) →
    8 * n ≤ 11 * (univ.filter (fun x => G.degree x = 3)).card →
    11 * (univ.filter (fun x => 4 ≤ G.degree x)).card ≤ 3 * n →
    29 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn G _ hconn hmin hdeg4 hind hdeg3 htri hno4 hno5 hno6 hno8 hfar hsum h3d hcut hcomp h8 h11 h29
  by_cases hle : n ≤ 44
  · exact h1 n hle G hconn hmin hdeg4 hind hdeg3 htri hno4 hno5 hno6 hno8 hfar hsum h3d hcut hcomp h8 h11 h29
  · exact h2 n (by omega) hn G hconn hmin hdeg4 hind hdeg3 htri hno4 hno5 hno6 hno8 hfar hsum h3d hcut hcomp h8 h11 h29

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

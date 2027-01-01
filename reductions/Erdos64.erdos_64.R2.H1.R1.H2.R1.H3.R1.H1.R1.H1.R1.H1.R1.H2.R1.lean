import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-
Split `Erdos64.erdos_64.R2.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2` (`45 ≤ n ≤ 75`) into:
- `H1`: some vertex has degree ≥ 7 (vacuous via the 3-hop + N4 shell count `n ≥ 1 + 11d ≥ 78 > 75`);
- `H2`: every vertex has degree ≤ 6 (residual).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset Function
open scoped Classical

def H1 : Prop :=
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
    (∃ v, 7 ≤ G.degree v) →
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
    (∀ v, G.degree v ≤ 6) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn45 hn75 G _ hconn hmin hdeg4 hind hdeg3 htri hno4 hno5 hno6 hno8 hfar hsum h3d hcut hcomp h8 h11 h29
  by_cases h7 : ∃ v, 7 ≤ G.degree v
  · exact h1 n hn45 hn75 G hconn hmin hdeg4 hind hdeg3 htri hno4 hno5 hno6 hno8 hfar hsum h3d hcut hcomp h8 h11 h29 h7
  · exact h2 n hn45 hn75 G hconn hmin hdeg4 hind hdeg3 htri hno4 hno5 hno6 hno8 hfar hsum h3d hcut hcomp h8 h11 h29
      (fun v => by by_contra h; exact h7 ⟨v, by omega⟩)

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

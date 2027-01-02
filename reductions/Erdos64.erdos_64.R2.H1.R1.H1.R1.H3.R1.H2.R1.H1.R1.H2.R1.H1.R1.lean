import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-
4-way bipartiteness and even-cycle split of the girth-7 cubic high-band leaf
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1` (`150 < n ≤ 300`):
- `H1`: bipartite ∧ `¬ C₁₀ ⊑ G` (closed directly via bipartite spectral trace + integer rounding: `302 ≤ n > 300`)
- `H2`: bipartite ∧ `C₁₀ ⊑ G` ∧ `¬ C₁₂ ⊑ G` (closed directly via bipartite spectral trace + integer rounding: `326 ≤ n > 300`)
- `H3`: bipartite ∧ `C₁₀ ⊑ G` ∧ `C₁₂ ⊑ G` ∧ `¬ C₁₄ ⊑ G` (closed directly via bipartite spectral trace + integer rounding: `338 ≤ n > 300`)
- `H4`: residual (`¬ bipartite ∨ (C₁₀ ⊑ G ∧ C₁₂ ⊑ G ∧ C₁₄ ⊑ G)`)
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    ¬ cycleGraph 10 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    25 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    cycleGraph 10 ⊑ G →
    ¬ cycleGraph 12 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    25 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    ¬ cycleGraph 14 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    25 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ((¬ ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) ∨
      (cycleGraph 10 ⊑ G ∧ cycleGraph 12 ⊑ G ∧ cycleGraph 14 ⊑ G)) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    25 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 hH4 n hn150 hn300 hn300' G _ hconn hdeg hno3 hno4 hno5 hno6 hno8 hfar heven hn25
  by_cases hbip : ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v
  · by_cases h10 : cycleGraph 10 ⊑ G
    · by_cases h12 : cycleGraph 12 ⊑ G
      · by_cases h14 : cycleGraph 14 ⊑ G
        · exact hH4 n hn150 hn300 hn300' G hconn hdeg hno3 hno4 hno5 hno6 hno8
            (Or.inr ⟨h10, h12, h14⟩) hfar heven hn25
        · exact hH3 n hn150 hn300 hn300' G hconn hdeg hno3 hno4 hno5 hno6 hno8
            hbip h10 h12 h14 hfar heven hn25
      · exact hH2 n hn150 hn300 hn300' G hconn hdeg hno3 hno4 hno5 hno6 hno8
          hbip h10 h12 hfar heven hn25
    · exact hH1 n hn150 hn300 hn300' G hconn hdeg hno3 hno4 hno5 hno6 hno8
        hbip h10 hfar heven hn25
  · exact hH4 n hn150 hn300 hn300' G hconn hdeg hno3 hno4 hno5 hno6 hno8
      (Or.inl hbip) hfar heven hn25

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

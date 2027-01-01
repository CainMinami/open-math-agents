import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-
3-way cycle-presence split of the girth-9 high C₁₀ leaf
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1` (`75 < n ≤ 150`):
- `H1`: `¬ C₁₂ ⊑ G` (closed directly via spectral trace + integer rounding: `163 ≤ n > 150`)
- `H2`: `C₁₂ ⊑ G ∧ ¬ C₁₄ ⊑ G` (closed directly via spectral trace + integer rounding: `169 ≤ n > 150`)
- `H3`: `C₁₂ ⊑ G ∧ C₁₄ ⊑ G` (residual case with `C₉, C₁₀, C₁₂, C₁₄` all present)
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    cycleGraph 9 ⊑ G →
    cycleGraph 10 ⊑ G →
    ¬ cycleGraph 12 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    cycleGraph 9 ⊑ G →
    cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    ¬ cycleGraph 14 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 7 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    cycleGraph 9 ⊑ G →
    cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    cycleGraph 14 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3 n hn75 hn150 G _ hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 h9 h10 hfar heven
  by_cases h12 : cycleGraph 12 ⊑ G
  · by_cases h14 : cycleGraph 14 ⊑ G
    · exact hH3 n hn75 hn150 G hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 h9 h10 h12 h14 hfar heven
    · exact hH2 n hn75 hn150 G hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 h9 h10 h12 h14 hfar heven
  · exact hH1 n hn75 hn150 G hconn hdeg hno3 hno4 hno5 hno6 hno7 hno8 h9 h10 h12 hfar heven

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

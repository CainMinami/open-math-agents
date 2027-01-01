import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-
Split `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2`
(`n ≤ 75`, induced cubic `G[S]`, `36 ≤ S.card`, no `C3, C4, C5, C6, C8` inside `S`)
on whether a 7-cycle lies inside `S`.
`H1`: no copy of `C7` is contained in `S`.
`H2`: some copy of `C7` is contained in `S`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    36 ≤ S.card →
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    (∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    36 ≤ S.card →
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    (∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn G _ S h36 hne hdeg htri hno4 hno568 h3ec
  by_cases h7 : ∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S
  · exact h2 n hn G S h36 hne hdeg htri hno4 hno568 h3ec h7
  · push Not at h7
    exact h1 n hn G S h36 hne hdeg htri hno4 hno568 h3ec h7

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

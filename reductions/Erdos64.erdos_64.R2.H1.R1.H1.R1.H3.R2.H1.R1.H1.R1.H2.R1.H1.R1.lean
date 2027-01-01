import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1

/-
Split `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H2.R1.H1` (`150 < n ≤ 300`)
at `S.card ≤ 35` vs `36 ≤ S.card`.
The hypotheses on `S` are the same cubic, C3/C4/C5/C6/C8-free, 3-edge-connected ones as in
the `75 < n ≤ 150` case, so `|S| ≤ 35` is again vacuous.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    S.card ≤ 35 →
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    36 ≤ S.card →
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi hhi2 G _ S hne hdeg htri hno4 hno568 h3ec
  by_cases hle : S.card ≤ 35
  · exact h1 n hlo hhi hhi2 G S hle hne hdeg htri hno4 hno568 h3ec
  · exact h2 n hlo hhi hhi2 G S (by omega) hne hdeg htri hno4 hno568 h3ec

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1

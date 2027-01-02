import OMAReductions.R_Erdos85_erdos_85_R1_H1_R2

-- Reduction Erdos85.erdos_85.R1.H1.R2.H3.R1 of step Erdos85.erdos_85.R1.H1.R2.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos85_erdos_85_R1_H1_R2_H3_R1

open SimpleGraph Finset OMA.R_Erdos85_erdos_85_R1
open scoped Classical
open OMA.R_Erdos85_erdos_85_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (D : ℕ), D % 2 = 0 ∧ ∀ d ≥ D, ∀ i : ℕ,
    (d^2 < i+1 ∨ d^2 = i+1 ∧ Odd d) →
    (∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ j ≤ i+d+3, Erdos85.f j ≤ d+1) →
    (∀ q, IsPrimePow q → d < q →
      if q%2 = 0 then
        i+1 < (d-1)*(q+1) ∨ (i+1 = (d-1)*(q+1)+1 ∧ d+2 < q)
      else i+1 < d*q+(d+1)/2) →
    (IsPrimePow d → i+1 ≠ d^2+d ∧ (Even d → d^2+d < i+1)) →
    ∃ H : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ H ∧
      let S := univ.filter fun x => H.degree x < d
      max d S.card * (d-1) ≤ (S.biUnion fun x => H.neighborFinset x).card

/-- Second half. -/
def H2 : Prop :=
  ∃ (D : ℕ), D % 2 ≠ 0 ∧ ∀ d ≥ D, ∀ i : ℕ,
    (d^2 < i+1 ∨ d^2 = i+1 ∧ Odd d) →
    (∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ j ≤ i+d+3, Erdos85.f j ≤ d+1) →
    (∀ q, IsPrimePow q → d < q →
      if q%2 = 0 then
        i+1 < (d-1)*(q+1) ∨ (i+1 = (d-1)*(q+1)+1 ∧ d+2 < q)
      else i+1 < d*q+(d+1)/2) →
    (IsPrimePow d → i+1 ≠ d^2+d ∧ (Even d → d^2+d < i+1)) →
    ∃ H : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ H ∧
      let S := univ.filter fun x => H.degree x < d
      max d S.card * (d-1) ≤ (S.biUnion fun x => H.neighborFinset x).card

theorem main : H1 → H2 →
    OMA.R_Erdos85_erdos_85_R1_H1_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨D, _hc, hrest⟩
  exact ⟨D, hrest⟩

end OMA.R_Erdos85_erdos_85_R1_H1_R2_H3_R1

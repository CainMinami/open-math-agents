import OMAStatements.S_arxiv_2312_17054_c2

-- Reduction arxiv-2312.17054-c2.R1 of Some unimodal sequences of Kronecker coefficients
-- Credit: @adavidzh

namespace OMA.R_arxiv_2312_17054_c2_R1
open OMA.S_arxiv_2312_17054_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (d k m : ℕ) (parts : Fin d → List ℕ) (hd : 3 ≤ d), d % 2 = 0 → Odd d → Even k → m ≤ k ^ d / 2 →
      (∀ i, (parts i).sum = m ∧ (parts i).Pairwise (· ≥ ·) ∧
        ∀ r ∈ parts i, 0 < r ∧ r ≤ k) →
      let a := Finset.univ.sup fun i => (parts i).length
      let b := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (show Nonempty (Fin d) from
        ⟨⟨0, by omega⟩⟩)) fun i => (parts i).count k
      UnimodalOn (shiftedCoefficient k d parts) (-(b : ℤ)) ((k ^ (d - 1) : ℕ) - (a : ℤ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (d k m : ℕ) (parts : Fin d → List ℕ) (hd : 3 ≤ d), d % 2 ≠ 0 → Odd d → Even k → m ≤ k ^ d / 2 →
      (∀ i, (parts i).sum = m ∧ (parts i).Pairwise (· ≥ ·) ∧
        ∀ r ∈ parts i, 0 < r ∧ r ≤ k) →
      let a := Finset.univ.sup fun i => (parts i).length
      let b := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (show Nonempty (Fin d) from
        ⟨⟨0, by omega⟩⟩)) fun i => (parts i).count k
      UnimodalOn (shiftedCoefficient k d parts) (-(b : ℤ)) ((k ^ (d - 1) : ℕ) - (a : ℤ))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2312_17054_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d k m parts hd
  by_cases hc : d % 2 = 0
  · exact @h1 d k m parts hd hc
  · exact @h2 d k m parts hd hc

end OMA.R_arxiv_2312_17054_c2_R1

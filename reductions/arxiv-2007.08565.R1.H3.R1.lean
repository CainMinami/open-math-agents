import OMAReductions.R_arxiv_2007_08565_R1

namespace OMA.R_arxiv_2007_08565_R1_H3_R1

open Polynomial OMA.S_arxiv_2007_08565

/-- Log-concavity of the parallel composition of two minimal reduced composite networks
(`Network.parallel .edge .edge` in parallel with `Network.parallel .edge .edge`). -/
def H1 : Prop :=
  let lc : ℕ[X] → Prop := fun p => ∀ i : ℕ, 0 < i → i < p.natDegree →
    p.coeff (i - 1) * p.coeff (i + 1) ≤ p.coeff i ^ 2
  let u := ratioCounts (.parallel .edge .edge)
  let v := ratioCounts (.parallel .edge .edge)
  lc (u.pole * finiteRatioCount v + finiteRatioCount u * v.pole +
    (X + 1) * (u.zeroRatio * v.nonzeroRatio + u.nonzeroRatio * v.zeroRatio +
      X * u.nonzeroRatio * v.nonzeroRatio))

/-- Parallel composition log-concavity when at least one reduced composite branch strictly
exceeds `Network.parallel .edge .edge`. -/
def H2 : Prop :=
  let core : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun a b A B => A ∧ B ∧ (a ≠ .edge ∨ b ≠ .edge)) (fun _ _ A B => A ∧ B)
  let lc : ℕ[X] → Prop := fun p => ∀ i : ℕ, 0 < i → i < p.natDegree →
    p.coeff (i - 1) * p.coeff (i + 1) ≤ p.coeff i ^ 2
  ∀ a b : Network, core a → core b → a ≠ .edge → b ≠ .edge →
    (a ≠ .parallel .edge .edge ∨ b ≠ .parallel .edge .edge) →
    lc (complementPolynomial a) → lc (complementPolynomial b) →
    let u := ratioCounts a
    let v := ratioCounts b
    lc (u.pole * finiteRatioCount v + finiteRatioCount u * v.pole +
      (X + 1) * (u.zeroRatio * v.nonzeroRatio + u.nonzeroRatio * v.zeroRatio +
        X * u.nonzeroRatio * v.nonzeroRatio))

theorem main : H1 → H2 → OMA.R_arxiv_2007_08565_R1.H3 := by
  classical
  intro h1 h2 a b ha hb hae hbe hlca hlcb
  by_cases hmin : a = .parallel .edge .edge ∧ b = .parallel .edge .edge
  · rcases hmin with ⟨rfl, rfl⟩
    exact h1
  · have hor : a ≠ .parallel .edge .edge ∨ b ≠ .parallel .edge .edge := by tauto
    exact h2 a b ha hb hae hbe hor hlca hlcb

end OMA.R_arxiv_2007_08565_R1_H3_R1

import OMAReductions.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1

namespace OMA.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a276511

/-- Primality descends through any number of iterations. -/
def H1 : Prop :=
  ∀ i j : ℕ, i ≤ j → (catalanMersenne j).Prime → (catalanMersenne i).Prime

/-- Every exponent after the initial 2 is large enough for the two-way test. -/
def H2 : Prop :=
  ∀ i : ℕ, 1 ≤ i →
    ((catalanMersenne (i + 1)).Prime ↔ LucasLehmerTest (catalanMersenne i))

/-- One fixed implication between residues suffices for the entire interval. -/
def H3 : Prop :=
  LucasLehmerTest (catalanMersenne 150) → LucasLehmerTest (catalanMersenne 300)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro down test bridge k lo hi _ pk
  have start := down 151 k lo pk
  have last := (test 300 (by decide)).mpr (bridge ((test 150 (by decide)).mp start))
  rw [← catalanMersenne.eq_2]
  exact down (k + 1) 301 (Nat.succ_le_succ hi) last

end OMA.R_oeis_a276511_R1_H3_R1_H1_R1_H2_R1_H1_R1

import OMAReductions.R_oeis_a220848_R1_H1_R1_H2_R1

/-!
Each pair (m, q) has at most one candidate n.
H1 (proved): since 1 ≤ minFac n ≤ n, the value n^2+n+minFac n+1 lies in (n^2, (n+1)^2],
so n is recovered from it as Nat.sqrt of the value minus one.
H2 (open core): the parent H2 with n replaced by that candidate, so only m and q are
quantified. H2 follows from the parent H2 and is still open: it asks whether the one
candidate determined by m can hit the equation exactly.
-/

namespace OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a220848

def H1 : Prop :=
  ∀ n x : ℕ, 2 ≤ n → x = n^2+n+n.minFac+1 → n = Nat.sqrt (x - 1)

def H2 : Prop :=
  ∀ m q : ℕ, 24 < m → Odd m → m.divisors.card=6 →
    m.minFac < q → q ∣ m → (∀ v : ℕ, v ∣ m → m.minFac < v → q ≤ v) →
    let n := Nat.sqrt ((1 + m.minFac + m.minFac*q + m.minFac*m + m^2 + m^3) - 1)
    m < n → Odd n → m.Coprime n → n.divisors.card=4 → m^6 < n^4 → n^4 < (m+1)^6 →
    1 + m.minFac + m.minFac*q + m.minFac*m + m^2 + m^3 ≠ n^2+n+n.minFac+1

theorem main : H1 → H2 → OMA.R_oeis_a220848_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m n q hm hmn hmo hno hco hτm hτn lo hi hq hqm hqv heq
  have hn : n = Nat.sqrt ((1 + m.minFac + m.minFac*q + m.minFac*m + m^2 + m^3) - 1) :=
    h1 n _ (by omega) heq
  have h := h2 m q hm hmo hτm hq hqm hqv
  dsimp only at h
  rw [← hn] at h
  exact h hmn hno hco hτn lo hi heq

end OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H2_R1

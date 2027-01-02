import OMAReductions.R_oeis_a220848_R1_H1_R1_H2_R1

/-!
Each m has at most one candidate n.
H1 (proved): since 1 ≤ minFac n ≤ n, the value n^2+n+minFac n+1 lies in (n^2, (n+1)^2],
so n is recovered from it as Nat.sqrt of the value minus one.
H2 (open core): the parent H3 with n replaced by that candidate, so only m is quantified.
H2 follows from the parent H3 and is still open: it asks whether the one candidate
determined by a m can hit exactly. A direct search found no near-hit for m < 200000.
-/

namespace OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H3_R1
open OMA.S_oeis_a220848

def H1 : Prop :=
  ∀ n x : ℕ, 2 ≤ n → x = n^2+n+n.minFac+1 → n = Nat.sqrt (x - 1)

def H2 : Prop :=
  ∀ m : ℕ, 24 < m → 9 ≤ m.divisors.card →
    let n := Nat.sqrt (a m - 1)
    m < n → n.divisors.card = 4 →
    m^m.divisors.card < n^4 → n^4 < (m+1)^m.divisors.card →
    a m ≠ n^2+n+n.minFac+1

theorem main : H1 → H2 → OMA.R_oeis_a220848_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 m n hm hmn hτ hn4 lo hi heq
  have hn : n = Nat.sqrt (a m - 1) := h1 n (a m) (by omega) heq
  have h := h2 m hm hτ
  dsimp only at h
  rw [← hn] at h
  exact h hmn hn4 lo hi heq

end OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H3_R1

import OMAReductions.R_oeis_a154290_R1

/-!
Fibonacci and Lucas shifts for Sun's conjecture. First remove runs
of short shifts, then build a periodic sieve for the remaining offsets.
Each allowed residue pair gives a whole lattice of translates surviving
the primes through 11, provided that the shift leaves a positive difference.
-/

namespace OMA.R_oeis_a154290_R1_H2_R1

open OMA.S_oeis_a154290

/-- All these offsets have admissible representations. -/
def H1 : Prop := ∀ d : ℕ, (2 ≤ d ∧ d ≤ 25 ∧ d ≠ 18) → ∃ s t : ℕ, 2 ≤ s ∧
    Nat.fib s + L t = d ∧ (Odd (Nat.fib s) ∨ Odd (L t))

/-- Lift a tile by independent multiples of 240. The second assertion
ensures that every n has at least one allowed tile. -/
def H2 : Prop :=
    (∀ n s t i j : ℕ, ((Odd (Nat.fib s) ∨ Odd (L t)) ∧ (n + 2310 - (Nat.fib s + L t) % 2310).Coprime 2310) → Nat.fib (s+240*i) + L (t+240*j) ≤ n →
      (Odd (Nat.fib (s+240*i)) ∨ Odd (L (t+240*j))) ∧
      (n - (Nat.fib (s+240*i) + L (t+240*j))).Coprime 2310) ∧
    (∀ n : ℕ, ∃ s t : ℕ, s < 240 ∧ t < 240 ∧ 2 ≤ s ∧
      Nat.fib s + L t ≤ 17 ∧ ((Odd (Nat.fib s) ∨ Odd (L t)) ∧ (n + 2310 - (Nat.fib s + L t) % 2310).Coprime 2310))

/-- Remaining covering problem. A short prime gap has already been ruled out.
Only prime divisors starting at 13 can cover an eligible cell. -/
def H3 : Prop := ∀ n : ℕ, 200 < n → (∀ d : ℕ, (2 ≤ d ∧ d ≤ 25 ∧ d ≠ 18) → ¬ (n-d).Prime) →
    (∃ s t : ℕ, s < 240 ∧ t < 240 ∧ 2 ≤ s ∧ Nat.fib s + L t ≤ 17 ∧ ((Odd (Nat.fib s) ∨ Odd (L t)) ∧ (n + 2310 - (Nat.fib s + L t) % 2310).Coprime 2310)) →
    ∃ s t i j : ℕ, s < 240 ∧ t < 240 ∧ 2 ≤ s+240*i ∧ ((Odd (Nat.fib s) ∨ Odd (L t)) ∧ (n + 2310 - (Nat.fib s + L t) % 2310).Coprime 2310) ∧
      let d := Nat.fib (s+240*i) + L (t+240*j)
      17 < d ∧ d + 13 ≤ n ∧
      ∀ q : ℕ, q.Prime → 13 ≤ q → q^2 ≤ n-d → ¬q ∣ n-d

lemma hit {s t n : ℕ} (hs : 2 ≤ s) (hb : Nat.fib s + L t + 3 ≤ n)
    (hp : (n - (Nat.fib s + L t)).Prime) (ho : Odd (Nat.fib s) ∨ Odd (L t)) :
    0 < a n := by
  unfold a
  rw [Set.ncard_pos (OMA.R_oeis_a154290_R1.finite_triples n)]
  exact ⟨(n - (Nat.fib s + L t),s,t), hp, hp.odd_of_ne_two (by omega),hs,by dsimp only; omega,ho⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a154290_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  by_cases he : ∃ d, (2 ≤ d ∧ d ≤ 25 ∧ d ≠ 18) ∧ (n-d).Prime
  · obtain ⟨d,hd,hp⟩ := he
    obtain ⟨s,t,hs,rfl,ho⟩ := h₁ d hd
    exact hit hs (by omega) hp ho
  push Not at he
  obtain ⟨s,t,i,j,_,_,hs,ht,h⟩ := h₃ n hn he (h₂.2 n)
  dsimp only at h
  obtain ⟨_,hb,hr⟩ := h
  obtain ⟨ho,hc⟩ := h₂.1 n s t i j ht (by omega)
  refine hit hs (by omega) ?_ ho
  let x := n - (Nat.fib (s+240*i) + L (t+240*j))
  change x.Prime
  have hx : 13 ≤ x := by unfold x; omega
  by_contra hnp
  have hq := Nat.minFac_prime (show x ≠ 1 by omega)
  have h13 : 13 ≤ x.minFac := by
    by_contra! h
    have dvd : x.minFac ∣ 2310 := by
      have aux : ∀ p < 13, Nat.Prime p → p ∣ 2310 := by decide
      exact aux _ h hq
    have ht := Nat.dvd_gcd (Nat.minFac_dvd x) dvd
    change x.Coprime 2310 at hc
    rw [hc.gcd_eq_one] at ht
    exact hq.not_dvd_one ht
  exact hr x.minFac hq h13 (Nat.minFac_sq_le_self (by omega) hnp) (Nat.minFac_dvd x)

end OMA.R_oeis_a154290_R1_H2_R1

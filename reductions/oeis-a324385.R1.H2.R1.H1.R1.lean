import OMAReductions.R_oeis_a324385_R1_H2_R1
import Mathlib

/-!
Exchanging two prime exponents shows that they decrease weakly along
the primes. If 19 is missing, the exponent bounds from the preceding
reduction and this order leave only 116 products. For each one a
Lucas certificate gives a prime at distance less than 361. The
remaining inputs are multiples of the primorial through 19.
-/

namespace OMA.R_oeis_a324385_R1_H2_R1_H1_R1

open OMA.S_oeis_a324385

def H1 : Prop := ∀ m : ℕ, IsHCN m → ∀ a b : ℕ, a.Prime → b.Prime → a < b → m.factorization b ≤ m.factorization a

def H2 : Prop := ∀ m : ℕ, IsHCN m → 510510 ∣ m → ¬19 ∣ m →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b → m.factorization b ≤ m.factorization a) →
    ∃ t : ℕ, t.Prime ∧ t ≤ m ∧ m < t+361

def H3 : Prop := ∀ m p q : ℕ, IsHCN m → 2 ≤ m → 9699690 ∣ m → p.Prime → q.Prime →
    23 ≤ p → p < q → 29 ≤ q → (∀ t : ℕ, t.Prime → t ∣ m → t < p) →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b → m.factorization b ≤ m.factorization a) → m - prevPrime m = p*q → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a324385_R1_H2_R1.H1 := by
  intro h1 h2 h3 m p q hm hm2 hd hp hq h19 hpq h23 ht he
  have hs := h1 m hm
  by_cases h : 19 ∣ m
  · have hmul : 9699690 ∣ m :=
      (show Nat.Coprime 510510 19 by decide).mul_dvd_of_dvd_of_dvd hd h
    have hp' : 23 ≤ p := by
      have := ht 19 (by decide) h
      by_contra! hu
      interval_cases p <;> first | omega | norm_num at hp
    have hq' : 29 ≤ q := by
      by_contra! hu
      have : 24 ≤ q := by omega
      interval_cases q <;> first | omega | norm_num at hq
    exact h3 m p q hm hm2 hmul hp hq hp' hpq hq' ht hs he
  obtain ⟨t,hpt,hle,hnear⟩ := h2 m hm hd h hs
  have hprev : t ≤ prevPrime m := by
    unfold prevPrime
    exact le_csSup (show BddAbove {p : ℕ | p.Prime ∧ p ≤ m} from ⟨m,fun _ h => h.2⟩) ⟨hpt,hle⟩
  have := Nat.mul_le_mul h19 h23
  omega

end OMA.R_oeis_a324385_R1_H2_R1_H1_R1

import OMAReductions.R_oeis_a212490_R1
import Mathlib

/-! # A system of two equations for the square part of an odd perfect number -/

namespace OMA.R_oeis_a212490_R1_H2_R1

open ArithmeticFunction

/-- Euler's form, obtained by tracking divisor sums modulo four. -/
def H1 : Prop := ∀ n : ℕ, n.Perfect → Odd n →
  ∃ p k m : ℕ, p.Prime ∧ p%4 = 1 ∧ p.Coprime m ∧ n = p^(4*k+1)*m^2

/-- Cancel the exceptional prime power and isolate the common odd factor. -/
def H2 : Prop := ∀ p k m : ℕ, p.Prime → p%4 = 1 → p.Coprime m → Odd m →
  Nat.Perfect (p^(4*k+1)*m^2) →
  ∃ c : ℕ, Odd c ∧ c ∣ m^2 ∧ (p+1)*c ∣ 2*m^2 ∧
    sigma 1 (m^2) = p^(4*k+1)*c ∧
    (p^(4*k+2)-1)*c = 2*(p-1)*m^2

/-- Exclude simultaneous solutions with the divisibility constraints. -/
def H3 : Prop := ∀ p k m c : ℕ, p.Prime → p%4 = 1 → p.Coprime m → Odd m →
  Odd c → c ∣ m^2 → (p+1)*c ∣ 2*m^2 →
  sigma 1 (m^2) = p^(4*k+1)*c →
  (p^(4*k+2)-1)*c ≠ 2*(p-1)*m^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a212490_R1.H2 := by
  intro shape system exclude n hn
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  obtain ⟨p,k,m,hp,hr,hc,rfl⟩ := shape n hn ho
  have hm := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_mul.mp ho).2
  obtain ⟨c,hod,hd,hpair,hs,he⟩ := system p k m hp hr hc hm hn
  exact exclude p k m c hp hr hc hm hod hd hpair hs he

end OMA.R_oeis_a212490_R1_H2_R1

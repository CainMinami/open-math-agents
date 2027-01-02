import OMAReductions.R_oeis_a172287_R2_H2_R1
import Mathlib

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a172287_R2_H2_R1.H1 := by
  intro m hm
  have hpos : 1 < m := cardFactors_pos_iff_one_lt.mp (by omega)
  rw [cardFactors_apply] at hm
  obtain ⟨a,b,c,he⟩ : ∃ a b c, m.primeFactorsList = [a,b,c] := by
    generalize m.primeFactorsList = l at *
    match l with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hm
  have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n:=m) (by simp [he])
  have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (n:=m) (by simp [he])
  have hc : c.Prime := Nat.prime_of_mem_primeFactorsList (n:=m) (by simp [he])
  have hs := Nat.isChain_primeFactorsList m
  rw [he] at hs
  have hab : a ≤ b := hs.rel
  have hbc : b ≤ c := hs.tail.rel
  have hm' := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  rw [he] at hm'
  simp only [List.prod_cons,List.prod_nil,mul_one,← mul_assoc] at hm'
  have hdiv : m / (a*b) = c := Nat.div_eq_of_eq_mul_right (Nat.mul_pos ha.pos hb.pos) hm'.symm
  have ha' := Nat.minFac_le_of_dvd ha.two_le (show a ∣ m by rw [← hm']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ht : 1 < a*b := lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul ha.two_le hb.two_le)
  refine ⟨a*b,⟨c,hm'.symm⟩,ht,?_,hdiv.symm ▸ hc,?_,?_,?_⟩
  · intro h
    have heq := (Nat.dvd_prime_two_le h ha.two_le).mp (dvd_mul_right _ _)
    nlinarith [ha.two_le,hb.two_le]
  · have ub := Nat.mul_le_mul (hab.trans hbc) hbc
    rw [← hm']
    nlinarith only [Nat.mul_le_mul_left ((a*b)^2) ub]
  · rw [sq]
    exact Nat.mul_le_mul ha' (ha'.trans hab)
  · intro t h
    have tp := Nat.prime_of_mem_primeFactors h
    rw [hdiv]
    rcases tp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors h) with h|h
    · exact (Nat.le_of_dvd ha.pos h).trans (hab.trans hbc)
    · exact (Nat.le_of_dvd hb.pos h).trans hbc

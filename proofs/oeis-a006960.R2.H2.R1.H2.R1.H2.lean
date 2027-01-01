import OMAReductions.R_oeis_a006960_R2_H2_R1_H2_R1
import Mathlib

/-!
# Division by 11 with two reflected carries

States 00, 01, 10, 11 have offsets 0, 5, 6, 0 respectively.
At each column the two carry equations force a quotient digit.
-/

private def offset (a b : ℕ) : ℕ := if a = 1 then 6*(1-b) else b*5

private theorem carryTrans (a b c d s x y : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (hx : x < 10) (hy : y < 10) (hs : s ≤ 18)
    (col : x+10*c = s+a) (rev : y+10*b = s+d) (pair : x+y = 0 ∨ x+y = 11) :
    ∃ q : ℕ, (q = 0 ∨ q = 5 ∨ q = 6) ∧
      offset a b + 11*q = x + 10*offset c d := by
  suffices h : offset a b = x + 10*offset c d ∨
      offset a b + 55 = x + 10*offset c d ∨ offset a b + 66 = x + 10*offset c d by
    rcases h with h|h|h
    · exact ⟨0,by omega,by omega⟩
    · exact ⟨5,by omega,by omega⟩
    · exact ⟨6,by omega,by omega⟩
  unfold offset
  split_ifs <;> omega

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_oeis_a006960_R2_H2_R1_H2_R1.H2 := by
  intro m L lt y c s c0 cL cb sy sb eq pair
  have digit (i : ℕ) : y i < 10 := Nat.mod_lt _ (by decide)
  have aux (i : ℕ) (hi : i ≤ L) : ∃ v : ℕ,
      m / 10^i = offset (c i) (c (L-i)) + 11*v ∧
      ∀ j : ℕ, v / 10^j % 10 ∈ ({0,5,6} : Finset ℕ) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      exact ⟨0,by simp [cL,c0,offset,Nat.div_eq_of_lt lt],by simp⟩
    | of_succ i hi ih =>
      obtain ⟨v,ev,dv⟩ := ih
      have r := eq (L-1-i) (by omega)
      rw [← sy i (by omega),show L-1-i+1=L-i by omega] at r
      obtain ⟨q,hq,t⟩ := carryTrans _ _ _ _ _ _ _ (cb i) (cb (L-i)) (cb (i+1))
        (cb (L-1-i)) (digit i) (digit _) (sb i (by omega)) (eq i (by omega)) r (pair i (by omega))
      rw [show L-1-i=L-(i+1) by omega] at t
      refine ⟨q+10*v,?_,?_⟩
      · have dec : y i + 10*(m/10^(i+1)) = m/10^i := by
          rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
          exact Nat.mod_add_div _ _
        omega
      intro j
      cases j with
      | zero =>
        have hlt : q < 10 := by omega
        simpa [Nat.mod_eq_of_lt hlt] using hq
      | succ j =>
        rw [pow_succ',← Nat.div_div_eq_div_mul,show (q+10*v)/10=v by omega]
        exact dv j
  obtain ⟨v,e,h⟩ := aux 0 (by omega)
  exact ⟨v,by simpa [c0,cL,offset] using e,h⟩

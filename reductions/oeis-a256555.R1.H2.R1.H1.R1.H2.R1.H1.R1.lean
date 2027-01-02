import OMAReductions.R_oeis_a256555_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# A256555 reduced to a prime sum near the end of a long gap

We work with 153 ≤ m ≤ 302. The interval certificate H1 supplies
every quotient from 0 through 512, uniformly in m. A prime anywhere
in the last 78336 positions before X = m(n+1) then gives a quotient
whose complement is already available, provided n is at least 1024.
Smaller admissible n can be handled by H1 alone.

For the remaining X it suffices to find a separated pair of primes
with sum within one of X (H3). The sum of the two remainders modulo
m is between 2 and 2m-2, so the sum of the quotients has to be n.
The separation makes these quotients distinct (H2). The open prime
sum question is independent of m and only concerns endpoints of
prime-free intervals of length 78336.
-/

namespace OMA.R_oeis_a256555_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a256555

def H1 : Prop :=
  ∀ m : ℕ, 153 ≤ m → m ≤ 302 → ∀ i : ℕ, i ≤ 512 → i ∈ S m

def H2 : Prop :=
  ∀ m n p q : ℕ, 2 ≤ m → m < p → p+m ≤ q → p.Prime → q.Prime →
    m*(n+1) ≤ p+q+1 → p+q ≤ m*(n+1)+1 →
    p/m + q/m = n ∧ p/m ≠ q/m

def H3 : Prop :=
  ∀ X : ℕ, 156672 < X →
    (∀ p : ℕ, p < X → X ≤ p + 78336 → ¬ p.Prime) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 302 < p ∧ p + 302 ≤ q ∧
      X ≤ p+q+1 ∧ p+q ≤ X+1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a256555_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro first project far m low _ high n pos _ _ _ no _
  have easy := first m low high
  have big : 512 < n := lt_of_not_ge (fun le => no (easy n le))
  by_cases small : n < 1024
  · exact ⟨n-512,512,easy _ (by omega),easy _ le_rfl,by omega,by omega⟩
  let X := m*(n+1)
  have gap : 78336 ≤ 512*m := by omega
  by_cases close : ∃ q : ℕ, q < X ∧ X ≤ q+78336 ∧ q.Prime
  · obtain ⟨q,l,h,pr⟩ := close
    have smaller : q/m < n+1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
      (by rw [mul_comm]; exact l)
    have larger : n+1-512 ≤ q/m := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
      rw [Nat.sub_mul,mul_comm (n+1)]
      unfold X at h
      omega
    exact ⟨n-q/m,q/m,easy _ (by omega),⟨q,pr,rfl⟩,by omega,by omega⟩
  have land : 156672 < X := by
    have := Nat.mul_le_mul low (show 1025 ≤ n+1 by omega)
    unfold X
    omega
  obtain ⟨p,q,hp,hq,lp,sep,a,b⟩ := far X land (fun p l u w => close ⟨p,l,u,w⟩)
  have result := project m n p q (by omega) (by omega) (by omega) hp hq a b
  exact ⟨p/m,q/m,⟨p,hp,rfl⟩,⟨q,hq,rfl⟩,result.2,result.1⟩

end OMA.R_oeis_a256555_R1_H2_R1_H1_R1_H2_R1_H1_R1


import OMAReductions.R_oeis_a375215_c2_R1
import Mathlib

/-!
The cofactor lies strictly between p to the eighth and p to the
eleventh. Its least prime exceeds p to the fourth, hence it is prime
or a product of two primes below p to the seventh. In the prime
case there can be only one smaller divisor. The estimate left over
counts ordinary two- and three-prime products without order tests.
-/

namespace OMA.R_oeis_a375215_c2_R1_H3_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ p q : ℕ, 5 ≤ p → q.Prime → p^5 < q → q ≤ p^8 →
    orderOf ((p : ZMod q)*(2 : ZMod q)⁻¹) = 32 →
    let r := (p^16+2^16)/q
    q*r=p^16+2^16 ∧ p^8 < r ∧ r < p^11

def H2 : Prop :=
  ∀ p r : ℕ, 5 ≤ p → p^8 < r → r < p^11 → p^4 < r.minFac →
    r.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p^4 < a ∧ a ≤ b ∧ b < p^7 ∧ a*b=r

def H3 : Prop :=
  ∀ (V P : Finset ℕ) (A B : ℕ → Finset ℕ),
    (∀ p ∈ P, ∀ q ∈ A p, q.Prime ∧ q ≤ p^8 ∧
      ∃ r : ℕ, r.Prime ∧ p^8 < r ∧ q*r=p^16+2^16) →
    (∀ q ∈ V, ∃ p ∈ P, q ∈ A p ∨ q ∈ B p) →
    V.card ≤ ∑ p ∈ P, ((if (A p).Nonempty then 1 else 0)+(B p).card)

def H4 : Prop :=
  let A := fun p : ℕ => (Ioc (p^5) (p^8)).filter fun q =>
    q.Prime ∧ ∃ r : ℕ, r.Prime ∧ p^8 < r ∧ q*r=p^16+2^16
  let B := fun p : ℕ => (Ioc (p^5) (p^8)).filter fun q =>
    q.Prime ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p^4 < a ∧ a ≤ b ∧ b < p^7 ∧
      q*(a*b)=p^16+2^16
  ∃ M : ℕ, ∀ m ≥ M,
    (∑ j ∈ Ico (3*m) (4*m), 10*j^2*2^(4*m-j) *
      (∑ p ∈ (Ico (2^j) (2^(j+1))).filter Nat.Prime,
        ((if (A p).Nonempty then 1 else 0)+(B p).card))) ≤ 11*(m*2^(4*m))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a375215_c2_R1.H3 := by
  rintro bounds classify chargeAll ⟨M,sumBound⟩
  let A := fun p : ℕ => (Ioc (p^5) (p^8)).filter fun q =>
    q.Prime ∧ ∃ r : ℕ, r.Prime ∧ p^8 < r ∧ q*r=p^16+2^16
  let B := fun p : ℕ => (Ioc (p^5) (p^8)).filter fun q =>
    q.Prime ∧ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p^4 < a ∧ a ≤ b ∧ b < p^7 ∧
      q*(a*b)=p^16+2^16
  refine ⟨M+1,?_⟩
  intro m hm
  apply le_trans _ (sumBound m (by omega))
  apply sum_le_sum
  intro j hj
  have low := (mem_Ico.mp hj).1
  have block : 5 ≤ 2^j := le_trans (by decide : 5 ≤ (2:ℕ)^3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.mul_le_mul_left
  apply chargeAll _ _ A B
  · intro p _ q hq
    obtain ⟨intv,pq,r,pr,hi,eq⟩ := mem_filter.mp hq
    exact ⟨pq,(mem_Ioc.mp intv).2,r,pr,hi,eq⟩
  · intro q hq
    obtain ⟨qs,p,hp⟩ := mem_filter.mp hq
    have pq := (mem_filter.mp qs).2.1
    obtain ⟨intv,pp,gt,le,ord,rough⟩ := mem_filter.mp hp
    have pl := block.trans (mem_Ico.mp intv).1
    obtain ⟨e,u,v⟩ := bounds p q pl pq gt le ord
    refine ⟨p,mem_filter.mpr ⟨intv,pp⟩,?_⟩
    rcases classify p _ pl u v rough with pr|⟨a,b,pa,pb,l,h,w,id⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,le⟩,pq,_,pr,u,e⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,le⟩,pq,a,b,pa,pb,l,h,w,
        (congrArg (fun x => q*x) id).trans e⟩)

end OMA.R_oeis_a375215_c2_R1_H3_R1

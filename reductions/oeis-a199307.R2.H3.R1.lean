import OMAReductions.R_oeis_a199307_R2
import Mathlib

/-!
Remove two least prime divisors, with multiplicity. A surviving even
value of Ω gives either a prime cofactor after one division or a
composite cofactor after two. In the second case the second divisor is
at most 2N. Count the two cases without any parity test. The second
bound deliberately allows all values having at least four factors.
-/

namespace OMA.R_oeis_a199307_R2_H3_R1
open Finset

lemma peel (n : ℕ) (hn : 1 < n) :
    n.primeFactorsList = n.minFac :: (n/n.minFac).primeFactorsList := by
  match n with
  | 0 | 1 => omega
  | _+2 => rw [Nat.primeFactorsList]

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Odd n.primeFactorsList.length →
    let p := n.minFac
    let a := n/p
    p.Prime ∧ p ∣ n ∧ p^2 ≤ n ∧ 1 < a ∧ p ≤ a.minFac ∧ Odd a.primeFactorsList.length

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ n →
    let a := n/p
    1 < a → p ≤ a.minFac → Odd a.primeFactorsList.length → ¬ a.Prime →
    ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ q^3 ≤ n ∧ p*q ∣ n ∧
      q^2 ≤ n/(p*q) ∧ q ≤ (n/(p*q)).minFac ∧ ¬ (n/(p*q)).Prime

def H3 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let f := fun k : ℕ => 4*k^3+1
    let S := (Icc 1 N).filter (fun k => N^3 < (f k).minFac^7)
    let P := (3*N^2).primesLE.filter (fun p => N^3 < p^7)
    100 * (∑ p ∈ P, (S.filter (fun k => p ∣ f k ∧ p^2 ≤ f k ∧ (f k/p).Prime)).card) ≤ 46 * S.card

def H4 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    let f := fun k : ℕ => 4*k^3+1
    let S := (Icc 1 N).filter (fun k => N^3 < (f k).minFac^7)
    let L := (2*N).primesLE.filter (fun p => N^3 < p^7)
    100 * (∑ p ∈ L, ∑ q ∈ L,
      (S.filter (fun k => p ≤ q ∧ p*q ∣ f k ∧
          q^2 ≤ f k/(p*q) ∧ q ≤ (f k/(p*q)).minFac ∧ ¬ (f k/(p*q)).Prime)).card) ≤ 5 * S.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a199307_R2.H3 := by
  rintro first second ⟨a,semi⟩ ⟨b,many⟩
  refine ⟨max a b,fun N hN => ?_⟩
  let f := fun k : ℕ => 4*k^3+1
  let S := (Icc 1 N).filter (fun k => N^3 < (f k).minFac^7)
  let P := (3*N^2).primesLE.filter (fun p => N^3 < p^7)
  let L := (2*N).primesLE.filter (fun p => N^3 < p^7)
  let U := fun p : ℕ => (fun k => p ∣ f k ∧ p^2 ≤ f k ∧ (f k/p).Prime)
  let V := fun p q : ℕ => (fun k => p ≤ q ∧ p*q ∣ f k ∧
          q^2 ≤ f k/(p*q) ∧ q ≤ (f k/(p*q)).minFac ∧ ¬ (f k/(p*q)).Prime)
  let T := fun k => Odd (f k).primeFactorsList.length
  have cover : (S.filter (fun k => ¬T k)).card ≤
      (∑ p ∈ P, (S.filter (U p)).card) + (∑ p ∈ L, ∑ q ∈ L, (S.filter (V p q)).card) := by
    simp only [card_filter]
    rw [sum_comm (s:=P)]
    simp_rw [sum_comm (s:=L) (t:=S)]
    rw [← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    by_cases parity : T k
    · rw [if_neg (not_not.mpr parity)]
      exact Nat.zero_le _
    rw [if_pos parity]
    obtain ⟨hk,sift⟩ := mem_filter.mp hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp hk
    have np : 0 < N := lo.trans hi
    have kp : 0 < k := lo
    have hn : 1 < f k := by
      have : 0 < 4*k^3 := by positivity
      unfold f
      omega
    have size : f k ≤ 5*N^3 := by
      unfold f
      nlinarith [Nat.pow_le_pow_left hi 3,Nat.pow_le_pow_left (show 1 ≤ N from np) 3]
    let p := (f k).minFac
    obtain ⟨hp,pd,ps,ha,le,odd⟩ := first (f k) hn parity
    by_cases prime : (f k/p).Prime
    · have lim : p ≤ 3*N^2 := by
        by_contra! gt
        have r : (3*N^2)^2 < f k := (Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)).trans_le ps
        nlinarith [Nat.pow_le_pow_right np (show 3 ≤ 4 by decide)]
      have mem : p ∈ P := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨lim,hp⟩,sift⟩
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) mem)
      rw [if_pos (show U p k from ⟨pd,ps,prime⟩)]
    · obtain ⟨q,hq,pq,qs,dv,sz,qr,comp⟩ := second (f k) p hp pd ha le odd prime
      have qlim : q ≤ 2*N := by
        by_contra! gt
        have r := (Nat.pow_lt_pow_left gt (by decide : 3 ≠ 0)).trans_le qs
        nlinarith
      have pm : p ∈ L := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨pq.trans qlim,hp⟩,sift⟩
      have qm : q ∈ L := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨qlim,hq⟩,
        sift.trans_le (Nat.pow_le_pow_left pq 7)⟩
      refine le_trans ?_ (Nat.le_add_left _ _)
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) pm)
      refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) qm)
      rw [if_pos (show V p q k from ⟨pq,dv,sz,qr,comp⟩)]
  have left : 100 * (∑ p ∈ P, (S.filter (U p)).card) ≤ 46*S.card := semi N (by omega)
  have right : 100 * (∑ p ∈ L, ∑ q ∈ L, (S.filter (V p q)).card) ≤ 5*S.card := many N (by omega)
  have eq := card_filter_add_card_filter_not (s:=S) T
  change 49*S.card ≤ 100*(S.filter T).card
  omega

end OMA.R_oeis_a199307_R2_H3_R1

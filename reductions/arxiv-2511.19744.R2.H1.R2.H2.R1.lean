import OMAReductions.R_arxiv_2511_19744_R2_H1_R2
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin

/-!
# A least missing prime and finite tests at every support size

Source: https://arxiv.org/abs/2511.19744, Conjecture 1.3
Credit: @retiredrats

Call m admissible if m is odd and squarefree, 3 does not divide m, and
p-1 divides 4m for every prime factor p. H1 compares an arbitrary positive n
to any admissible m, without requiring n to be squarefree, closed or large.
It implies that two different admissible integers cannot both fail:
any failing one would have to be a multiple of every admissible one.

H2 is a family of bounded tests. For each t search only for an admissible
integer with exactly t distinct prime factors and 5m at most 5^(2^t).
This bound is necessary too if the whole one-sided statement R2.H1 is
true. Start at 1; a new odd prime p other than 3 has p-1 dividing 4m,
so mp is admissible, has one extra prime factor and 5mp <= (5m)^2.
The remaining question is reaching every t, not just any fixed t.
-/

namespace OMA.R_arxiv_2511_19744_R2_H1_R2_H2_R1
open OMA.S_arxiv_2511_19744

def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → Odd m → Squarefree m → ¬ 3 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p-1 ∣ 4*m) → ¬ m ∣ n →
    ∃ p : ℕ, p ∣ m ∧ p ≠ 3 ∧ IsTodaPrime n p ∧
      ∀ q : ℕ, q.Prime → q ∣ m → q < p → q ∣ n

def H2 : Prop :=
  ∀ t : ℕ, ∃ m : ℕ, t < m ∧ 5*m ≤ 5^(2^t) ∧ m.primeFactors.card = t ∧
    Odd m ∧ Squarefree m ∧ ¬ 3 ∣ m ∧
    ∀ p : ℕ, p.Prime → p ∣ m → p-1 ∣ 4*m

theorem absorbs (transfer : H1) (n : ℕ) (hn : 0 < n)
    (failure : ¬ ∃ p : ℕ, p ≠ 3 ∧ IsTodaPrime n p)
    (m : ℕ) (odd : Odd m) (sf : Squarefree m) (h3 : ¬ 3 ∣ m)
    (closed : ∀ p : ℕ, p.Prime → p ∣ m → p-1 ∣ 4*m) : m ∣ n := by
  by_contra h
  obtain ⟨p,_,ne,toda,_⟩ := transfer n m hn odd sf h3 closed h
  exact failure ⟨p,ne,toda⟩

theorem unique_failure (transfer : H1)
    (n m : ℕ) (on : Odd n) (sn : Squarefree n) (an : ¬ 3 ∣ n)
    (cn : ∀ p : ℕ, p.Prime → p ∣ n → p-1 ∣ 4*n)
    (fn : ¬ ∃ p : ℕ, p ≠ 3 ∧ IsTodaPrime n p)
    (om : Odd m) (sm : Squarefree m) (am : ¬ 3 ∣ m)
    (cm : ∀ p : ℕ, p.Prime → p ∣ m → p-1 ∣ 4*m)
    (fm : ¬ ∃ p : ℕ, p ≠ 3 ∧ IsTodaPrime m p) : n = m := by
  exact Nat.dvd_antisymm
    (absorbs transfer m (Nat.pos_of_ne_zero sm.ne_zero) fm n on sn an cn)
    (absorbs transfer n (Nat.pos_of_ne_zero sn.ne_zero) fn m om sm am cm)

/-- No extra strength is required by the quantitative cutoffs. -/
theorem levels_of_supply
    (supply : ∀ n : ℕ, Squarefree n → Odd n → ¬ 3 ∣ n → 5 ∣ n →
      (∀ p : ℕ, p.Prime → p ∣ n → p-1 ∣ 4*n) →
      ∃ p : ℕ, p ≠ 3 ∧ IsTodaPrime n p) : H2 := by
  intro t
  induction t with
  | zero =>
    refine ⟨1, by decide, by decide, by simp, by decide, squarefree_one, by decide, ?_⟩
    intro p hp dv
    exact (hp.ne_one (Nat.eq_one_of_dvd_one dv)).elim
  | succ t ih =>
    obtain ⟨m,lt,cap,card,odd,sf,avoid,closed⟩ := ih
    have hm : 0 < m := Nat.pos_of_ne_zero sf.ne_zero
    have avail : ∃ p : ℕ, p ≠ 3 ∧ IsTodaPrime m p := by
      by_cases h5 : 5 ∣ m
      · exact supply m sf odd avoid h5 closed
      · exact ⟨5,by decide, OMA.R_arxiv_2511_19744_R2.toda5 h5⟩
    obtain ⟨p,ne,hp⟩ := avail
    have newp : ¬ p ∣ m := OMA.R_arxiv_2511_19744_R2.not_dvd_of_isTodaPrime hp
    obtain ⟨pr,op,div,_⟩ := hp
    have lo := pr.two_le
    have up := Nat.le_of_dvd (by omega : 0 < 4*m) div
    have cop : p.Coprime m := pr.coprime_iff_not_dvd.mpr newp
    refine ⟨p*m, ?_, ?_, ?_, op.mul odd, (Nat.squarefree_mul cop).mpr ⟨pr.squarefree,sf⟩, ?_, ?_⟩
    · have := Nat.mul_le_mul_right m lo
      omega
    · calc
        5*(p*m) = (5*m)*p := by ring
        _ ≤ (5*m)*(5*m) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 5^(2^t)*5^(2^t) := Nat.mul_le_mul cap cap
        _ = 5^(2^(t+1)) := by rw [← pow_add,pow_succ (2:ℕ) t,mul_two]
    · have absent : p ∉ m.primeFactors := fun h => newp (Nat.mem_primeFactors.mp h).2.1
      rw [cop.primeFactors_mul, pr.primeFactors, Finset.singleton_union,
          Finset.card_insert_of_notMem absent, card]
    · intro h
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h3|h3
      · exact ne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp h3).symm
      · exact avoid h3
    · intro q hq hd
      have old : q-1 ∣ 4*m := by
        rcases hq.dvd_mul.mp hd with e|e
        · rw [(Nat.prime_dvd_prime_iff_eq hq pr).mp e]
          exact div
        · exact closed q hq e
      exact dvd_trans old (Nat.mul_dvd_mul_left _ (dvd_mul_left m p))

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H1_R2.H2 := by
  intro transfer levels n _ _ sf _ _ _ _
  have pos := Nat.pos_of_ne_zero sf.ne_zero
  obtain ⟨m,lt,_,_,odd,sq,avoid,closed⟩ := levels n
  obtain ⟨p,_,ne,toda,_⟩ := transfer n m pos odd sq avoid closed
    (fun h => (Nat.not_le_of_lt lt) (Nat.le_of_dvd pos h))
  exact ⟨p,ne,toda⟩

end OMA.R_arxiv_2511_19744_R2_H1_R2_H2_R1

import OMAReductions.R_oeis_a358026_R2
import Mathlib

/-!
The two products in the same orientation would require two distinct
coprime input pairs whose newer entries have a common prime divisor.
We use a sufficient condition on a single prefix, independently of
both products. At a step choosing a coprime label, a composite choice
would factor into two earlier labels. Their product would be missing
below every prime not yet seen as a divisor.
-/

namespace OMA.R_oeis_a358026_R2_H1_R1
open OMA.S_oeis_a358026 OMA.R_oeis_a358026_R2

/-- At a coprime step either the choice is prime or it is a product of
two nonunits from the prefix, below every still unseen prime. -/
def H1 : Prop :=
  ∀ k : ℕ, (a (k+3)).Coprime (a (k+4)) → ¬ (a (k+4)).Prime →
    1 < (a (k+2)).gcd (a (k+3)) ∧
    (∀ p : ℕ, p.Prime → p ∣ a (k+3) → p ∣ a (k+2)) ∧
    (a (k+4)).Coprime (a (k+2)) ∧
    (∃ i < k+3, ∃ j < k+3, 1 < a (i+1) ∧ 1 < a (j+1) ∧
      a (k+4) = a (i+1) * a (j+1)) ∧
    ∀ p : ℕ, p.Prime → (∀ t < k+3, ¬ p ∣ a (t+1)) → a (k+4) < p

/-- In a prefix ending with the second rule, a missing product of two
earlier nonunits coprime to the last two labels has an unseen prime
at most as large. This condition involves no subsequent terms. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < (a (k+2)).gcd (a (k+3)) →
    (∀ p : ℕ, p.Prime → p ∣ a (k+3) → p ∣ a (k+2)) →
    ∀ i < k+3, ∀ j < k+3, 1 < a (i+1) → 1 < a (j+1) →
    let m := a (i+1) * a (j+1)
    m.Coprime (a (k+2)) → m.Coprime (a (k+3)) →
    (∀ t < k+3, a (t+1) ≠ m) →
    ∃ p ≤ m, p.Prime ∧ ∀ t < k+3, ¬ p ∣ a (t+1)

theorem prime_after_coprime (localStep : H1) (closed : H2) (i : ℕ)
    (hc : (a (i+2)).Coprime (a (i+3))) : (a (i+3)).Prime := by
  obtain ⟨_,_,h3,_,_,hstep,_⟩ := execution
  cases i with
  | zero =>
    change (a 3).Prime
    rw [show a 3 = 3 from h3]
    norm_num
  | succ k =>
    change (a (k+4)).Prime
    by_contra hn
    obtain ⟨hg,hsub,hi,⟨i,hi',j,hj',hx,hy,he⟩,bound⟩ := localStep k hc hn
    have unused : ∀ t < k+3, a (t+1) ≠ a (k+4) := (hstep k).2.1
    have test := closed k hg hsub i hi' j hj' hx hy
    dsimp only at test
    rw [← he] at test
    obtain ⟨p,hp,hpr,hf⟩ := test hi hc.symm unused
    exact (bound p hpr hf).not_ge hp

theorem main : H1 → H2 → OMA.R_oeis_a358026_R2.H1 := by
  intro localStep closed n p r s i j hp hr hs hne h1 h2 _ _ _ _ _ ci cj ei ej hor
  have pi := prime_after_coprime localStep closed i ci
  have pj := prime_after_coprime localStep closed j cj
  have same : a (i+3) = a (j+3) := by
    rcases hor with ⟨_,hi,_,hj⟩ | ⟨_,hi,_,hj⟩
    · exact ((Nat.prime_dvd_prime_iff_eq hs pi).mp hi).symm.trans
        ((Nat.prime_dvd_prime_iff_eq hs pj).mp hj)
    · exact ((Nat.prime_dvd_prime_iff_eq hr pi).mp hi).symm.trans
        ((Nat.prime_dvd_prime_iff_eq hr pj).mp hj)
  have hij : i+2 = j+2 := execution.2.2.2.2.1 same
  have eq : i = j := by omega
  subst j
  have hpow : r ^ (Nat.log r (p-1)) = s ^ (Nat.log s (p-1)) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hr.pos hs.pos)
    rw [pow_succ] at ei ej
    calc
      _ = a (i+4) := by rw [ei]; ring
      _ = _ := by rw [ej]; ring
  have hd : r ∣ r ^ Nat.log r (p-1) :=
    dvd_pow_self r (Nat.log_pos hr.one_lt (by omega)).ne'
  rw [hpow] at hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hr hs).mp (hr.dvd_of_dvd_pow hd))

end OMA.R_oeis_a358026_R2_H1_R1

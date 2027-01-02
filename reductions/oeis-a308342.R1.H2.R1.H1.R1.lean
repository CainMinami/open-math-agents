import OMAReductions.R_oeis_a308342_R1_H2_R1
import Mathlib

/-!
# A308342. Two prime-product sums for the small-divisor term

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A308342, Conjecture 1 of Zhi-Wei Sun.
Statement by @JeremyDevs. Sieve reduction by @MonMothma1ABY in #402370.

If a sifted index has a proper divisor with cube at most k, its least
prime p satisfies p > 10 and p³ ≤ k < p⁴. Removing p leaves either a
prime or a product of two primes. Indeed, a composite final cofactor
would be at least p², giving a fourth factor.

Thus the numerator needs only two ordered sums, with no divisor test on
the products. The denominator retains the original sieve. The odd and
even density estimates below are open. Neither estimate assumes a
separate budget for the triples.
-/

namespace OMA.R_oeis_a308342_R1_H2_R1_H1_R1

private theorem split_least {t : ℕ} (ht : 2 ≤ t) (hn : ¬t.Prime) :
    ∃ b : ℕ, 2 ≤ b ∧ t.minFac ≤ b ∧ t = t.minFac * b := by
  have lt := (Nat.not_prime_iff_minFac_lt (by omega)).mp hn
  obtain ⟨b, e⟩ := Nat.minFac_dvd t
  have hb : 2 ≤ b := by
    by_contra! h
    rcases (show b = 0 ∨ b = 1 by omega) with hz | ho
    · rw [hz, mul_zero] at e
      omega
    · rw [ho, mul_one] at e
      omega
  have hd : b ∣ t := ⟨t.minFac, e.trans (mul_comm _ _)⟩
  exact ⟨b, hb, Nat.minFac_le_of_dvd hb hd, e⟩

private theorem count (k : ℕ) (residual : ℕ → Prop) :
    let sifted : Set ℕ := {t | 3 ≤ t ∧ t ≤ k ∧ Odd t ∧
      (∀ d : ℕ, 1 < d → d ∣ t → (d ≤ 10 ∨ d^4 ≤ k) → d = t) ∧ residual t}
    let firstPrime := fun p : ℕ => p.Prime ∧ 10 < p ∧ p^3 ≤ k ∧ k < p^4
    let pairs : Set (ℕ × ℕ) := {a | firstPrime a.1 ∧ a.2.Prime ∧
      a.1 ≤ a.2 ∧ a.1*a.2 ≤ k ∧ residual (a.1*a.2)}
    let triples : Set (ℕ × ℕ × ℕ) := {a | firstPrime a.1 ∧ a.2.1.Prime ∧ a.2.2.Prime ∧
      a.1 ≤ a.2.1 ∧ a.2.1 ≤ a.2.2 ∧ a.1*(a.2.1*a.2.2) ≤ k ∧ residual (a.1*(a.2.1*a.2.2))}
    {t ∈ sifted | ∃ d : ℕ, 1 < d ∧ d < t ∧ d ∣ t ∧ d^3 ≤ k}.ncard ≤
    pairs.ncard + triples.ncard := by
  intro sifted firstPrime pairs triples
  let f := fun a : ℕ × ℕ => a.1 * a.2
  let g := fun a : ℕ × ℕ × ℕ => a.1 * (a.2.1 * a.2.2)
  have hf : pairs.Finite := by
    apply ((Set.finite_Iic k).prod (Set.finite_Iic k)).subset
    rintro ⟨p,q⟩ ⟨hp,_,hpq,hk,_⟩
    have hq : q ≤ k := (Nat.le_mul_of_pos_left q hp.1.pos).trans hk
    exact ⟨hpq.trans hq, hq⟩
  have hg : triples.Finite := by
    have b := Set.finite_Iic k
    apply (b.prod (b.prod b)).subset
    rintro ⟨p,q,r⟩ ⟨hp,hq,_,hpq,hqr,hk,_⟩
    have hr : r ≤ k := (Nat.le_mul_of_pos_left r hq.pos).trans
      ((Nat.le_mul_of_pos_left (q*r) hp.1.pos).trans hk)
    exact ⟨hpq.trans (hqr.trans hr), hqr.trans hr, hr⟩
  have cover : {t ∈ sifted | ∃ d : ℕ, 1 < d ∧ d < t ∧ d ∣ t ∧ d^3 ≤ k} ⊆
      (f '' pairs) ∪ (g '' triples) := by
    rintro t ⟨⟨ht,hk,_,sieve,res⟩, d,hd,lt,dvd,small⟩
    let p := t.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ≤ d := Nat.minFac_le_of_dvd hd dvd
    have hpt : t.minFac < t := hpd.trans_lt lt
    have big : ¬ (p ≤ 10 ∨ p^4 ≤ k) :=
      fun h => hpt.ne (sieve p hp.one_lt (Nat.minFac_dvd t) h)
    have hfirst : firstPrime p := ⟨hp, lt_of_not_ge (fun h => big (.inl h)),
      (Nat.pow_le_pow_left hpd 3).trans small, lt_of_not_ge (fun h => big (.inr h))⟩
    obtain ⟨b,hb,hpb,eq⟩ := split_least (t := t) (by omega)
      ((Nat.not_prime_iff_minFac_lt (by omega)).mpr hpt)
    change t = p*b at eq
    by_cases bp : b.Prime
    · have hres : residual (p*b) := eq ▸ res
      exact Or.inl ⟨(p,b), ⟨hfirst,bp,hpb,le_trans (le_of_eq eq.symm) hk,hres⟩,eq.symm⟩
    let q := b.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hbt : b ∣ t := ⟨p, eq.trans (mul_comm _ _)⟩
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd b).trans hbt)
    obtain ⟨r,hr,hqr,er⟩ := split_least hb bp
    change b = q*r at er
    have hrp : r.Prime := by
      by_contra hn
      have hrt : r ∣ t := (show r ∣ b from ⟨q, er.trans (mul_comm _ _)⟩).trans hbt
      have hrm : r.minFac.Prime := Nat.minFac_prime (by omega)
      have hm : p ≤ r.minFac := Nat.minFac_le_of_dvd hrm.two_le
        ((Nat.minFac_dvd r).trans hrt)
      have hsq := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) hn)
      apply big
      right
      calc
        p^4 = p*(p*p^2) := by ring
        _ ≤ p*(q*r) := Nat.mul_le_mul_left p (Nat.mul_le_mul hpq hsq)
        _ = t := by rw [← er, ← eq]
        _ ≤ k := hk
    rw [er] at eq
    have hres : residual (p*(q*r)) := eq ▸ res
    exact Or.inr ⟨(p,q,r), ⟨hfirst,hq,hrp,hpq,hqr,le_trans (le_of_eq eq.symm) hk,hres⟩,eq.symm⟩
  exact ((Set.ncard_le_ncard cover ((hf.image f).union (hg.image g))).trans
    (Set.ncard_union_le _ _)).trans (Nat.add_le_add (Set.ncard_image_le hf) (Set.ncard_image_le hg))

/-- The two product sums for odd n. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → ¬ 2 ∣ n →
    let w : ℕ := 1
    let k := Nat.sqrt (2*n / w) + 1
    let residual := fun t : ℕ => (2*w) ∣ n - w * (t*(t-1)/2) ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        w * (t*(t-1)/2) + x*(2*x).totient + y*(2*y).totient = n
    let sifted : Set ℕ := {t | 3 ≤ t ∧ t ≤ k ∧ Odd t ∧
      (∀ d : ℕ, 1 < d → d ∣ t → (d ≤ 10 ∨ d^4 ≤ k) → d = t) ∧ residual t}
    let firstPrime := fun p : ℕ => p.Prime ∧ 10 < p ∧ p^3 ≤ k ∧ k < p^4
    let pairs : Set (ℕ × ℕ) := {a | firstPrime a.1 ∧ a.2.Prime ∧
      a.1 ≤ a.2 ∧ a.1*a.2 ≤ k ∧ residual (a.1*a.2)}
    let triples : Set (ℕ × ℕ × ℕ) := {a | firstPrime a.1 ∧ a.2.1.Prime ∧ a.2.2.Prime ∧
      a.1 ≤ a.2.1 ∧ a.2.1 ≤ a.2.2 ∧ a.1*(a.2.1*a.2.2) ≤ k ∧ residual (a.1*(a.2.1*a.2.2))}
    2 * (pairs.ncard + triples.ncard) < sifted.ncard

/-- The two product sums for even n outside the multiples of eight. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000000 < n → 2 ∣ n → ¬ 8 ∣ n →
    let w : ℕ := 2
    let k := Nat.sqrt (2*n / w) + 1
    let residual := fun t : ℕ => (2*w) ∣ n - w * (t*(t-1)/2) ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        w * (t*(t-1)/2) + x*(2*x).totient + y*(2*y).totient = n
    let sifted : Set ℕ := {t | 3 ≤ t ∧ t ≤ k ∧ Odd t ∧
      (∀ d : ℕ, 1 < d → d ∣ t → (d ≤ 10 ∨ d^4 ≤ k) → d = t) ∧ residual t}
    let firstPrime := fun p : ℕ => p.Prime ∧ 10 < p ∧ p^3 ≤ k ∧ k < p^4
    let pairs : Set (ℕ × ℕ) := {a | firstPrime a.1 ∧ a.2.Prime ∧
      a.1 ≤ a.2 ∧ a.1*a.2 ≤ k ∧ residual (a.1*a.2)}
    let triples : Set (ℕ × ℕ × ℕ) := {a | firstPrime a.1 ∧ a.2.1.Prime ∧ a.2.2.Prime ∧
      a.1 ≤ a.2.1 ∧ a.2.1 ≤ a.2.2 ∧ a.1*(a.2.1*a.2.2) ≤ k ∧ residual (a.1*(a.2.1*a.2.2))}
    2 * (pairs.ncard + triples.ncard) < sifted.ncard

theorem main : H1 → H2 → OMA.R_oeis_a308342_R1_H2_R1.H1 := by
  intro oddCase evenCase n hn h8
  let w := if 2 ∣ n then 2 else 1
  let k := Nat.sqrt (2*n / w) + 1
  let residual := fun t : ℕ => (2*w) ∣ n - w * (t*(t-1)/2) ∧
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
      w * (t*(t-1)/2) + x*(2*x).totient + y*(2*y).totient = n
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (count k residual)) ?_
  by_cases he : 2 ∣ n
  · rw [if_pos he] at hn
    simp only [k, residual, w, if_pos he]
    exact evenCase n hn he h8
  · rw [if_neg he] at hn
    simp only [k, residual, w, if_neg he]
    exact oddCase n hn he

end OMA.R_oeis_a308342_R1_H2_R1_H1_R1

import OMAReductions.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Five prime cofactors in a hypothetical run

For each of the neighbors at offsets -4, -3, -2, 2 and 3 there
is a prescribed power of two or three. The remaining cofactor must
be a prime power. A valuation argument upgrades all five to primes
in the interior. The boundary a = 1 has different powers of two.
-/

namespace OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1_H1_R1

private theorem threeDistinct (m p q : ℕ) (hm : m ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hne : 2 < p ∧ p < q) (h : 2 ∣ m ∧ p ∣ m ∧ q ∣ m) : m.primeFactors.card ≠ 2 := by
  have inc : ({2,p,q} : Finset ℕ) ⊆ m.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Nat.mem_primeFactors]
    rcases hr with rfl|rfl|rfl
    · exact ⟨Nat.prime_two,h.1,hm⟩
    · exact ⟨hp,h.2.1,hm⟩
    · exact ⟨hq,h.2.2,hm⟩
  have e : ({2,p,q} : Finset ℕ).card = 3 := by
    simp [show 2 ≠ p by omega,show 2 ≠ q by omega,show p ≠ q by omega]
  have := Finset.card_le_card inc
  omega

private theorem shortEnd (a : ℕ) (ha : a ≤ 75) (hr : a % 12 = 1)
    (hb : 2304 < 2^a * 3^1) : ∃ i : ℕ, i < 9 ∧ (2^a * 3^1 - 5 + i).primeFactors.card ≠ 2 := by
  have cases : a = 1 ∨ a = 13 ∨ a = 25 ∨ a = 37 ∨ a = 49 ∨ a = 61 ∨ a = 73 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at hb
  · exact ⟨3, by decide, threeDistinct _ 11 1117 (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide)⟩
  · exact ⟨1, by decide, threeDistinct _ 19 29 (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide)⟩
  · exact ⟨1, by decide, threeDistinct _ 53 167 (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide)⟩
  · exact ⟨3, by decide, threeDistinct _ 263 2029 (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide)⟩
  · exact ⟨1, by decide, threeDistinct _ 19 9049 (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide)⟩
  · exact ⟨3, by decide, threeDistinct _ 11 1621 (by decide) (by norm_num) (by norm_num)
      (by decide) (by decide)⟩

private theorem edgeGrowth (x k : ℕ) (hx : 9 ≤ x) (hk : 2 ≤ k) :
    2*((x-1)*k)+1 < x^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := Nat.sub_le x 1
    nlinarith
  | succ k hk ih =>
    rw [pow_succ x k, Nat.mul_add, mul_one]
    have h1 := Nat.mul_le_mul_left (x^k) hx
    have h2 := Nat.mul_le_mul_left (x-1) hk
    omega

private theorem boundary (b : ℕ) (hb : 1 < b) (hr : b % 12 = 1)
    (h : (2 * 3^b - 5 + 3).primeFactors.card = 2) : b.Prime := by
  have mod4 : 3^b % 4 = 3 := by
    obtain ⟨j,hj⟩ := (show Odd b from Nat.odd_iff.mpr (by omega))
    rw [hj,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  let z := (3^b - 1)/2
  have zl : 9 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ b by omega)
  have hz : 3^b = 2*z+1 := by unfold z; omega
  have zo : ¬ 2 ∣ z := by omega
  have zp : 0 < z := by omega
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr zo).pow_left 2
  rw [show 2*3^b-5+3 = 2^2*z by omega, Nat.primeFactors_mul (by decide) (by omega),
    Finset.card_union_of_disjoint ((Nat.disjoint_primeFactors (by decide) (by omega)).mpr cop),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,Finset.card_singleton] at h
  obtain ⟨p,e,hp,he,heq⟩ := (isPrimePow_nat_iff z).mp
    (isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega))
  have po : Odd p := hp.eq_two_or_odd'.resolve_left (by
    rintro rfl
    exact zo (by rw [← heq];exact dvd_pow_self _ (by omega)))
  let : Fact p.Prime := ⟨hp⟩
  by_contra hnp
  let t := b.minFac
  let k := b / t
  have tf : t ∣ b := Nat.minFac_dvd _
  have tl : 2 ≤ t := (Nat.minFac_prime (by omega : b ≠ 1)).two_le
  have tlt : t < b := by
    have ht : t^2 ≤ b := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have tb : t*k = b := Nat.mul_div_cancel' tf
  have kl : 2 ≤ k := by nlinarith
  let x := 3^t
  have xl : 9 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 3) tl
  have e1 : x^k = 3^b := by unfold x; rw [← pow_mul,tb]
  have d : x-1 ∣ 2*z := by
    rw [show 2*z = 3^b-1 by omega]
    exact Nat.pow_sub_one_dvd_pow_sub_one 3 tf
  have hd : p ∣ x-1 := by
    by_contra hnd
    have cp := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
    rw [heq] at cp
    have := Nat.le_of_dvd (by decide : 0 < 2) (cp.dvd_of_dvd_mul_right d)
    omega
  have hn : ¬ p ∣ x := by
    intro hx
    have h1 : p ∣ 1 := by
      rw [show 1 = x - (x-1) by omega]
      exact Nat.dvd_sub hx hd
    exact hp.not_dvd_one h1
  have hval := padicValNat.pow_sub_pow po (show 1 < x by omega) hd hn (by omega : k ≠ 0)
  rw [one_pow] at hval
  have dvd : z ∣ (x-1)*k := by
    have nz : (x-1)*k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    rw [← heq, padicValNat_dvd_iff_le nz, padicValNat.mul (by omega) (by omega), ← hval,
      ← padicValNat_dvd_iff_le (by omega : x^k-1 ≠ 0), heq, show x^k-1 = 2*z by omega]
    exact dvd_mul_left _ _
  have := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) dvd
  have := edgeGrowth x k xl kl
  omega

def H1 : Prop :=
  ∀ u v z : ℕ, 5 ≤ u → 4 ≤ v →
    (z + 1 = 2^u * 3^v ∨ z = 2^u * 3^v + 1) → IsPrimePow z → z.Prime

def H2 : Prop :=
  ∀ a b : ℕ, 7 ≤ a → 7 ≤ b →
    (∀ i : ℕ, i < 9 → (2^a * 3^b - 5 + i).primeFactors.card = 2) →
    IsPrimePow (2^(a-2) * 3^b - 1) ∧
    IsPrimePow (2^(a-1) * 3^b - 1) ∧ IsPrimePow (2^(a-1) * 3^b + 1) ∧
    IsPrimePow (2^a * 3^(b-1) - 1) ∧ IsPrimePow (2^a * 3^(b-1) + 1)

def H3 : Prop :=
  ∀ b : ℕ, b.Prime → b % 12 = 1 →
    ∃ i : ℕ, i < 9 ∧ (2 * 3^b - 5 + i).primeFactors.card ≠ 2

def H4 : Prop :=
  ∀ a b : ℕ, 7 ≤ a → a ≤ 75 → 7 ≤ b →
    a % 12 = b % 12 → (a % 12 = 1 ∨ a % 12 = 7) →
    (2^(a-2) * 3^b - 1).Prime →
    (2^(a-1) * 3^b - 1).Prime → (2^(a-1) * 3^b + 1).Prime →
    (2^a * 3^(b-1) - 1).Prime → (2^a * 3^(b-1) + 1).Prime →
    let n := 2^a * 3^b
    (n-5).primeFactors.card ≠ 2 ∨ (n-1).primeFactors.card ≠ 2 ∨
      (n+1).primeFactors.card ≠ 2

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro near cof edge inside a b ha hab hr hlo
  by_cases hb : b = 1
  · subst b
    exact shortEnd a ha (by omega) hlo
  by_cases ha1 : a = 1
  · subst a
    by_contra! h
    have hb' : 1 < b := by omega
    have bprime := boundary b hb' (by omega) (by simpa only [pow_one] using h 3 (by decide))
    obtain ⟨i,hi,fail⟩ := edge b bprime (by omega)
    exact fail (by simpa only [pow_one] using h i hi)
  have la : 7 ≤ a := by omega
  have lb : 7 ≤ b := by omega
  by_contra! h
  obtain ⟨f,g,j,l,m⟩ := cof a b la lb h
  have low (u v : ℕ) : 0 < 2^u * 3^v := by positivity
  have x := near (a-2) b _ (by omega) (by omega)
    (Or.inl (Nat.sub_add_cancel (low (a-2) b))) f
  have y := near (a-1) b _ (by omega) (by omega)
    (Or.inl (Nat.sub_add_cancel (low (a-1) b))) g
  have z := near (a-1) b _ (by omega) (by omega) (Or.inr rfl) j
  have t := near a (b-1) _ (by omega) (by omega)
    (Or.inl (Nat.sub_add_cancel (low a (b-1)))) l
  have w := near a (b-1) _ (by omega) (by omega) (Or.inr rfl) m
  rcases inside a b la ha lb hab hr x y z t w with bad|bad|bad
  · exact bad (h 0 (by decide))
  · exact bad (by rw [show 2^a*3^b-1 = 2^a*3^b-5+4 by omega]; exact h 4 (by decide))
  · exact bad (by rw [show 2^a*3^b+1 = 2^a*3^b-5+6 by omega]; exact h 6 (by decide))

end OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1_H1_R1

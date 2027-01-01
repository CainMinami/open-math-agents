import OMAStatements.S_oeis_a231366
import Mathlib

/-!
# Gaps and odd prime exponents for collisions of nondivisor sums

Source https://oeis.org/A231366. Desk notes on parity at gap two
and sparsity via divisibility of sigma motivate using a variable
power of two. Count the odd primes occurring to odd exponent at each
endpoint and take the smaller count j. Either the gap is a multiple
of 2^(j+1), or the midpoint rounded up is a multiple of 2^j.
A bound from the ordered odd prime divisors limits both searches.
-/

namespace OMA.R_oeis_a231366_R2
open Finset ArithmeticFunction OMA.S_oeis_a231366

/-- The normalized divisor sums and the size bound for a collision. -/
def H1 : Prop :=
  ∀ n m d j : ℕ, 0 < n → 0 < d → m = n+d → j = min (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p % 2 = 1).card
      (m.primeFactors.filter fun p => p ≠ 2 ∧ m.factorization p % 2 = 1).card →
    antisigma n = antisigma m →
    2^j ∣ sigma 1 n ∧ 2^j ∣ sigma 1 m ∧
    2*sigma 1 m = 2*sigma 1 n + d*(m+n+1) ∧
    (d+1)^2 < 4*(if 2 ∣ m then 4*(2*m.primeFactors.card-1) else 2*m.primeFactors.card+1) ∧
    ((d+1)*(m+n))^2 ≤ 4*(if 2 ∣ m then 4*(2*m.primeFactors.card-1) else 2*m.primeFactors.card+1)*m^2

/-- With even gap, search only multiples of twice the common power. -/
def H2 : Prop :=
  ∀ n m j r : ℕ, 0 < n → 0 < r → j = min (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p % 2 = 1).card
      (m.primeFactors.filter fun p => p ≠ 2 ∧ m.factorization p % 2 = 1).card →
    m = n + 2*2^j*r →
    (2*2^j*r+1)^2 < 4*(if 2 ∣ m then 4*(2*m.primeFactors.card-1) else 2*m.primeFactors.card+1) →
    ((2*2^j*r+1)*(m+n))^2 ≤ 4*(if 2 ∣ m then 4*(2*m.primeFactors.card-1) else 2*m.primeFactors.card+1)*m^2 →
    sigma 1 m / 2^j ≠ sigma 1 n / 2^j + r*(m+n+1)

/-- For odd gap the two inputs straddle a multiple of the common power. -/
def H3 : Prop :=
  ∀ n m j r t : ℕ, 0 < n → 0 < r → j = min (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p % 2 = 1).card
      (m.primeFactors.filter fun p => p ≠ 2 ∧ m.factorization p % 2 = 1).card →
    n+r+1 = 2^j*t → m = 2^j*t+r →
    (r+1)^2 < (if 2 ∣ m then 4*(2*m.primeFactors.card-1) else 2*m.primeFactors.card+1) →
    ((r+1)*(m+n))^2 ≤ (if 2 ∣ m then 4*(2*m.primeFactors.card-1) else 2*m.primeFactors.card+1)*m^2 →
    sigma 1 m / 2^j ≠ sigma 1 n / 2^j + (2*r+1)*t


theorem consecutive (h1 : H1) (h2 : H2) (h3 : H3) {n m : ℕ}
    (hn : 0 < n) (lt : n < m) (he : antisigma n = antisigma m) : m = n+1 := by
  by_contra hn1
  let d := m-n
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hm : m = n+d := by dsimp [d]; omega
  let j := min (n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p % 2 = 1).card
      (m.primeFactors.filter fun p => p ≠ 2 ∧ m.factorization p % 2 = 1).card
  obtain ⟨dn,dm,eq,bnd,bnd'⟩ := h1 n m d j hn (by omega) hm rfl he
  have pos : 0 < 2^j := by positivity
  have mul (z : ℕ) (e : d*(m+n+1) = 2*2^j*z) :
      sigma 1 m / 2^j = sigma 1 n / 2^j + z := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.mul_add, Nat.mul_div_cancel' dm, Nat.mul_div_cancel' dn]
    rw [e] at eq
    nlinarith
  have dv : 2*2^j ∣ d*(m+n+1) := by
    apply (Nat.dvd_add_iff_right (Nat.mul_dvd_mul_left 2 dn)).mpr
    rw [← eq]
    exact Nat.mul_dvd_mul_left 2 dm
  rcases Nat.even_or_odd d with ev|od
  · have cp : Nat.Coprime (2*2^j) (m+n+1) := by
      rw [← pow_succ']
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left,Nat.odd_iff]
      have := ev.two_dvd
      omega
    obtain ⟨r,er⟩ := cp.dvd_of_dvd_mul_right dv
    have pr : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at er; omega)
    rw [er] at hm bnd bnd'
    exact h2 n m j r hn pr rfl hm bnd bnd' (mul _ (by rw [er]; ring))
  · obtain ⟨r,er⟩ := od
    have cp : Nat.Coprime (2*2^j) d := by
      rw [← pow_succ']
      exact (Nat.coprime_two_left.mpr ⟨r,er⟩).pow_left _
    obtain ⟨t,et⟩ := cp.dvd_of_dvd_mul_left dv
    have en : n+r+1 = 2^j*t := by rw [mul_assoc] at et; omega
    have em : m = 2^j*t+r := by omega
    apply h3 n m j r t hn (by omega) rfl en em
    · rw [er,show 2*r+1+1 = 2*(r+1) by ring,mul_pow] at bnd
      omega
    · rw [er,show 2*r+1+1 = 2*(r+1) by ring,mul_assoc,mul_pow 2,mul_assoc 4] at bnd'
      omega
    · exact mul _ (by rw [er,et]; ring)


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a231366.main := by
  intro h1 h2 h3
  have step {n m : ℕ} := @consecutive h1 h2 h3 n m
  have bound (k : ℕ) : OMA.S_oeis_a231366.multiplicity k ≤ 2 := by
    let S := {n : ℕ | 0 < n ∧ antisigma n = k}
    change S.encard ≤ 2
    by_cases ne : ∃ n, n ∈ S
    · classical
      let n := Nat.find ne
      have hn : n ∈ S := Nat.find_spec ne
      have hmin : ∀ m ∈ S, n ≤ m := fun _ h => Nat.find_min' ne h
      have sub : S ⊆ ({n,n+1} : Set ℕ) := by
        intro m hm
        have le : n ≤ m := hmin m hm
        rcases le.eq_or_lt with eq|lt
        · exact Or.inl eq.symm
        · exact Or.inr (step hn.1 lt (hn.2.trans hm.2.symm))
      exact (Set.encard_le_encard sub).trans_eq (Set.encard_pair (by omega))
    · rw [Set.not_nonempty_iff_eq_empty.mp (show ¬ S.Nonempty from ne),Set.encard_empty]
      exact zero_le
  have iff (k : ℕ) : OMA.S_oeis_a231366.multiplicity k = 2 ↔
      ∃ n : ℕ, 0 < n ∧ antisigma n = k ∧ antisigma (n+1) = k := by
    constructor
    · intro hk
      have big : 1 < OMA.S_oeis_a231366.multiplicity k := by rw [hk]; norm_num
      unfold OMA.S_oeis_a231366.multiplicity at big
      obtain ⟨x,y,hx,hy,ne⟩ := Set.one_lt_encard_iff.mp big
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact ⟨x,hx.1,hx.2,(step hx.1 lt (hx.2.trans hy.2.symm)) ▸ hy.2⟩
      · exact ⟨y,hy.1,hy.2,(step hy.1 gt (hy.2.trans hx.2.symm)) ▸ hx.2⟩
    · rintro ⟨n,hn,en,em⟩
      refine le_antisymm (bound k) ?_
      have sub : ({n,n+1} : Set ℕ) ⊆ {x : ℕ | 0 < x ∧ antisigma x = k} := by
        intro x hx
        rcases hx with rfl|hx
        · exact ⟨hn,en⟩
        · rw [Set.mem_singleton_iff] at hx
          subst x
          exact ⟨by omega,em⟩
      exact (Set.encard_pair (by omega : n ≠ n+1)).symm.le.trans (Set.encard_le_encard sub)
  have adj : antisigma 2 = antisigma 1 := by
    norm_num [antisigma,sigma_one_apply,Nat.prime_two.divisors]
  refine ⟨⟨⟨antisigma 1,(iff _).mpr ⟨1,by decide,rfl,adj⟩⟩,?_⟩,iff⟩
  rintro _ ⟨k,rfl⟩
  exact bound k

end OMA.R_oeis_a231366_R2

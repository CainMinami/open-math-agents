import OMAReductions.R_oeis_a222114_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a222114_R1_H1_R1_H1_R1
open OMA.S_oeis_a222114 OMA.R_oeis_a222114_R1 Finset

/-- A simultaneous bound from reflecting the residues for each modulus.
    The moduli may overlap. Only their least common multiple matters. -/
def H1 : Prop := ∀ n m : ℕ, m ∈ S n → ∀ s : Finset ℕ,
    (∀ q ∈ s, Odd q) → m ∣ 6 * s.lcm id →
    n ≤ ∏ q ∈ s, (q/2+1)

/-- Any exception to distinct-prime Goldbach with the next odd number
    composite has enough factors to admit a small product bound. -/
def H2 : Prop := ∀ r : ℕ, 32 < r → Odd r → ¬ (r+2).Prime →
    (¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a+b = r+1) →
    ∃ s : Finset ℕ, (∀ q ∈ s, Odd q) ∧ s.lcm id = r ∧
      (∏ q ∈ s, (q/2+1)) ≤ Nat.primeCounting r

theorem index_of_prime {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (h : p ≤ pr n) :
    ∃ i ∈ Set.Icc 1 n, pr i = p := by
  have he : pr (Nat.count Nat.Prime p+1) = p := Nat.nth_count hp
  refine ⟨_,⟨by omega,?_⟩,he⟩
  by_contra! hlt
  exact (pr_lt hn hlt).not_ge (he.le.trans h)

theorem separated {n m a b : ℕ} (hn : 1 ≤ n) (hm : m ∈ S n)
    (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hbn : b ≤ pr n) :
    ¬ m ∣ 6 * ((b-a)*(a+b-1)) := by
  obtain ⟨i,hi,ei⟩ := index_of_prime ha hn (hab.le.trans hbn)
  obtain ⟨j,hj,ej⟩ := index_of_prime hb hn hbn
  intro d
  rw [← mul_assoc] at d
  have eq : 6 * a * (a-1) % m = 6 * b * (b-1) % m := by
    obtain ⟨t,ht⟩ := d
    rw [key_identity _ _ ha.pos hab.le,ht,Nat.add_mul_mod_self_left]
  rw [← ei,← ej] at eq
  have h := hm.2 hi hj eq
  subst j
  exact hab.ne (ei.symm.trans ej)

theorem main : H1 → H2 → OMA.R_oeis_a222114_R1_H1_R1.H1 := by
  intro fold cover n m hn hm mem cap
  by_contra! fail
  let g := Nat.gcd 12 m
  let r := m / g
  change n ≤ r at cap
  have oddm : Odd m := Nat.odd_iff.mpr hm
  have hg : g ∣ m := Nat.gcd_dvd_right _ _
  have oddg : Odd g := by
    rw [Nat.odd_iff]
    by_contra h
    have := (show 2 ∣ g by omega).trans hg
    omega
  have g6 : g ∣ 6 := oddg.coprime_two_right.dvd_of_dvd_mul_left (Nat.gcd_dvd_left 12 m)
  have fac : g*r = m := Nat.mul_div_cancel' hg
  have dvd : m ∣ 6*r := by
    nth_rw 1 [← fac]
    exact mul_dvd_mul g6 (dvd_refl r)
  have oddr : Odd r := by
    rw [Nat.odd_iff]
    by_contra h
    have := dvd_mul_of_dvd_right (show 2 ∣ r by omega) g
    rw [fac] at this
    omega
  have lt : r < pr n := (Nat.div_le_self _ _).trans_lt fail
  have gap : r+2 ≤ pr n := by
    have pmod := Nat.odd_iff.mp ((pr_prime n).odd_of_ne_two (by omega))
    rw [Nat.odd_iff] at oddr
    omega
  have h2 : ¬ (r+2).Prime := by
    intro hp
    apply separated (by omega) mem Nat.prime_two hp (by omega) gap
    rw [Nat.add_sub_cancel]
    exact dvd.trans (by rw [← mul_assoc]; exact dvd_mul_right _ _)
  have no : ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a+b = r+1 := by
    rintro ⟨a,b,ha,hb,hab,eq⟩
    apply separated (by omega) mem ha hb hab (by omega)
    rw [eq,Nat.add_sub_cancel,mul_left_comm]
    exact dvd.trans (dvd_mul_left _ _)
  obtain ⟨s,hs,he,hc⟩ := cover r (by omega) oddr h2 no
  have h := (fold n m mem s hs (he.symm ▸ dvd)).trans hc
  change n ≤ Nat.count Nat.Prime (r+1) at h
  have hle := h.trans (Nat.count_monotone Nat.Prime (show r+1 ≤ pr n by omega))
  have cc : Nat.count Nat.Prime (pr n) = n-1 :=
    Nat.count_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  omega

end OMA.R_oeis_a222114_R1_H1_R1_H1_R1

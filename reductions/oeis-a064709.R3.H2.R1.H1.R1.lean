import OMAReductions.R_oeis_a064709_R3_H2_R1
import Mathlib

-- Reduction oeis-a064709.R3.H2.R1.H1.R1 of step oeis-a064709.R3.H2.R1.H1
-- Credit: @bentrd
-- Source: https://oeis.org/A064709
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405725
-- The parent reduction is due to @PythonProgrammer77.

/-!
# Five residue classes for the prime branch of the nine-term window

Set N = 2·3^b = 6·(3^k)^2, with k a multiple of six. Then 5 divides
N−1 and 7 divides N+1. If either forced factor has a square quotient,
the resulting conic is covered by H1. Otherwise all prime divisors on
the two sides are restricted modulo eight. The certificate uses this test for ten
exponents in the finite sieve. A separate periodic argument leaves
five classes out of the 105 that are 1 modulo twelve. H2 asks only
about the remaining leftmost entry.
-/
namespace OMA.R_oeis_a064709_R3_H2_R1_H1_R1

/-- A sharp descent bound independent of primality or the other positions. -/
def H1 : Prop :=
  ∀ (k : ℕ) (c y : ℤ), (c=5 ∨ c=7) → 0 < y →
    6*((3:ℤ)^k)^2-c*y^2 = 6-c → (3:ℤ)^k ≤ 27

/-- The unbounded tail of the five-prime case. -/
def H2 : Prop :=
  ∀ b : ℕ, 38281 ≤ b → b.Prime → b%12=1 →
    (b%1260=1 ∨ b%1260=481 ∨ b%1260=841 ∨ b%1260=901 ∨ b%1260=1021) →
    (2*3^(b-1)-1).Prime → (2*3^(b-1)+1).Prime →
    ((3^b-1)/2).Prime → (3^b-2).Prime → ((3^b+1)/4).Prime →
    (2*3^b-1).primeFactors.card=2 → (2*3^b+1).primeFactors.card=2 →
    (∀ p : ℕ, p.Prime → p ∣ 2*3^b-1 → p%8=1 ∨ p%8=5) →
    (∀ p : ℕ, p.Prime → p ∣ 2*3^b+1 → p%8=1 ∨ p%8=7) →
    (2*3^b-5).primeFactors.card ≠ 2

variable {N c p : ℕ}

private theorem mod8_sq (x : ℕ) (h : x%2 = 1) : x^2%8 = 1 := by
  rw [Nat.pow_mod]
  have hx : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
  rcases hx with hx | hx | hx | hx <;> rw [hx]

private theorem residue (h : N%8 = c) (hc : c = 5 ∨ c = 7)
    (hs : ∀ t : ℕ, N ≠ c*t^2) {i j : ℕ} (he : N = c^i*p^j) :
    p%8 = 1 ∨ p%8 = c := by
  let t := c^(i/2)*p^(j/2)
  have he' : N = c^(i%2)*p^(j%2)*t^2 := by
    have H (a n : ℕ) : a^n = a^(n%2)*(a^(n/2))^2 := by
      rw [←pow_mul,←pow_add,Nat.mod_add_div' _ _]
    rw [he,H c i,H p j]
    unfold t
    ring
  have ht : t%2 = 1 := by
    by_contra ht
    have h2 : 2 ∣ t := by omega
    have hd : 2 ∣ N := he'.symm ▸ dvd_mul_of_dvd_right (dvd_pow h2 (by decide : 2 ≠ 0)) _
    omega
  have ht' := mod8_sq t ht
  have hres : c^(i%2)*p^(j%2)%8 = c := by
    rw [he',Nat.mul_mod,ht',mul_one,Nat.mod_mod] at h
    exact h
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with hi|hi <;>
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with hj|hj <;>
    simp [hi,hj] at he' hres
  · omega
  · exact Or.inr hres
  · exact (hs t he').elim
  · rw [Nat.mul_mod] at hres
    rcases hc with rfl | rfl <;> norm_num at hres <;> omega

theorem restrict_prime (h : N%8 = c) (hc : c = 5 ∨ c = 7)
    (hd : c ∣ N) (hs : ∀ t : ℕ, N ≠ c*t^2)
    (hω : N.primeFactors.card = 2) (hp : p.Prime) (hdp : p ∣ N) :
    p%8 = 1 ∨ p%8 = c := by
  by_cases hpc : c = p
  · omega
  have hp' : c.Prime := by rcases hc with rfl | rfl <;> decide
  have hn : N ≠ 0 := by omega
  have hset : N.primeFactors = {c,p} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hp',hd,hn⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp,hdp,hn⟩
    · rw [hω,Finset.card_pair hpc]
  have he := Nat.prod_primeFactors_pow_factorization hn
  rw [hset,Finset.prod_insert (by simpa using hpc : c ∉ ({p} : Finset ℕ)),Finset.prod_singleton] at he
  exact residue h hc hs he

/-- The extra primes at the two neighbours occupy only two classes modulo eight. -/
theorem prime_filter (bound : H1) {b : ℕ} (h : 13 ≤ b) (hb : b % 12 = 1)
    (hl : (2*3^b-1).primeFactors.card = 2)
    (hr : (2*3^b+1).primeFactors.card = 2) :
    (∀ p : ℕ, p.Prime → p ∣ 2*3^b-1 → p%8 = 1 ∨ p%8 = 5) ∧
    (∀ p : ℕ, p.Prime → p ∣ 2*3^b+1 → p%8 = 1 ∨ p%8 = 7) := by
  let k := 6*(b/12)
  have hk : 6 ≤ k := by unfold k; omega
  have hh : 27 < (3:ℤ)^k := by
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hk
    norm_num at this
    omega
  have he : 2*3^b = 6*(3^k)^2 := by
    rw [←pow_mul,show b = k*2+1 by unfold k;omega,pow_succ]
    ring
  have hg : 2*3^b%280 = 6 := by
    have ht : 3^(12*(b/12))%280 = 1 := by
      rw [pow_mul,Nat.pow_mod,show 3^12%280 = 1 by decide,one_pow];decide
    have hb' : b = 12*(b/12)+1 := by omega
    calc
      _ = 2*(3^(12*(b/12))*3)%280 := by rw [←pow_succ,←hb']
      _ = _ := by rw [Nat.mul_mod, Nat.mul_mod (3^(12*(b/12))) 3,ht]
  have hns (c : ℤ) (hc : c = 5 ∨ c = 7) (t : ℕ)
      (heq : (2:ℤ)*3^b - c*t^2 = 6-c) : False := by
    have ee : (2:ℤ)*3^b = 6*(3^k)^2 := by exact_mod_cast he
    rw [ee] at heq
    have ht : (0:ℤ) < t := by
      by_contra! hle
      rw [show (t:ℤ) = 0 by omega] at heq
      rcases hc with rfl | rfl <;> nlinarith
    exact (not_le.mpr hh) (bound k c t hc ht heq)
  constructor
  · intro p hp hpd
    apply restrict_prime (c:=5) (by omega) (by decide) (by omega) _ hl hp hpd
    intro t ht
    apply hns 5 (by decide) t
    have h5 : 2*3^b = 5*t^2+1 := by omega
    have hz : (2:ℤ)*3^b = 5*(t:ℤ)^2+1 := by exact_mod_cast h5
    linarith
  · intro p hp hpd
    apply restrict_prime (c:=7) (by omega) (by decide) (by omega) _ hr hp hpd
    intro t ht
    have hz : (2:ℤ)*3^b+1 = 7*(t:ℤ)^2 := by exact_mod_cast ht
    apply hns 7 (by decide) t
    linarith

/- Each of the 17 rows supplies 77 proper divisors in increasing exponent order. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3600000 in
private theorem sieve : ∀ i : Fin 17, ∀ j : Fin 77,
    let b := 22573+12*(77*i.val+j.val)
    ∃ d : ℕ,
      1 < d ∧ d < b ∧
      (b%d=0 ∨ (2*3^(b-1)-1)%d=0 ∨ (2*3^(b-1)+1)%d=0 ∨
        ((3^b-1)/2)%d=0 ∨ (3^b-2)%d=0 ∨ ((3^b+1)/4)%d=0 ∨
        ((d = 11 ∨ d = 23 ∨ d = 53 ∨ d = 101 ∨ d = 191) ∧
        (((2*3^b-1)%d=0 ∧ d%8 ≠ 1 ∧ d%8 ≠ 5) ∨
         ((2*3^b+1)%d=0 ∧ d%8 ≠ 1 ∧ d%8 ≠ 7)))) := by
  have H : ∀ i : Fin 17, ∀ j : Fin 77,
      let b := 22573+12*(77*i.val+j.val)
      let divisors : List (List ℕ) :=
        [[11, 5, 19, 11, 23, 13, 5, 31, 11, 37, 11, 5, 31, 7, 19, 23, 5, 19, 11, 43, 7, 5, 29, 11, 127, 89, 5, 7, 11, 19, 17, 5, 11, 11, 7, 19, 5, 23, 11, 23, 43, 5, 31, 11, 13, 29, 5, 17, 7, 19, 19, 5, 31, 11, 11, 7, 5, 13, 11, 19, 47, 5, 7, 11, 17, 11, 5, 31, 11, 7, 13, 5, 23, 11, 19, 43, 5],
          [19, 11, 43, 19, 5, 31, 7, 2089, 29, 5, 11, 11, 19, 7, 5, 19, 11, 23, 19, 5, 7, 11, 29, 107, 5, 31, 11, 7, 23, 5, 19, 11, 11, 19, 5, 31, 11, 23, 17, 5, 31, 7, 19, 11, 5, 13, 11, 43, 7, 5, 23, 11, 47, 431, 5, 7, 11, 19, 13, 5, 19, 11, 7, 19, 5, 11, 11, 19, 41, 5, 23, 11, 17, 127, 5, 19, 7],
          [101, 19, 5, 31, 11, 43, 7, 5, 29, 11, 11, 43, 5, 7, 11, 23, 19, 5, 31, 11, 7, 11, 5, 31, 11, 19, 23, 5, 19, 11, 53, 19, 5, 13, 7, 3343, 29, 5, 31, 11, 19, 7, 5, 11, 11, 109, 13, 5, 7, 11, 23, 1777, 5, 31, 11, 7, 23, 5, 19, 11, 31, 19, 5, 17, 11, 11, 19, 5, 31, 7, 19, 29, 5, 19, 11, 43, 7],
          [5, 29, 11, 17, 23, 5, 7, 11, 13, 131, 5, 19, 11, 7, 19, 5, 31, 11, 59, 43, 5, 11, 11, 19, 53, 5, 19, 7, 23, 19, 5, 31, 11, 43, 7, 5, 29, 11, 19, 23, 5, 7, 11, 11, 19, 5, 19, 11, 7, 11, 5, 31, 11, 19, 11, 5, 19, 11, 251, 19, 5, 23, 7, 43, 29, 5, 31, 11, 19, 7, 5, 17, 11, 13, 19, 5, 7],
          [11, 29, 601, 5, 23, 11, 7, 19, 5, 13, 11, 17, 19, 5, 31, 11, 47, 23, 5, 31, 7, 11, 13, 5, 19, 11, 19, 7, 5, 29, 11, 47, 11, 5, 7, 11, 19, 23, 5, 19, 11, 7, 19, 5, 31, 11, 71, 43, 5, 31, 11, 19, 83, 5, 11, 7, 29, 19, 5, 23, 11, 13, 7, 5, 19, 11, 19, 233, 5, 7, 11, 29, 19, 5, 13, 11, 7],
          [47, 5, 17, 11, 19, 43, 5, 19, 11, 23, 11, 5, 31, 7, 23, 23, 5, 23, 11, 17, 7, 5, 19, 11, 263, 19, 5, 7, 11, 29, 59, 5, 11, 11, 7, 53, 5, 19, 11, 23, 19, 5, 31, 11, 19, 499, 5, 31, 7, 13, 23, 5, 19, 11, 11, 7, 5, 29, 11, 23, 103, 5, 7, 11, 19, 11, 5, 19, 11, 7, 17, 5, 23, 11, 71, 13, 5],
          [31, 11, 19, 47, 5, 19, 7, 167, 19, 5, 11, 11, 43, 7, 5, 23, 11, 19, 29, 5, 7, 11, 29, 19, 5, 31, 11, 7, 23, 5, 31, 11, 11, 43, 5, 19, 11, 13, 19, 5, 31, 7, 101, 11, 5, 31, 11, 19, 7, 5, 13, 11, 41, 19, 5, 7, 11, 29, 47, 5, 31, 11, 7, 13, 5, 11, 11, 71, 19, 5, 23, 11, 23, 79, 5, 31, 7],
          [19, 17, 5, 19, 11, 43, 7, 5, 29, 11, 11, 311, 5, 7, 11, 19, 23, 5, 17, 11, 7, 11, 5, 19, 11, 13, 23, 5, 23, 11, 19, 67, 5, 19, 7, 17, 19, 5, 13, 11, 43, 7, 5, 11, 11, 19, 101, 5, 7, 11, 23, 13, 5, 31, 11, 7, 43, 5, 31, 11, 19, 19, 5, 19, 11, 11, 19, 5, 31, 7, 23, 29, 5, 31, 11, 19, 7],
          [5, 19, 11, 19, 19, 5, 7, 11, 23, 17, 5, 31, 11, 7, 107, 5, 19, 11, 71, 19, 5, 11, 11, 599, 647, 5, 13, 7, 19, 29, 5, 19, 11, 43, 7, 5, 29, 11, 29, 13, 5, 7, 11, 11, 269, 5, 19, 11, 7, 19, 5, 31, 11, 71, 11, 5, 31, 11, 19, 23, 5, 19, 7, 31, 19, 5, 31, 11, 43, 7, 5, 29, 11, 19, 11, 5, 7],
          [11, 13, 19, 5, 23, 11, 7, 47, 5, 31, 11, 19, 43, 5, 13, 11, 191, 17, 5, 29, 7, 11, 29, 5, 31, 11, 19, 7, 5, 19, 11, 43, 11, 5, 7, 11, 29, 23, 5, 23, 11, 7, 601, 5, 19, 11, 23, 19, 5, 31, 11, 17, 11, 5, 11, 7, 19, 29, 5, 19, 11, 23, 7, 5, 29, 11, 13, 41, 5, 7, 11, 19, 23, 5, 19, 11, 7],
          [19, 5, 13, 11, 23, 43, 5, 31, 11, 19, 11, 5, 19, 7, 1559, 13, 5, 23, 11, 43, 7, 5, 29, 11, 19, 17, 5, 7, 11, 29, 19, 5, 11, 11, 7, 179, 5, 23, 11, 19, 43, 5, 17, 11, 53, 19, 5, 31, 7, 47, 23, 5, 31, 11, 11, 7, 5, 19, 11, 17, 19, 5, 7, 11, 29, 11, 5, 13, 11, 7, 23, 5, 19, 11, 53, 19, 5],
          [19, 11, 181, 13, 5, 31, 7, 19, 29, 5, 11, 11, 43, 7, 5, 23, 11, 23, 31, 5, 7, 11, 19, 1129, 5, 19, 11, 7, 19, 5, 23, 11, 11, 17, 5, 31, 11, 19, 19, 5, 19, 7, 13, 11, 5, 31, 11, 43, 7, 5, 17, 11, 19, 23, 5, 7, 11, 19, 19, 5, 31, 11, 7, 601, 5, 11, 11, 17, 13, 5, 19, 11, 23, 19, 5, 31, 7],
          [41, 29, 5, 31, 11, 19, 7, 5, 19, 11, 11, 19, 5, 7, 11, 23, 97, 5, 19, 11, 7, 11, 5, 19, 11, 71, 19, 5, 23, 11, 13, 131, 5, 31, 7, 19, 29, 5, 19, 11, 43, 7, 5, 11, 11, 23, 53, 5, 7, 11, 19, 83, 5, 19, 11, 7, 13, 5, 17, 11, 71, 23, 5, 31, 11, 11, 127, 5, 19, 7, 23, 19, 5, 31, 11, 17, 7],
          [5, 29, 11, 19, 23, 5, 7, 11, 29, 19, 5, 31, 11, 7, 23, 5, 31, 11, 13, 31, 5, 11, 11, 71, 19, 5, 23, 7, 23, 29, 5, 13, 11, 19, 7, 5, 19, 11, 67, 19, 5, 7, 11, 11, 13, 5, 31, 11, 7, 17, 5, 19, 11, 71, 11, 5, 31, 11, 257, 23, 5, 23, 7, 19, 29, 5, 17, 11, 43, 7, 5, 29, 11, 53, 19, 5, 7],
          [11, 19, 11, 5, 19, 11, 7, 19, 5, 31, 11, 29, 43, 5, 31, 11, 19, 23, 5, 13, 7, 11, 19, 5, 31, 11, 23, 7, 5, 23, 11, 19, 11, 5, 7, 11, 29, 19, 5, 23, 11, 7, 2833, 5, 31, 11, 19, 43, 5, 19, 11, 41, 19, 5, 11, 7, 97, 17, 5, 23, 11, 19, 7, 5, 19, 11, 31, 19, 5, 7, 11, 13, 23, 5, 17, 11, 7],
          [257, 5, 19, 11, 23, 19, 5, 13, 11, 47, 11, 5, 31, 7, 17, 19, 5, 19, 11, 43, 7, 5, 29, 11, 127, 83, 5, 7, 11, 19, 601, 5, 11, 11, 7, 19, 5, 23, 11, 23, 43, 5, 31, 11, 19, 127, 5, 19, 7, 53, 19, 5, 31, 11, 11, 7, 5, 29, 11, 13, 53, 5, 7, 11, 29, 11, 5, 23, 11, 7, 23, 5, 13, 11, 19, 37, 5],
          [19, 11, 29, 19, 5, 17, 7, 1627, 13, 5, 11, 11, 19, 7, 5, 19, 11, 23, 19, 5, 7, 11, 17, 311, 5, 31, 11, 7, 23, 5, 19, 11, 11, 19, 5, 31, 11, 23, 659, 5, 31, 7, 19, 11, 5, 19, 11, 13, 7, 5, 23, 11, 19, 601, 5, 7, 11, 19, 283, 5, 13, 11, 7, 19, 5, 11, 11, 31, 43, 5, 23, 11, 19, 13, 5, 19, 7]]
      let d := ((divisors[i.val]?.getD [])[j.val]?.getD 0)
      1 < d ∧ d < b ∧
      (b%d=0 ∨ (2*3^(b-1)-1)%d=0 ∨ (2*3^(b-1)+1)%d=0 ∨
        ((3^b-1)/2)%d=0 ∨ (3^b-2)%d=0 ∨ ((3^b+1)/4)%d=0 ∨
        ((d = 11 ∨ d = 23 ∨ d = 53 ∨ d = 101 ∨ d = 191) ∧
        (((2*3^b-1)%d=0 ∧ d%8 ≠ 1 ∧ d%8 ≠ 5) ∨
         ((2*3^b+1)%d=0 ∧ d%8 ≠ 1 ∧ d%8 ≠ 7)))) := by
    decide +kernel
  intro i j
  exact ⟨_,H i j⟩

theorem cutoff (bound : H1) {b : ℕ} (h : 22573 ≤ b) (pb : b.Prime) (hb : b%12=1)
    (pm : (2*3^(b-1)-1).Prime) (pp : (2*3^(b-1)+1).Prime)
    (p2 : ((3^b-1)/2).Prime) (pc : (3^b-2).Prime) (p4 : ((3^b+1)/4).Prime)
    (hl : (2*3^b-1).primeFactors.card = 2)
    (hr : (2*3^b+1).primeFactors.card = 2) : 38281 ≤ b := by
  by_contra! hsmall
  let i : Fin 17 := ⟨((b-22573)/12)/77,by omega⟩
  let j : Fin 77 := ⟨((b-22573)/12)%77,by omega⟩
  have he : 22573+12*(77*i.val+j.val) = b := by dsimp [i,j];omega
  have cert := sieve i j
  dsimp only at cert
  rw [he] at cert
  obtain ⟨d,hd⟩ := cert
  have hg (n : ℕ) : n < 3^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have hh := hg (b-2)
  have he1 : 3^(b-1) = 3^(b-2)*3 := by rw [←pow_succ, show b-2+1 = b-1 by omega]
  have he2 : 3^b = 3^(b-1)*3 := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  obtain ⟨hd,hdb,hcase⟩ := hd
  have nondiv {n : ℕ} (hp : n.Prime) (hs : d < n) (hz : n%d = 0) : False := by
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  rcases hcase with z|z|z|z|z|z|⟨hc,z⟩
  · exact nondiv pb hdb z
  · exact nondiv pm (by omega) z
  · exact nondiv pp (by omega) z
  · exact nondiv p2 (by omega) z
  · exact nondiv pc (by omega) z
  · exact nondiv p4 (by omega) z
  · have hp : d.Prime := by rcases hc with rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨hleft,hright⟩ := prime_filter bound (by omega) hb hl hr
    rcases z with ⟨hdiv,hn,hn'⟩ | ⟨hdiv,hn,hn'⟩
    · exact (hleft d hp (Nat.dvd_of_mod_eq_zero hdiv)).elim hn hn'
    · exact (hright d hp (Nat.dvd_of_mod_eq_zero hdiv)).elim hn hn'

set_option maxHeartbeats 1500000 in
private theorem table : ∀ i : Fin 105, let r := 12*i.val+1; let t := 3^(r-1)
    r%5 ≠ 0 → r%7 ≠ 0 →
    2*t%11 ≠ 10 → 2*t%43 ≠ 42 → 2*t%31 ≠ 1 → 2*t%127 ≠ 1 →
    3*t%19 ≠ 2 → 3*t%29 ≠ 2 → 6*t%11 ≠ 10 → 6*t%29 ≠ 28 →
    r=1 ∨ r=481 ∨ r=841 ∨ r=901 ∨ r=1021 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem five_classes {b : ℕ} (h : 22573 ≤ b) (pb : b.Prime) (hb : b%12=1)
    (pm : (2*3^(b-1)-1).Prime) (pp : (2*3^(b-1)+1).Prime)
    (pc : (3^b-2).Prime)
    (u : ∀ p : ℕ, p.Prime → p ∣ 2*3^b+1 → p%8=1 ∨ p%8=7) :
    b%1260=1 ∨ b%1260=481 ∨ b%1260=841 ∨ b%1260=901 ∨ b%1260=1021 := by
  let r := b%1260
  have hr : r%12=1 := by unfold r;omega
  have hl : r < 1260 := by unfold r;omega
  have e : b-1=1260*(b/1260)+(r-1) := by unfold r;omega
  have rep (d c : ℕ) (H : 3^1260 ≡ 1 [MOD d]) :
      c*3^(r-1)%d=c*3^(b-1)%d := by
    have hc := (((H.pow (b/1260)).mul_right (3^(r-1))).mul_left c).symm
    rw [←pow_mul,←pow_add,one_pow,one_mul,←e] at hc
    exact hc
  have T := table ⟨r/12,by omega⟩
  dsimp only at T
  rw [show 12*(r/12)+1=r by omega] at T
  have hg (n : ℕ) : n < 3^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ];omega
  have hh := hg (b-1)
  have he2 : 3^b=3*3^(b-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤b)]
  have he6 : 2*3^b=6*3^(b-1) := by omega
  apply T
  · intro ht
    have H := (Nat.dvd_prime pb).mp (show 5 ∣ b by unfold r at ht; omega)
    omega
  · intro ht
    have H := (Nat.dvd_prime pb).mp (show 7 ∣ b by unfold r at ht;omega)
    omega
  · rw [rep 11 2 (by decide +kernel)]
    intro ht
    have := (Nat.dvd_prime pp).mp (show 11 ∣ 2*3^(b-1)+1 by omega)
    omega
  · rw [rep 43 2 (by decide +kernel)]
    intro ht
    have := (Nat.dvd_prime pp).mp (show 43 ∣ 2*3^(b-1)+1 by omega)
    omega
  · rw [rep 31 2 (by decide +kernel)]
    intro ht
    have := (Nat.dvd_prime pm).mp (show 31 ∣ 2*3^(b-1)-1 by omega)
    omega
  · rw [rep 127 2 (by decide +kernel)]
    intro ht
    have := (Nat.dvd_prime pm).mp (show 127 ∣ 2*3^(b-1)-1 by omega)
    omega
  · rw [rep 19 3 (by decide +kernel)]
    intro ht
    have := (Nat.dvd_prime pc).mp (show 19 ∣ 3^b-2 by omega)
    omega
  · rw [rep 29 3 (by decide +kernel)]
    intro ht
    have := (Nat.dvd_prime pc).mp (show 29 ∣ 3^b-2 by omega)
    omega
  · rw [rep 11 6 (by decide +kernel)]
    intro ht
    have := u 11 (by decide) (by omega)
    norm_num at this
  · rw [rep 29 6 (by decide +kernel)]
    intro ht
    have := u 29 (by decide) (by omega)
    norm_num at this

theorem main : H1 → H2 → OMA.R_oeis_a064709_R3_H2_R1.H1 := by
  intro bound tail b h pb hb pm pp p2 pc p4
  by_cases L : (2*3^b-1).primeFactors.card=2
  · by_cases R : (2*3^b+1).primeFactors.card=2
    · obtain ⟨hl,hr⟩ := prime_filter bound (by omega) hb L R
      exact Or.inl (tail b (cutoff bound h pb hb pm pp p2 pc p4 L R) pb hb
        (five_classes h pb hb pm pp pc hr) pm pp p2 pc p4 L R hl hr)
    · exact Or.inr (Or.inr R)
  · exact Or.inr (Or.inl L)

end OMA.R_oeis_a064709_R3_H2_R1_H1_R1


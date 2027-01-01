import OMAReductions.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1

/-!
A finite sieve for the minimum in A309781. The upper bound uses 2,11,13
and a pool of 301 primes congruent to 1 modulo 15. A possible repeated
prime r must resist every exchange of a copy of r for a smaller product
on the same support. The tests only use residues at omitted primes.
-/

namespace OMA.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a309781

/-- Construct a competitor of controlled size. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 303 → ∃ m : ℕ,
    m ≤ 286 * 22051^(n-2) ∧ Even m ∧ (oddPF m).card = n ∧ ∀ p ∈ oddPF m, Good m p

/-- The prime-residue criterion and the obstruction to cheaper exchanges. -/
def H2 : Prop :=
  (∀ m : ℕ, Even m → ((∀ p ∈ oddPF m, Good m p) ↔
    (∀ p ∈ oddPF m, ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ ¬ q ∣ m ∧ m % q = p % q))) ∧
  (∀ m : ℕ, 0 < m → Even m →
    (∀ t : ℕ, t < m → Even t → oddPF t = oddPF m → ¬ (∀ p ∈ oddPF t, Good t p)) →
    ∀ r ∈ m.primeFactors, r*r ∣ m →
      ∀ c : ℕ, 0 < c → c < r → c.primeFactors ⊆ m.primeFactors →
        ∃ p ∈ oddPF m, ∀ q : ℕ, q.Prime → 2 < q → q < p → ¬ q ∣ m →
          (c*m) % q ≠ (r*p) % q)

/-- Remaining bounded search among supports with a failed exchange for
every cheaper multiplier. It suffices to exhibit a cheaper cover. -/
def H3 : Prop := ∀ n m : ℕ, 153 < n → n ≤ 303 → 0 < m → m ≤ 286 * 22051^(n-2) →
    Even m → (oddPF m).card = n →
    (∀ p ∈ oddPF m, ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ ¬ q ∣ m ∧ m % q = p % q) →
    (∃ r ∈ m.primeFactors, r*r ∣ m) →
    (∀ r ∈ m.primeFactors, r*r ∣ m →
      ∀ c : ℕ, 0 < c → c < r → c.primeFactors ⊆ m.primeFactors →
        ∃ p ∈ oddPF m, ∀ q : ℕ, q.Prime → 2 < q → q < p → ¬ q ∣ m →
          (c*m) % q ≠ (r*p) % q) →
    ∃ t : ℕ, t < m ∧ Even t ∧ (oddPF t).card = n ∧ (∀ p ∈ oddPF t, ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ ¬ q ∣ t ∧ t % q = p % q)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n hn _ hu
  let S := {m : ℕ | Even m ∧ (oddPF m).card = n ∧ ∀ p ∈ oddPF m, Good m p}
  obtain ⟨b,hb,he,hc,hg⟩ := h₁ n (by omega) hu
  have hmem : b ∈ S := ⟨he,hc,hg⟩
  let m := a n
  have hm : m ∈ S := Nat.sInf_mem ⟨b,hmem⟩
  have least (t) (ht : t ∈ S) : m ≤ t := Nat.sInf_le ht
  obtain ⟨me,mc,mg⟩ := hm
  have mp : 0 < m := by
    by_contra! hz
    rw [show m = 0 by omega] at mc
    simp [oddPF] at mc
    omega
  change Squarefree m
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hd
  have hrm : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hr,(dvd_mul_right r r).trans hd,mp.ne'⟩
  have obs := h₂.2 m mp me (by
    intro t ht het heq hgt
    exact ht.not_ge (least t ⟨het,by rw [heq,mc],hgt⟩))
  obtain ⟨t,ht,het,hct,hgt⟩ := h₃ n m hn hu mp ((least b hmem).trans hb)
    me mc ((h₂.1 m me).mp mg) ⟨r,hrm,hd⟩ obs
  exact ht.not_ge (least t ⟨het,hct,(h₂.1 t het).mpr hgt⟩)

end OMA.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1

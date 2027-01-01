import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1
import Mathlib

/-!
# Short gaps below a factorial

A power of a prime larger than N cannot have a composite gap in
[1, N²] below N!. If the exponent is even, the gap is 7 modulo 8,
so it is prime. Quadratic reciprocity would then make every small
prime a square modulo the gap, contradicting a short product
decomposition of the gap. This leaves small bases and odd powers.
-/

namespace OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (N q : ℕ) [Fact q.Prime], q % 8 = 7 → q ≤ N ^ 2 →
    ∃ r : ℕ, r.Prime ∧ r ≤ N ∧ r < q ∧ legendreSym q r ≠ 1

def H2 : Prop :=
  ∀ (N q y : ℕ) [Fact q.Prime], q % 8 = 7 → y ^ 2 + q = N.factorial →
    ∀ r : ℕ, r.Prime → r ≤ N → r < q → legendreSym q r = 1

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    ∀ p k : ℕ, p.Prime → p ≤ N → 2 ≤ k → p ^ k ≤ N.factorial →
      p ^ k + N ^ 2 < N.factorial

def H4 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    ∀ p k d : ℕ, p.Prime → N < p → 3 ≤ k → k % 2 = 1 →
      d ≤ N ^ 2 → (d = 1 ∨ (d.Prime ∧ N < d)) → p ^ k + d ≠ N.factorial

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a108519_R1_H2_R1_H2_R1.H1 := by
  intro hnres hres hsm hodd n hn hn' hn2 N p k hp hk hle
  have hN : 100 ≤ N := by
    change 10 ^ 2 ≤ 10 ^ n
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_cases ps : p ≤ N
  · exact hsm n hn hn' hn2 p k hp ps hk hle
  by_contra! hf
  let d := N.factorial - p ^ k
  have hd : p ^ k + d = N.factorial := by unfold d; omega
  have du : d ≤ N ^ 2 := by unfold d; omega
  have no : ∀ r : ℕ, r.Prime → r ≤ N → ¬ r ∣ d := by
    intro r hr hrN hrd
    have hpow : r ∣ p ^ k := (Nat.dvd_add_left hrd).mp
      (by rw [hd]; exact Nat.dvd_factorial hr.pos hrN)
    have := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hpow)
    omega
  have dp : 0 < d := Nat.pos_of_ne_zero (by
    intro he
    exact no 2 Nat.prime_two (by omega) (by rw [he]; exact dvd_zero 2))
  have shape : d = 1 ∨ (d.Prime ∧ N < d) := by
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    have hmf : N < d.minFac := lt_of_not_ge (fun hm =>
      no _ (Nat.minFac_prime hd1) hm (Nat.minFac_dvd d))
    have pd : d.Prime := by
      by_contra h
      have := Nat.minFac_sq_le_self dp h
      nlinarith
    exact Or.inr ⟨pd,lt_of_not_ge (fun h => no d pd h (dvd_refl _))⟩
  by_cases hke : k % 2 = 0
  · let y := p ^ (k / 2)
    have hy : y ^ 2 + d = N.factorial := by
      unfold y
      rw [← pow_mul, show k / 2 * 2 = k by omega, hd]
    have hyodd : Odd y := (hp.eq_two_or_odd'.resolve_left (by omega)).pow
    have hy8 : y ^ 2 % 8 = 1 := by
      obtain ⟨t,ht⟩ := hyodd
      rw [Nat.pow_mod]
      have hlt := Nat.mod_lt y (by decide : 0 < 8)
      interval_cases h : y % 8 <;> first | rfl | omega
    have hd8 : d % 8 = 7 := by
      have hdiv : 8 ∣ N.factorial := Nat.dvd_factorial (by decide) (by omega)
      omega
    obtain ⟨prd,_⟩ := shape.resolve_left (by omega)
    let : Fact d.Prime := ⟨prd⟩
    obtain ⟨r,hr,hrN,hrd,hrn⟩ := hnres N d hd8 du
    exact hrn (hres N d y hd8 hy r hr hrN hrd)
  · exact hodd n hn hn' hn2 p k d hp (by omega) (by omega) (by omega) du shape hd

end OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1

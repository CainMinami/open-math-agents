import OMAReductions.R_OeisA219791_conjecture_2_R1_H2_R1

/-!
Expand each roughness test by Möbius inversion, then interchange
the order of summation. On cube-root survivors the sign of the
Möbius function distinguishes primes from products of two distinct
primes. The remaining estimate compares two sums over moduli, using
the same divisibility conditions on the polynomial values.
-/

namespace OMA.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ k m j : ℕ, 0 < k → 4 ≤ m → j ∈ Icc 1 (m/2) →
    let x := (4 * j * (m-j))^(2^k) + 1
    x < x.minFac^3 → moebius x = if x.Prime then (-1 : ℤ) else 1

def H2 : Prop :=
  ∀ x r : ℕ, 1 < x → r ≠ 0 →
    (∑ d ∈ (Nat.gcd x (Nat.nthRoot r x).factorial).divisors, moebius d) =
      if x < x.minFac^r then (1 : ℤ) else 0

def H3 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℤ) (r : ℕ), (∀ j ∈ s, 1 < f j) →
    (∑ j ∈ s, w j * ∑ d ∈ (Nat.gcd (f j) (Nat.nthRoot r (f j)).factorial).divisors, moebius d) =
    ∑ d ∈ Icc 1 (s.sup f), moebius d *
      ∑ j ∈ s.filter (fun j => d ∣ f j ∧ d ∣ (Nat.nthRoot r (f j)).factorial), w j

def H4 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ M : ℕ, ∀ m ≥ M,
    let f := fun j : ℕ => (4 * j * (m-j))^(2^k) + 1
    let s := Icc 1 (m/2)
    let S := fun r d : ℕ => s.filter fun j =>
      d ∣ f j ∧ d ∣ (Nat.nthRoot r (f j)).factorial
    (∑ d ∈ Icc 1 (s.sup f), moebius d *
      ∑ j ∈ S 3 d, (1 + moebius (f j))) ≤
    ∑ d ∈ Icc 1 (s.sup f), moebius d * ((S 4 d).card : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA219791_conjecture_2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ k hk
  obtain ⟨M,hM⟩ := h₄ k hk
  refine ⟨max M 4, ?_⟩
  intro m hm
  let f := fun j : ℕ => (4 * j * (m-j))^(2^k) + 1
  let s := Icc 1 (m/2)
  have hf : ∀ j ∈ s, 1 < f j := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have hj' : 0 < m - j := by omega
    have hjp : 0 < j := hl
    unfold f
    exact Nat.lt_add_of_pos_left (by positivity)
  have h : (∑ j ∈ s, (1 + moebius (f j)) *
        ∑ d ∈ (Nat.gcd (f j) (Nat.nthRoot 3 (f j)).factorial).divisors, moebius d) ≤
      ∑ j ∈ s, (1 : ℤ) *
        ∑ d ∈ (Nat.gcd (f j) (Nat.nthRoot 4 (f j)).factorial).divisors, moebius d := by
    rw [h₃ s f (fun j => 1 + moebius (f j)) 3 hf, h₃ s f (fun _ => 1) 4 hf]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hM m (by omega)
  let b := fun j => f j < (f j).minFac ^ 3 ∧ ¬(f j).Prime
  let c := fun j => f j < (f j).minFac ^ 4
  have h' : (2 : ℤ) * ((s.filter b).card : ℤ) ≤ ((s.filter c).card : ℤ) := by
    rw [← Finset.sum_boole, ← Finset.sum_boole, Finset.mul_sum]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (h.trans (le_of_eq (Finset.sum_congr rfl ?_)))
    · intro j hj
      rw [h₂ _ 3 (hf j hj) (by decide)]
      by_cases ht : f j < (f j).minFac^3
      · have hp : moebius (f j) = if (f j).Prime then (-1 : ℤ) else 1 :=
          h₁ k m j hk (by omega) hj ht
        by_cases hpr : (f j).Prime <;> simp [ht, hp, hpr]
      · simp [ht]
    · intro j hj
      rw [h₂ _ 4 (hf j hj) (by decide), one_mul]
  change 2 * (s.filter b).card ≤ (s.filter c).card
  exact_mod_cast h'

end OMA.R_OeisA219791_conjecture_2_R1_H2_R1_H1_R1

import OMAStatements.S_mse_4644698

-- Credit: @thatoneguy006
-- Source: https://math.stackexchange.com/questions/4644698
-- A four-factor sieve on the smaller summand. The lower endpoint keeps
-- the four potential primes above the cutoff. Handle 108 separately.

namespace OMA.R_mse_4644698_R2

open OMA.S_mse_4644698 Finset

/-- Detect the two primes together when both are above the sieve cutoff. -/
def H1 : Prop :=
  ∀ x a : ℕ, x.sqrt + 2 ≤ a → a < x →
    Nat.Coprime x.sqrt.factorial ((a-1)*(a+1)) → IsTwinAvg a

/-- A pointwise Möbius weight, including when the value being tested is zero. -/
def H2 : Prop :=
  ∀ m D : ℕ, 0 < D →
    (∑ d ∈ (m.gcd D).divisors, ArithmeticFunction.moebius d) =
      if Nat.Coprime D m then (1 : ℤ) else 0

/-- Reorganize residue counts by input, for arbitrary finite samples. -/
def H3 : Prop :=
  ∀ (D : ℕ) (S : Finset ℕ) (F : ℕ → ℕ), 0 < D →
    (∑ d ∈ D.divisors, ArithmeticFunction.moebius d *
      ((S.filter fun a => d ∣ F a).card : ℤ)) =
    ∑ a ∈ S, ∑ d ∈ ((F a).gcd D).divisors, ArithmeticFunction.moebius d

/-- Open positivity question expressed using only divisibility counts. -/
def H4 : Prop :=
  ∀ x : ℕ, 6 < x → IsTwinAvg x → x ≠ 108 →
    let S := Icc (x.sqrt + 2) (x/2)
    let F := fun a : ℕ => ((a-1)*(a+1))*((x-a-1)*(x-a+1))
    0 < ∑ d ∈ x.sqrt.factorial.divisors, ArithmeticFunction.moebius d *
      ((S.filter fun a => d ∣ F a).card : ℤ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_4644698.main := by
  intro twin indicator swap positive x hx ht
  by_cases e : x = 108
  · subst x
    exact ⟨6, 102, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      by decide, by decide, rfl⟩
  let S := Icc (x.sqrt + 2) (x/2)
  let D := x.sqrt.factorial
  let F := fun a : ℕ => ((a-1)*(a+1))*((x-a-1)*(x-a+1))
  have hd : 0 < D := Nat.factorial_pos _
  have pos : 0 < ∑ d ∈ D.divisors, ArithmeticFunction.moebius d *
      ((S.filter fun a => d ∣ F a).card : ℤ) := positive x hx ht e
  rw [swap D S F hd] at pos
  obtain ⟨a, ha, clean⟩ : ∃ a ∈ S, Nat.Coprime D (F a) := by
    by_contra! bad
    apply (ne_of_gt pos)
    apply Finset.sum_eq_zero
    intro a ha
    rw [indicator (F a) D hd, if_neg (bad a ha)]
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp ha
  unfold F at clean
  obtain ⟨left, right⟩ := Nat.coprime_mul_iff_right.mp clean
  exact ⟨a, x-a, twin x a lo (by omega) left,
    twin x (x-a) (by omega) (by omega) right, by omega, by omega, by omega⟩

end OMA.R_mse_4644698_R2

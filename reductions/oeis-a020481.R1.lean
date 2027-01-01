import OMAStatements.S_oeis_a020481

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A020481 (Jon Perry, 29 April 2014)
-- Statement by @EmircanEsen.

/-!
# A short Goldbach convolution and the cost of proper prime powers

The first hypothesis is a conjectural lower bound on a von Mangoldt
convolution. It allows prime powers on *both* sides. Their treatment is
asymmetric because the second argument lies in a short interval near 2n.

This is a sufficient criterion. It would give an actual prime pair with
the smaller prime at most √n for every sufficiently large n. The argument
does not use the value of the least prime when the search set is empty.
-/

namespace OMA.R_oeis_a020481_R1
open Filter Finset ArithmeticFunction OMA.S_oeis_a020481
open scoped Classical

/-- Uniform positive lower bound on the weighted short convolution. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    δ * Real.sqrt n ≤ ∑ m ∈ Icc 1 n.sqrt, vonMangoldt m * vonMangoldt (2*n-m)

/-- For each exponent at least two there are at most √x bases. -/
def H2 : Prop :=
  ∀ x : ℕ, ((Icc 1 x).filter fun m => IsPrimePow m ∧ ¬ m.Prime).card ≤
    x.sqrt * Nat.log 2 x

/-- On the complementary side, the spacing of consecutive powers
permits at most one base per exponent in the whole interval. -/
def H3 : Prop :=
  ∀ n : ℕ, ((Icc 1 n.sqrt).filter fun m =>
    IsPrimePow (2*n-m) ∧ ¬ (2*n-m).Prime).card ≤ Nat.log 2 (2*n)

/-- Even with the maximum logarithmic weights the resulting error is
little-o of √n. This estimate uses no facts about primes. -/
def H4 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ((n.sqrt.sqrt * Nat.log 2 n.sqrt + Nat.log 2 (2*n) : ℕ) : ℝ) *
      (Real.log (2*n : ℕ))^2 < δ * Real.sqrt n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a020481.main := by
  rintro ⟨δ, hδ, hsum⟩ hleft hright hsmall
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [hsum, hsmall δ hδ, eventually_ge_atTop 1] with n lower upper hn
  let S := Icc 1 n.sqrt
  let A := S.filter fun m => IsPrimePow m ∧ ¬ m.Prime
  let B := S.filter fun m => IsPrimePow (2*n-m) ∧ ¬ (2*n-m).Prime
  let W (m : ℕ) := vonMangoldt m * vonMangoldt (2*n-m)
  let L := Real.log (2*n : ℕ)
  have sub : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have size : (A ∪ B).card ≤ n.sqrt.sqrt * Nat.log 2 n.sqrt + Nat.log 2 (2*n) :=
    (card_union_le A B).trans (Nat.add_le_add (hleft n.sqrt) (hright n))
  have wt (q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ 2*n) : vonMangoldt q ≤ L := by
    have pos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    exact vonMangoldt_le_log.trans (Real.log_le_log pos (by exact_mod_cast hqn))
  have smallSum : (∑ m ∈ A ∪ B, W m) < δ * Real.sqrt n := by
    calc
      _ ≤ ∑ _m ∈ A ∪ B, L^2 := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hm1, hms⟩ := mem_Icc.mp (sub hm)
        have hmn := hms.trans (Nat.sqrt_le_self n)
        have hl : 0 ≤ L := vonMangoldt_nonneg.trans (wt m hm1 (by omega))
        rw [sq]
        exact mul_le_mul (wt m hm1 (by omega)) (wt (2*n-m) (by omega) (by omega))
          vonMangoldt_nonneg hl
      _ = ((A ∪ B).card : ℝ) * L^2 := by simp
      _ ≤ ((n.sqrt.sqrt * Nat.log 2 n.sqrt + Nat.log 2 (2*n) : ℕ) : ℝ) * L^2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size) (sq_nonneg L)
      _ < _ := upper
  have pair : ∃ m ∈ S, m.Prime ∧ (2*n-m).Prime := by
    by_contra bad
    have heq : (∑ m ∈ A ∪ B, W m) = ∑ m ∈ S, W m := by
      refine sum_subset sub ?_
      intro m hm hout
      by_cases hp : IsPrimePow m
      · by_cases hq : IsPrimePow (2*n-m)
        · have hmp : m.Prime := by
            by_contra h
            exact hout (mem_union_left _ (mem_filter.mpr ⟨hm, hp, h⟩))
          have hqp : (2*n-m).Prime := by
            by_contra h
            exact hout (mem_union_right _ (mem_filter.mpr ⟨hm, hq, h⟩))
          exact (bad ⟨m, hm, hmp, hqp⟩).elim
        · exact mul_eq_zero_of_right _ (vonMangoldt_eq_zero_iff.mpr hq)
      · exact mul_eq_zero_of_left (vonMangoldt_eq_zero_iff.mpr hp) _
    rw [heq] at smallSum
    exact (not_lt_of_ge lower) smallSum
  obtain ⟨m, hm, hp, hq⟩ := pair
  have ha : a n ≤ m := Nat.sInf_le (show m ∈ {p : ℕ | p.Prime ∧ (2*n-p).Prime} from ⟨hp,hq⟩)
  have hs := ha.trans (mem_Icc.mp hm).2
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg (a n) : 0 ≤ (a n : ℝ)),
    Real.norm_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
  exact le_trans (by exact_mod_cast hs : (a n : ℝ) ≤ (n.sqrt : ℝ)) Real.nat_sqrt_le_real_sqrt

end OMA.R_oeis_a020481_R1

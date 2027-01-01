import OMAReductions.R_oeis_a141779_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A141779
/-
Each distinct prime q among the first n with q ≡ -1 mod p supplies
at least one factor of p. In the tail we dispense with the exact sum
and use the rectangle n * (1 + qₙ). Thus the infinite hypotheses concern
only counts in residue classes, independent of divisibility of the sum.
The finite prefix uses the sum but no product or gcd. The two exceptions
to the distinct-witness test are discharged here by exact evaluation.
-/

namespace OMA.R_oeis_a141779_R1_H2_R1
open Finset

private theorem witnesses {n p : ℕ} (hp : p.Prime) (f : Fin n → ℕ)
    (hf : ∀ i, f i ≠ 0) :
    (univ.filter fun i => p ∣ f i).card ≤ (∏ i, f i).factorization p := by
  rw [Nat.factorization_prod_apply (fun i _ => hf i)]
  calc
    _ = ∑ _i ∈ univ.filter (fun i => p ∣ f i), 1 := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i => p ∣ f i), (f i).factorization p := by
      exact sum_le_sum fun i hi =>
        (hp.dvd_iff_one_le_factorization (hf i)).mp (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)

private theorem rectangle {n : ℕ} :
    (∑ i : Fin n, (1 + Nat.nth Nat.Prime i.val)) ≤
      n * (1 + Nat.nth Nat.Prime (n-1)) := by
  calc
    _ ≤ ∑ _i : Fin n, (1 + Nat.nth Nat.Prime (n-1)) := by
      apply sum_le_sum
      intro i _
      exact Nat.add_le_add_left (Nat.nth_monotone Nat.infinite_setOfPred_prime
        (show i.val ≤ n-1 by omega)) 1
    _ = _ := by simp

set_option maxHeartbeats 800000 in
private theorem exceptions (n : ℕ) (h : n = 5 ∨ n = 13) :
    let X := (∑ i : Fin n, (1 + Nat.nth Nat.Prime i.val)) - 1
    let P := ∏ i : Fin n, (1 + Nat.nth Nat.Prime i.val)
    X / X.gcd P ≤ 5 := by
  rcases h with rfl | rfl
  · have tab : ∀ i : Fin 5, Nat.nth Nat.Prime i.val = ![2,3,5,7,11] i := by
      intro i
      fin_cases i
      · exact Nat.nth_count (by decide : Nat.Prime 2)
      · exact Nat.nth_count (by decide : Nat.Prime 3)
      · exact Nat.nth_count (by decide : Nat.Prime 5)
      · exact Nat.nth_count (by decide : Nat.Prime 7)
      · exact Nat.nth_count (by decide : Nat.Prime 11)
    dsimp only
    simp_rw [tab]
    decide
  · have tab : ∀ i : Fin 13, Nat.nth Nat.Prime i.val = ![2,3,5,7,11,13,17,19,23,29,31,37,41] i := by
      intro i
      fin_cases i
      · exact Nat.nth_count (by decide : Nat.Prime 2)
      · exact Nat.nth_count (by decide : Nat.Prime 3)
      · exact Nat.nth_count (by decide : Nat.Prime 5)
      · exact Nat.nth_count (by decide : Nat.Prime 7)
      · exact Nat.nth_count (by decide : Nat.Prime 11)
      · exact Nat.nth_count (by decide : Nat.Prime 13)
      · exact Nat.nth_count (by decide : Nat.Prime 17)
      · exact Nat.nth_count (by decide : Nat.Prime 19)
      · exact Nat.nth_count (by decide : Nat.Prime 23)
      · exact Nat.nth_count (by decide : Nat.Prime 29)
      · exact Nat.nth_count (by decide : Nat.Prime 31)
      · exact Nat.nth_count (by decide : Nat.Prime 37)
      · exact Nat.nth_count (by decide : Nat.Prime 41)
    dsimp only
    simp_rw [tab]
    decide

/-- The finite prefix after removing the two small exceptions. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 1000 → n ≠ 5 → n ≠ 13 →
    let X := (∑ i : Fin n, (1 + Nat.nth Nat.Prime i.val)) - 1
    ∀ p : ℕ, p.Prime → p^3 ≤ X →
      X.factorization p ≤ (univ.filter fun i : Fin n => p ∣ 1 + Nat.nth Nat.Prime i.val).card

/-- Three distinct witnesses in the largest range of moduli. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → ∀ p : ℕ, p.Prime →
    p^3 < n * (1 + Nat.nth Nat.Prime (n-1)) →
      3 ≤ (univ.filter fun i : Fin n => p ∣ 1 + Nat.nth Nat.Prime i.val).card

/-- Higher multiplicities require only the smaller ranges of moduli. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → ∀ p : ℕ, p.Prime → ∀ k : ℕ, 4 ≤ k →
    p^k < n * (1 + Nat.nth Nat.Prime (n-1)) →
      k ≤ (univ.filter fun i : Fin n => p ∣ 1 + Nat.nth Nat.Prime i.val).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a141779_R1.H2 := by
  intro small cubic higher n hn
  let X := (∑ i : Fin n, (1 + Nat.nth Nat.Prime i.val)) - 1
  let P := ∏ i : Fin n, (1 + Nat.nth Nat.Prime i.val)
  change 5 < X / X.gcd P → ∀ p : ℕ, p.Prime → p^3 ≤ X → X.factorization p ≤ P.factorization p
  intro h p hp hc
  by_cases he : n = 5 ∨ n = 13
  · exact (not_lt_of_ge (exceptions n he) h).elim
  refine le_trans ?_ (witnesses hp (fun i : Fin n => 1 + Nat.nth Nat.Prime i.val)
    (fun _ => by omega))
  by_cases hn' : n < 1000
  · exact small n hn hn' (by omega) (by omega) p hp hc
  have large : 1000 ≤ n := by omega
  have hx : 0 < X := lt_of_lt_of_le (pow_pos hp.pos 3) hc
  have bound : X < n * (1 + Nat.nth Nat.Prime (n-1)) := by
    have hr := rectangle (n := n)
    unfold X at hx ⊢
    omega
  by_cases hv : X.factorization p ≤ 3
  · exact hv.trans (cubic n large p hp (lt_of_le_of_lt hc bound))
  have hd : p ^ X.factorization p ∣ X :=
    (hp.pow_dvd_iff_le_factorization hx.ne').mpr le_rfl
  exact higher n large p hp _ (by omega) (lt_of_le_of_lt (Nat.le_of_dvd hx hd) bound)

end OMA.R_oeis_a141779_R1_H2_R1

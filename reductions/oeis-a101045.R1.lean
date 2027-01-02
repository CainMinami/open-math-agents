import OMAStatements.S_oeis_a101045

open scoped Classical
open Filter OMA.S_oeis_a101045

namespace OMA.R_oeis_a101045_R1

/-- Every cutoff misses a realized prime difference, arbitrarily far out. -/
def H1 : Prop :=
  ∀ x B : ℕ, ∃ m : ℕ, B < m ∧ x < lp m

/-- For each cutoff x take the least realized half-gap missing from pairs
starting at primes up to x. The number of distinct minima seen before X
is exactly one more than the number of record primes below X. -/
def H2 : Prop :=
  (∀ x : ℕ, ∃ m, x < lp m) →
    (Set.ofPred isRecord).Infinite ∧
    let G := fun x : ℕ => sInf {m : ℕ |
      (∃ p : ℕ, p.Prime ∧ (p+2*m).Prime) ∧
      ∀ q : ℕ, q ≤ x → q.Prime → ¬ (q+2*m).Prime}
    ∀ X : ℕ, 0 < X → ((Finset.range X).image G).card = Nat.count isRecord X + 1

/-- Distinct first omissions in the finite-prime coverage process. -/
def H3 : Prop :=
  let G := fun x : ℕ => sInf {m : ℕ |
      (∃ p : ℕ, p.Prime ∧ (p+2*m).Prime) ∧
      ∀ q : ℕ, q ≤ x → q.Prime → ¬ (q+2*m).Prime}
  Tendsto (fun X : ℕ => Real.sqrt X / (((Finset.range X).image G).card : ℝ))
    atTop (nhds 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a101045.main := by
  intro unb formula estimate
  have hu (x : ℕ) : ∃ m, x < lp m := by
    obtain ⟨m,_,hm⟩ := unb x 0
    exact ⟨m,hm⟩
  obtain ⟨inf,cnt⟩ := formula hu
  have ht := (Nat.nth_strictMono inf).tendsto_atTop
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hh := (estimate.comp ht).pow 2
  rw [one_pow] at hh
  apply hh.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_apply,a,Nat.add_sub_cancel]
  have eq := cnt _ hn
  rw [Nat.count_nth (fun h => (inf h).elim)] at eq
  rw [div_pow,Real.sq_sqrt (by positivity),eq,Nat.add_sub_cancel]

end OMA.R_oeis_a101045_R1


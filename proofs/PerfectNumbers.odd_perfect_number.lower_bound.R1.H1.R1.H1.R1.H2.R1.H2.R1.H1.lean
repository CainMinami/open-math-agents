import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1

There are no odd perfect numbers in the interval `(300, 325]`, so the hypothesis `n.Perfect`
is vacuous on this range.
-/

private lemma no_odd_perfect_301_325 :
    (List.range 25).all (fun i =>
      let n := i + 301
      if n % 2 = 1 then decide (∑ d ∈ n.properDivisors, d ≠ n) else true) = true := by
  decide +kernel

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd hperf
  have hall := List.all_eq_true.mp no_odd_perfect_301_325 (n - 301) (List.mem_range.mpr (by omega))
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hsub : n - 301 + 301 = n := by omega
  simp only [hsub, hmod, ↓reduceIte, decide_eq_true_eq] at hall
  exact absurd hperf.1 hall

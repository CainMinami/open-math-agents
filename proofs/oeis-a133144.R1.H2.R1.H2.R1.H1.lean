import OMAReductions.R_oeis_a133144_R1_H2_R1_H2_R1

open OMA.S_oeis_a133144

-- The 100-400 band was certified by @mattdax. The same descent, restricted to the
-- 7-smooth numbers from 401 through 800, is checked here one value at a time.

def pb2 (n : ℕ) : ℕ := powerback (powerback n)
def pb3 (n : ℕ) : ℕ := powerback (pb2 n)
def pb4 (n : ℕ) : ℕ := powerback (pb3 n)
def pb5 (n : ℕ) : ℕ := powerback (pb4 n)
def pb6 (n : ℕ) : ℕ := powerback (pb5 n)

def covered (n : ℕ) : Bool :=
  decide (10 ∣ n) ||
  decide (¬ n.primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ)) ||
  decide (powerback n = n) ||
  decide (powerback n < n) ||
  decide (pb2 n < n) ||
  decide (pb3 n < n) ||
  decide (pb4 n < n) ||
  decide (pb5 n < n) ||
  decide (pb6 n < n)

lemma covered_lo (n : ℕ) (h1 : 400 < n) (h2 : n ≤ 600) : covered n = true := by
  interval_cases n <;> unfold covered <;> decide +kernel

lemma covered_hi (n : ℕ) (h1 : 600 < n) (h2 : n ≤ 800) : covered n = true := by
  interval_cases n <;> unfold covered <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a133144_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi h10 hs hfix _
  have hcov : covered n = true := by
    by_cases h : n ≤ 600
    · exact covered_lo n hlo h
    · exact covered_hi n (by omega) hhi
  by_cases hA : 10 ∣ n
  · exact absurd hA h10
  by_cases hB : n.primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ)
  · by_cases hC : powerback n = n
    · exact absurd hC hfix
    by_cases h0 : powerback n < n
    · exact ⟨0, h0⟩
    by_cases h1 : pb2 n < n
    · exact ⟨1, by simpa [pb2] using h1⟩
    by_cases h2 : pb3 n < n
    · exact ⟨2, by simpa [pb2, pb3] using h2⟩
    by_cases h3 : pb4 n < n
    · exact ⟨3, by simpa [pb2, pb3, pb4] using h3⟩
    by_cases h4 : pb5 n < n
    · exact ⟨4, by simpa [pb2, pb3, pb4, pb5] using h4⟩
    have h5 : pb6 n < n := by
      unfold covered at hcov
      simp [decide_eq_false hA,
        decide_eq_false (show ¬ ¬ n.primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) from by simpa using hB),
        decide_eq_false hC, decide_eq_false h0, decide_eq_false h1, decide_eq_false h2,
        decide_eq_false h3, decide_eq_false h4] at hcov
      exact hcov
    exact ⟨5, by simpa [pb2, pb3, pb4, pb5, pb6] using h5⟩
  · obtain ⟨p, hp, hmem⟩ := Finset.not_subset.mp hB
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ 7 := hs p hpr hdvd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    interval_cases p
    · exact False.elim (Nat.not_prime_zero hpr)
    · exact False.elim (Nat.not_prime_one hpr)
    · simp at hmem
    · simp at hmem
    · exact False.elim ((Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) (by decide : (2 : ℕ) ≠ 1)) hpr)
    · simp at hmem
    · exact False.elim ((Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) (by decide : (3 : ℕ) ≠ 1)) hpr)
    · simp at hmem

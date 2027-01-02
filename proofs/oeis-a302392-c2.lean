import OMAStatements.S_oeis_a302392_c2
import Mathlib

/-!
The partitions (x, y, z) of 3n correspond to the pairs (k, i) = (x, y) of the double sum.
Written over ranges, the double sum for n+2 splits into the rows k = 1 and k = 2, which are
computed explicitly (sums of parities), and the rows k+2, which reproduce the double sum for n
after the shift of i by 2. So a (n+2) = a n + h n with h explicit, and four instances give the
recurrence, whose characteristic polynomial is (1-x) (1-x^2) (1-x^4).
-/

open OMA.S_oeis_a302392_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a302392_c2.main := by
  have hodd : ∀ x y z : ℕ, oddParts (x, y, z) = x % 2 + y % 2 + z % 2 := by
    intro x y z
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    simp [oddParts, hx, hy, hz]
  have h1 : ∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k ((3 * n - k) / 2),
      (k % 2 + i % 2 + (3 * n - i - k) % 2) := by
    intro n
    unfold a
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun t => (⟨t.1, t.2.1⟩ : (_ : ℕ) × ℕ))
      (fun p => (p.1, p.2, 3 * n - p.1 - p.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      simp only [parts3, mem_filter, mem_product, mem_Icc] at ht
      simp only [mem_sigma, mem_Icc]
      omega
    · rintro ⟨k, i⟩ hp
      simp only [mem_sigma, mem_Icc] at hp
      simp only [parts3, mem_filter, mem_product, mem_Icc]
      omega
    · rintro ⟨x, y, z⟩ ht
      simp only [parts3, mem_filter, mem_product, mem_Icc] at ht
      have hz : 3 * n - x - y = z := by omega
      show (x, y, 3 * n - x - y) = (x, y, z)
      rw [hz]
    · rintro ⟨k, i⟩ _
      rfl
    · rintro ⟨x, y, z⟩ ht
      simp only [parts3, mem_filter, mem_product, mem_Icc] at ht
      have hz : 3 * n - y - x = z := by omega
      show oddParts (x, y, z) = x % 2 + y % 2 + (3 * n - y - x) % 2
      rw [hz, hodd]
  have hIcc : ∀ (f : ℕ → ℕ) (b c : ℕ), ∑ i ∈ Finset.Icc b c, f i
      = ∑ i ∈ range (c + 1 - b), f (b + i) := by
    intro f b c
    refine Finset.sum_nbij' (fun i => i - b) (fun i => b + i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_Icc] at hi
      show i - b ∈ range (c + 1 - b)
      rw [mem_range]
      omega
    · intro i hi
      rw [mem_range] at hi
      show b + i ∈ Finset.Icc b c
      rw [mem_Icc]
      omega
    · intro i hi
      rw [mem_Icc] at hi
      show b + (i - b) = i
      omega
    · intro i _
      show b + i - b = i
      omega
    · intro i hi
      rw [mem_Icc] at hi
      show f i = f (b + (i - b))
      rw [show b + (i - b) = i from by omega]
  have hpar : ∀ c M : ℕ, ∑ i ∈ range M, (c + i) % 2 = (M + c % 2) / 2 := by
    intro c M
    induction M with
    | zero =>
      rw [Finset.sum_range_zero]
      omega
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      omega
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℕ → ℕ, ∀ n k, I n k = ∑ i ∈ range ((3 * n - k - 1) / 2 - k),
      ((k + 1) % 2 + (k + 1 + i) % 2 + (3 * n - (k + 1 + i) - (k + 1)) % 2) :=
    ⟨_, fun _ _ => rfl⟩
  have h2 : ∀ n : ℕ, a n = ∑ k ∈ range n, I n k := by
    intro n
    rw [h1 n, hIcc]
    apply Finset.sum_congr (congrArg range (by omega))
    intro k _
    rw [hIcc, hI]
    exact Finset.sum_congr (congrArg range (by omega)) (fun i hi => by
      rw [mem_range] at hi
      omega)
  have hT : ∀ n : ℕ, a (n + 2) = a n + ((3 * n + 5) / 2 + ((3 * n + 5) / 2 + 1) / 2
      + ((3 * n + 5) / 2 + n % 2) / 2 + (3 * n + 2) / 2 / 2 + ((3 * n + 2) / 2 + n % 2) / 2) := by
    intro n
    have e : ∑ k ∈ range n, I (n + 2) (k + 1 + 1) = ∑ k ∈ range n, I n k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [hI, hI]
      exact Finset.sum_congr (congrArg range (by omega)) (fun i hi => by
        rw [mem_range] at hi
        omega)
    have e0 : ∀ j, j = 0 → I (n + 2) j = (3 * n + 5) / 2 + ((3 * n + 5) / 2 + 1) / 2
        + ((3 * n + 5) / 2 + n % 2) / 2 := by
      intro j hj
      subst hj
      rw [hI]
      trans ∑ i ∈ range ((3 * n + 5) / 2), (1 + ((1 + i) % 2 + (n + i) % 2))
      · exact Finset.sum_congr (congrArg range (by omega)) (fun i hi => by
          rw [mem_range] at hi
          omega)
      · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul, hpar, hpar]
        omega
    have e1 : ∀ j, j = 1 → I (n + 2) j = (3 * n + 2) / 2 / 2
        + ((3 * n + 2) / 2 + n % 2) / 2 := by
      intro j hj
      subst hj
      rw [hI]
      trans ∑ i ∈ range ((3 * n + 2) / 2), ((0 + i) % 2 + (n + i) % 2)
      · exact Finset.sum_congr (congrArg range (by omega)) (fun i hi => by
          rw [mem_range] at hi
          omega)
      · rw [Finset.sum_add_distrib, hpar, hpar]
        omega
    have e0a := e0 0 rfl
    have e1a := e1 1 rfl
    have e1b := e1 (0 + 1) rfl
    rw [h2 (n + 2), h2 n, Finset.sum_range_succ', Finset.sum_range_succ']
    omega
  have hD : ∀ x y : ℕ, y = x + 2 → a y = a x + ((3 * x + 5) / 2 + ((3 * x + 5) / 2 + 1) / 2
      + ((3 * x + 5) / 2 + x % 2) / 2 + (3 * x + 2) / 2 / 2 + ((3 * x + 2) / 2 + x % 2) / 2) := by
    intro x y hy
    subst hy
    exact hT x
  refine ⟨h1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 1 = m + 7 from by omega, show m + 8 - 2 = m + 6 from by omega,
    show m + 8 - 3 = m + 5 from by omega, show m + 8 - 4 = m + 4 from by omega,
    show m + 8 - 5 = m + 3 from by omega, show m + 8 - 6 = m + 2 from by omega,
    show m + 8 - 7 = m + 1 from by omega]
  have g1 := hD (m + 1) (m + 3) (by omega)
  have g2 := hD (m + 2) (m + 4) (by omega)
  have g5 := hD (m + 5) (m + 7) (by omega)
  have g6 := hD (m + 6) (m + 8) (by omega)
  obtain ⟨q, r, hr, hm⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r := ⟨m / 4, m % 4, by omega, by omega⟩
  interval_cases r <;> omega

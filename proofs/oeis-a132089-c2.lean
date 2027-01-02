import OMAStatements.S_oeis_a132089_c2

open Finset OMA.S_oeis_a132089_c2

private lemma pairs (f : ℕ → ℚ) (d : ℕ) :
    ∑ k ∈ range (2*d), f k = ∑ t ∈ range d, (f (2*t) + f (2*t+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

private lemma binom (n : ℕ) (x : ℚ) :
    ∑ k ∈ range (n+1), (n.choose k : ℚ) * x^k = (x+1)^n := by
  rw [add_pow]
  simp [mul_comm]

private def corr (n k : ℕ) (x : ℚ) : ℚ :=
  ((n % 2).choose (k % 2) : ℚ) * (n / 2).choose (k / 2) * x^k

private lemma correction (n : ℕ) (x : ℚ) :
    ∑ k ∈ range (n+1), corr n k x = (x^2+1)^(n/2) * (x+1)^(n%2) := by
  have extn : ∑ k ∈ range (n+1), corr n k x =
      ∑ k ∈ range (2*(n/2+1)), corr n k x := by
    apply sum_subset (range_mono (by omega))
    intro k hk hn
    simp only [mem_range] at hk hn
    have a : n % 2 = 0 := by omega
    have b : k % 2 = 1 := by omega
    simp [corr, a, b]
  rw [extn, pairs, ← binom, sum_mul]
  apply sum_congr rfl
  intro t _
  have a : 2*t % 2 = 0 := by omega
  have b : (2*t+1) % 2 = 1 := by omega
  have c : 2*t / 2 = t := by omega
  have d : (2*t+1) / 2 = t := by omega
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h <;>
    simp [corr, a, b, c, d, h, pow_succ, pow_mul]
  ring

private lemma gen (n : ℕ) (x : ℚ) :
    ∑ k ∈ range (n+1), L n k * x^k =
      ((x+1)^n + (x^2+1)^(n/2) * (x+1)^(n%2)) / 2 := by
  rw [← correction, ← binom, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro k _
  unfold L corr
  ring

private lemma above {n k : ℕ} (h : n < k) : L n k = 0 := by
  unfold L
  rw [Nat.choose_eq_zero_of_lt h]
  by_cases e : n/2 < k/2
  · simp [Nat.choose_eq_zero_of_lt e]
  · simp [Nat.choose_eq_zero_of_lt (show n%2 < k%2 by omega)]

private lemma col (m n : ℕ) : (block n ^ (m+1)) (Fin.last n) 0 =
    ∑ j : Fin (n+1), (block n ^ m) (Fin.last n) j := by
  rw [pow_succ, Matrix.mul_apply]
  have h (i : ℕ) : L i 0 = 1 := by norm_num [L]
  simp [block, h]

theorem OMA.solution : type_of% @OMA.S_oeis_a132089_c2.main := by
  refine ⟨?_, ?_, col, ?_⟩
  · intro n
    rw [col 1 n, pow_one]
    exact Fin.sum_univ_eq_sum_range (L n) (n+1)
  · intro n
    have h := gen n 1
    have e : (n+1)/2 = n/2 + n%2 := by omega
    norm_num [A005418, e, pow_add] at h ⊢
    exact h
  · intro m n x
    unfold row
    rw [pow_succ]
    simp only [Matrix.mul_apply, sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← gen]
    congr 1
    change (∑ i : Fin (n+1), L j.val i.val * x^i.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun k => L j.val k * x^k)]
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range] at hk
    rw [above (show j.val < k by omega), zero_mul]


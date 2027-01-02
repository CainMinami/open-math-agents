import OMAStatements.S_oeis_a054116_c2

namespace OMA.S_oeis_a054116_c2

open Finset

private lemma rowSum_eq_factorial (n : ℕ) : rowSum n = (n + 1).factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [rowSum]
    | succ m =>
      rw [rowSum]
      have hterm : ∀ k ∈ range (m + 1),
          ∑ j ∈ range (k + 1), rowSum (m - j) =
            ∑ j ∈ range (k + 1), (m + 1 - j).factorial := by
        intro k hk
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ m := by simp only [mem_range] at hk hj; omega
        rw [ih (m - j) (by omega), show m - j + 1 = m + 1 - j by omega]
      rw [Finset.sum_congr rfl hterm]
      have hswap : ∑ k ∈ range (m + 1), ∑ j ∈ range (k + 1), (m + 1 - j).factorial =
          ∑ j ∈ range (m + 1), (m + 1 - j) * (m + 1 - j).factorial := by
        have h1 : ∑ k ∈ range (m + 1), ∑ j ∈ range (k + 1), (m + 1 - j).factorial =
            ∑ k ∈ range (m + 1), ∑ j ∈ range (m + 1),
              if j ≤ k then (m + 1 - j).factorial else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [mem_filter, mem_range] at hk ⊢; omega
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        have hset : (range (m + 1)).filter (fun k => j ≤ k) = Ico j (m + 1) := by
          ext k; simp only [mem_filter, mem_range, mem_Ico] at hj ⊢; omega
        rw [hset, Nat.card_Ico]
      rw [hswap]
      have hreindex : ∑ j ∈ range (m + 1), (m + 1 - j) * (m + 1 - j).factorial =
          ∑ r ∈ Icc 1 (m + 1), r * r.factorial := by
        refine Finset.sum_bij (fun j _ => m + 1 - j)
          (fun j hj => by simp only [mem_range] at hj; simp only [mem_Icc]; omega)
          (fun x hx y hy h => by simp only [mem_range] at hx hy; omega)
          (fun r hr => ⟨m + 1 - r, by simp only [mem_Icc] at hr; simp only [mem_range]; omega,
            by simp only [mem_Icc] at hr; omega⟩)
          (fun _ _ => rfl)
      rw [hreindex]
      have htel : ∀ N : ℕ, 1 + ∑ r ∈ Icc 1 N, r * r.factorial = (N + 1).factorial := by
        intro N
        induction N with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_Icc_succ_top (by omega), ← add_assoc, ihk, Nat.factorial_succ (k + 1)]
          ring
      exact htel (m + 1)

private lemma a_one : a 1 = 1 := by simp [a, T]

private lemma a_formula (n : ℕ) (hn : 2 ≤ n) :
    a n = ∑ k ∈ Icc 2 n, (k.factorial : ℤ) := by
  simp only [a, T, show n - 1 ≠ 0 by omega, ↓reduceIte, Nat.cast_sum]
  refine Finset.sum_bij (fun j _ => n + 1 - j)
    (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
    (fun x hx y hy h => by simp only [mem_Icc] at hx hy; omega)
    (fun k hk => ⟨n + 1 - k, by simp only [mem_Icc] at hk ⊢; omega,
      by simp only [mem_Icc] at hk; omega⟩)
    (fun j hj => by
      simp only [mem_Icc] at hj
      rw [rowSum_eq_factorial, show n - j + 1 = n + 1 - j by omega])

private lemma a_rec (n : ℕ) (hn : 4 ≤ n) :
    a n - ((n : ℤ) + 1) * a (n - 1) + (n : ℤ) * a (n - 2) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
  rw [a_formula (m + 4) (by omega), a_formula (m + 3) (by omega), a_formula (m + 2) (by omega)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 4),
      Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 3)]
  have hf : ((m + 4).factorial : ℤ) = ((m : ℤ) + 4) * ((m + 3).factorial : ℤ) := by
    exact_mod_cast Nat.factorial_succ (m + 3)
  rw [hf]
  push_cast
  ring

end OMA.S_oeis_a054116_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a054116_c2.main :=
  ⟨⟨OMA.S_oeis_a054116_c2.a_one, OMA.S_oeis_a054116_c2.a_formula⟩,
   OMA.S_oeis_a054116_c2.a_rec⟩

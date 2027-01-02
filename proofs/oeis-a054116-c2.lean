import OMAStatements.S_oeis_a054116_c2

namespace OMA.S_oeis_a054116_c2

open Finset

lemma rs (n : ℕ) : rowSum n = (n + 1).factorial := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [rowSum]
    | succ m =>
      rw [rowSum]
      have ht : ∀ k ∈ range (m + 1),
          ∑ j ∈ range (k + 1), rowSum (m - j) =
            ∑ j ∈ range (k + 1), (m + 1 - j).factorial := by
        intro k hk
        refine sum_congr rfl fun j hj => ?_
        have : j ≤ m := by simp only [mem_range] at hk hj; omega
        rw [ih (m - j) (by omega), show m - j + 1 = m + 1 - j by omega]
      rw [sum_congr rfl ht, sum_range_diag_flip (m + 1) fun j _ => (m + 1 - j).factorial]
      simp_rw [sum_const, card_range, nsmul_eq_mul]
      norm_cast
      have hr : ∑ k ∈ range (m + 1), (m + 1 - k) * (m + 1 - k).factorial =
          ∑ k ∈ range (m + 1), (k + 1) * (k + 1).factorial := by
        rw [← sum_range_reflect]
        refine sum_congr rfl fun k hk => ?_
        have : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
        simp [show m + 1 - (m - k) = k + 1 by omega]
      rw [hr]
      have tel : ∀ N, 1 + ∑ k ∈ range N, (k + 1) * (k + 1).factorial = (N + 1).factorial := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [sum_range_succ, ← add_assoc, ihN, Nat.factorial_succ (N + 1)]
          ring
      exact tel (m + 1)

lemma a1 : a 1 = 1 := by simp [a, T]

lemma af (n : ℕ) (hn : 2 ≤ n) : a n = ∑ k ∈ Icc 2 n, (k.factorial : ℤ) := by
  simp only [a, T, show n - 1 ≠ 0 by omega, ↓reduceIte, Nat.cast_sum]
  refine sum_bij (fun j _ => n + 1 - j)
    (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
    (fun x hx y hy h => by simp only [mem_Icc] at hx hy; omega)
    (fun k hk => ⟨n + 1 - k, by simp only [mem_Icc] at hk ⊢; omega,
      by simp only [mem_Icc] at hk; omega⟩)
    (fun j hj => by
      simp only [mem_Icc] at hj
      rw [rs, show n - j + 1 = n + 1 - j by omega])

lemma ar (n : ℕ) (hn : 4 ≤ n) :
    a n - ((n : ℤ) + 1) * a (n - 1) + (n : ℤ) * a (n - 2) = 0 := by
  have hd : ∀ m, 3 ≤ m → a m - a (m - 1) = (m.factorial : ℤ) := by
    intro m hm
    rw [af m (by omega), af (m - 1) (by omega),
      show Icc 2 m = Icc 2 (m - 1 + 1) by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)],
      sum_Icc_succ_top (by omega : 2 ≤ m - 1 + 1)]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    ring
  have hrew : a n - ((n : ℤ) + 1) * a (n - 1) + (n : ℤ) * a (n - 2) =
      (a n - a (n - 1)) - n * (a (n - 1) - a (n - 2)) := by ring
  rw [hrew, hd n (by omega), show n - 2 = n - 1 - 1 by omega, hd (n - 1) (by omega)]
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.factorial_succ]
    push_cast
    ring

end OMA.S_oeis_a054116_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a054116_c2.main :=
  ⟨⟨OMA.S_oeis_a054116_c2.a1, OMA.S_oeis_a054116_c2.af⟩,
   OMA.S_oeis_a054116_c2.ar⟩

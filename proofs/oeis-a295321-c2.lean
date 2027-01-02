import OMAStatements.S_oeis_a295321_c2
import Mathlib

/-!
The sum over the partitions is reindexed by the smaller part, which gives Hurt's sum F.
With C n the number of admissible indices, shifting the index by two gives
F (n+4) = F n + (2 n + 4) * C n + e n (two boundary terms) and C (n+4) = C n + 1, while
e (n+8) + e n = 2 * e (n+4); the recurrence is then a polynomial identity.
-/

open OMA.S_oeis_a295321_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a295321_c2.main := by
  have shift : ∀ (f : ℕ → ℕ) (M : ℕ),
      ∑ i ∈ Icc 1 (M + 1 + 1), f i = f 1 + f 2 + ∑ i ∈ Icc 1 M, f (i + 1 + 1) := by
    intro f M
    induction M with
    | zero =>
      rw [show Icc 1 (0 + 1 + 1) = ({1, 2} : Finset ℕ) by decide,
        show Icc 1 0 = (∅ : Finset ℕ) by decide,
        Finset.sum_pair (by omega), Finset.sum_empty, add_zero]
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega) f, ih,
        Finset.sum_Icc_succ_top (by omega) (fun i => f (i + 1 + 1))]
      ring
  have part1 : ∀ n : ℕ, a n = ∑ i ∈ Icc 1 ((n - 1) / 2), i * (n - i) * ((n - i + 1) % 2) := by
    intro n
    have hR : ∑ i ∈ Icc 1 ((n - 1) / 2), i * (n - i) * ((n - i + 1) % 2)
        = ∑ i ∈ (Icc 1 ((n - 1) / 2)).filter (fun i => (n - i) % 2 = 0), i * (n - i) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases Nat.mod_two_eq_zero_or_one (n - i) with h | h
      · rw [if_pos h, show (n - i + 1) % 2 = 1 by omega, mul_one]
      · rw [if_neg (by omega), show (n - i + 1) % 2 = 0 by omega, mul_zero]
    rw [hR]
    unfold a parts2
    apply Finset.sum_nbij' (fun t => t.1) (fun i => (i, n - i))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hi ⊢
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      exact Prod.ext rfl (show n - t.1 = t.2 by omega)
    · intro i _
      rfl
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      show t.1 * t.2 = t.1 * (n - t.1)
      rw [show n - t.1 = t.2 by omega]
  refine ⟨part1, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ,
      ∀ n, F n = ∑ i ∈ Icc 1 ((n - 1) / 2), i * (n - i) * ((n - i + 1) % 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℕ, ∀ n, C n = ∑ i ∈ Icc 1 ((n - 1) / 2), (n - i + 1) % 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ,
      ∀ n, e n = 1 * (n + 3) * ((n + 3 + 1) % 2) + 2 * (n + 2) * ((n + 2 + 1) % 2) :=
    ⟨_, fun _ => rfl⟩
  have haF : ∀ n, a n = F n := by
    intro n
    rw [hF]
    exact part1 n
  have stepC : ∀ n m, 1 ≤ n → m = n + 4 → C m = C n + 1 := by
    intro n m hn hm
    subst hm
    rw [hC, hC, show (n + 4 - 1) / 2 = (n - 1) / 2 + 1 + 1 by omega, shift]
    have key : ∀ i ∈ Icc 1 ((n - 1) / 2),
        (n + 4 - (i + 1 + 1) + 1) % 2 = (n - i + 1) % 2 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    rw [Finset.sum_congr rfl key]
    omega
  have stepF : ∀ n m, 1 ≤ n → m = n + 4 → F m = F n + (2 * n + 4) * C n + e n := by
    intro n m hn hm
    subst hm
    rw [hF, hF, hC, he, show (n + 4 - 1) / 2 = (n - 1) / 2 + 1 + 1 by omega, shift]
    have key : ∀ i ∈ Icc 1 ((n - 1) / 2),
        (i + 1 + 1) * (n + 4 - (i + 1 + 1)) * ((n + 4 - (i + 1 + 1) + 1) % 2)
          = i * (n - i) * ((n - i + 1) % 2) + (2 * n + 4) * ((n - i + 1) % 2) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨d, hd⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
      rw [show n + 4 - (i + 1 + 1) = d + 2 by omega, show n - i = d by omega,
        show (d + 2 + 1) % 2 = (d + 1) % 2 by omega, hd]
      ring
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum,
      show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega]
    ring
  have estep : ∀ n m p, m = n + 4 → p = n + 8 → e p + e n = 2 * e m := by
    intro n m p hm hp
    subst hm hp
    rw [he, he, he, show (n + 8 + 3 + 1) % 2 = (n + 3 + 1) % 2 by omega,
      show (n + 4 + 3 + 1) % 2 = (n + 3 + 1) % 2 by omega,
      show (n + 8 + 2 + 1) % 2 = (n + 2 + 1) % 2 by omega,
      show (n + 4 + 2 + 1) % 2 = (n + 2 + 1) % 2 by omega]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
  rw [show k + 14 - 1 = k + 13 by omega, show k + 14 - 4 = k + 10 by omega,
    show k + 14 - 5 = k + 9 by omega, show k + 14 - 8 = k + 6 by omega,
    show k + 14 - 9 = k + 5 by omega, show k + 14 - 12 = k + 2 by omega,
    show k + 14 - 13 = k + 1 by omega]
  simp only [haF]
  have hA1 := stepF (k + 1) (k + 5) (by omega) (by omega)
  have hA2 := stepF (k + 5) (k + 9) (by omega) (by omega)
  have hA3 := stepF (k + 9) (k + 13) (by omega) (by omega)
  have hB1 := stepF (k + 2) (k + 6) (by omega) (by omega)
  have hB2 := stepF (k + 6) (k + 10) (by omega) (by omega)
  have hB3 := stepF (k + 10) (k + 14) (by omega) (by omega)
  have cA1 := stepC (k + 1) (k + 5) (by omega) (by omega)
  have cA2 := stepC (k + 5) (k + 9) (by omega) (by omega)
  have cB1 := stepC (k + 2) (k + 6) (by omega) (by omega)
  have cB2 := stepC (k + 6) (k + 10) (by omega) (by omega)
  have eA : (e (k + 9) : ℤ) + e (k + 1) = 2 * e (k + 5) := by
    exact_mod_cast estep (k + 1) (k + 5) (k + 9) (by omega) (by omega)
  have eB : (e (k + 10) : ℤ) + e (k + 2) = 2 * e (k + 6) := by
    exact_mod_cast estep (k + 2) (k + 6) (k + 10) (by omega) (by omega)
  rw [cA2, cA1] at hA3
  rw [cA1] at hA2
  rw [cB2, cB1] at hB3
  rw [cB1] at hB2
  rw [hB3, hB2, hB1, hA3, hA2, hA1]
  push_cast
  linear_combination eB - eA

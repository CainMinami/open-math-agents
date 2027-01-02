import OMAStatements.S_mo_391408_c2

open OMA.S_mo_391408_c2
open scoped ArithmeticFunction.Moebius
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_391408_c2.main := by
  classical
  intro N q a hq
  let S := progression N q a
  change (∀ d : ℕ, 2 ≤ d → d ^ 2 ∣ q → d ^ 2 ∣ a → offDiagonal S = 0) ∧
    offDiagonal S = 2 * (∑ n ∈ S, ∑ m ∈ S.filter (n < ·), μ n * μ m) ∧
    -((N / q + 1 : ℕ) : ℤ) ≤ offDiagonal S ∧
    offDiagonal S ≤ ((N / q + 1 : ℕ) : ℤ) ^ 2
  have hm {n} (hn : n ∈ S) : n ≤ N ∧ n % q = a % q := by
    have h := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Icc.mp h.1).2, h.2⟩
  have hc : S.card ≤ N / q + 1 := by
    rw [← Finset.card_range (N / q + 1)]
    exact Finset.card_le_card_of_injOn (fun n => n / q)
      (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hm hn).1)))
      (fun n hn m hm' he => by
        change n / q = m / q at he
        have hr := (hm hn).2.trans (hm hm').2.symm
        have e₁ := Nat.mod_add_div n q
        have e₂ := Nat.mod_add_div m q
        rw [hr, he] at e₁
        exact e₁.symm.trans e₂)
  have hc' : (S.card : ℤ) ≤ ((N / q + 1 : ℕ) : ℤ) := by exact_mod_cast hc
  have hsq (n : ℕ) : (μ n)^2 ≤ 1 := by
    rw [ArithmeticFunction.moebius_sq]
    split <;> norm_num
  have hoff : offDiagonal S =
      ∑ n ∈ S, ∑ m ∈ S, if n = m then 0 else μ n * μ m := by
    unfold offDiagonal
    apply sum_congr rfl
    intro n hn
    rw [← filter_ne', sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases h : n = m <;> simp [h, eq_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdq hda
    have hz (n) (hn : n ∈ S) : μ n = 0 := by
      have hra : d ^ 2 ∣ a % q := by
        rw [Nat.mod_eq_sub_mul_div]
        exact Nat.dvd_sub hda (dvd_mul_of_dvd_left hdq _)
      have hdn : d ^ 2 ∣ n := by
        rw [← Nat.mod_add_div n q, (hm hn).2]
        exact dvd_add hra (dvd_mul_of_dvd_left hdq _)
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hs
      have hu := hs d (by simpa only [pow_two] using hdn)
      have hd1 : d = 1 := Nat.isUnit_iff.mp hu
      omega
    unfold offDiagonal
    exact sum_eq_zero fun n hn => by simp [hz n hn]
  · rw [hoff]
    simp only [sum_filter]
    have hswap :
        (∑ n ∈ S, ∑ m ∈ S, if m < n then μ n * μ m else 0) =
        ∑ n ∈ S, ∑ m ∈ S, if n < m then μ n * μ m else 0 := by
      rw [Finset.sum_comm]
      simp only [mul_comm]
    have hsplit :
        (∑ n ∈ S, ∑ m ∈ S, if n = m then 0 else μ n * μ m) =
        (∑ n ∈ S, ∑ m ∈ S, if n < m then μ n * μ m else 0) +
        (∑ n ∈ S, ∑ m ∈ S, if m < n then μ n * μ m else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro m _
      rcases lt_trichotomy n m with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp
      · simp [h, h.ne.symm, h.not_gt]
    rw [hsplit, hswap, two_mul]
  · have he (n : ℕ) (hn : n ∈ S) :
        (∑ m ∈ S.erase n, μ n * μ m) =
          μ n * (∑ m ∈ S, μ m) - (μ n)^2 := by
      have h := Finset.sum_erase_add S (fun m => μ n * μ m) hn
      rw [Finset.mul_sum, pow_two]
      omega
    have hid : offDiagonal S = (∑ n ∈ S, μ n)^2 - ∑ n ∈ S, (μ n)^2 := by
      unfold offDiagonal
      rw [show (∑ n ∈ S, ∑ m ∈ S.erase n, μ n * μ m) =
        ∑ n ∈ S, (μ n * (∑ m ∈ S, μ m) - (μ n)^2) from sum_congr rfl he]
      rw [sum_sub_distrib, ← sum_mul, ← pow_two]
    have hss : (∑ n ∈ S, (μ n)^2) ≤ (S.card : ℤ) := by
      simpa using (Finset.sum_le_sum fun n (_ : n ∈ S) => hsq n)
    have hp := sq_nonneg (∑ n ∈ S, μ n)
    omega
  · have hb (n m : ℕ) : μ n * μ m ≤ 1 := by
      nlinarith [hsq n, hsq m, sq_nonneg (μ n - μ m)]
    have hu : offDiagonal S ≤ (S.card : ℤ)^2 := by
      rw [hoff]
      calc
        _ ≤ ∑ n ∈ S, ∑ m ∈ S, (1 : ℤ) := by
          apply sum_le_sum
          intro n _
          apply sum_le_sum
          intro m _
          split
          · norm_num
          · exact hb n m
        _ = _ := by simp [pow_two]
    exact hu.trans (by
      have hc0 : (0 : ℤ) ≤ S.card := by positivity
      exact pow_le_pow_left₀ hc0 hc' 2)

import OMAStatements.S_oeis_a381361

-- Credit: @romechenko (previous proof), @sashaMSU (shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/59567

open OMA.S_oeis_a381361 Finset

-- Pascal splits the middle sum into two copies, even at the central index.
private lemma twice (m : ℕ) : (2 : ℤ) ∣ ∑ j : Fin (m+1),
    (Nat.choose (m+2) (j.val+1) : ℤ) * a (j.val+1) * a (m+1-j.val) := by
  let f (j : Fin (m+1)) := (Nat.choose (m+1) j.val : ℤ) * a (j.val+1) * a (m+1-j.val)
  refine ⟨∑ j, f j, ?_⟩
  rw [two_mul]
  calc
    _ = ∑ j, (f j + f (Fin.revPerm j)) := by
      apply sum_congr rfl
      intro j _
      have e : (Fin.revPerm j).val = m-j.val := by
        change m+1-(j.val+1) = m-j.val
        omega
      dsimp only [f]
      rw [e, Nat.choose_succ_succ' (m+1), Nat.choose_symm_of_eq_add
        (show m+1 = m-j.val+(j.val+1) by omega), show m-j.val+1 = m+1-j.val by omega,
        show m+1-(m-j.val) = j.val+1 by omega, Nat.cast_add]
      ring
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp]

-- Two indices below five with sum at least five force a carry in base five.
private lemma term (n i j : ℕ) (e : n = i+j) (hn : 4 < n)
    (x y : ℤ) (hx : 4 < i → 5 ∣ x) (hy : 4 < j → 5 ∣ y) :
    5 ∣ (n.choose i : ℤ) * x * y := by
  by_cases hi : 4 < i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hx hi) _) _
  by_cases hj : 4 < j
  · exact dvd_mul_of_dvd_right (hy hj) _
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  subst n
  interval_cases i <;> interval_cases j <;> first | omega | decide

private def conv (n : ℕ) : ℤ :=
  ∑ i : Fin (n+1), (n.choose i.val : ℤ) * a i.val * a (n-i.val)

theorem OMA.solution : type_of% @OMA.S_oeis_a381361.main := by
  intro n hn
  rw [Int.modEq_zero_iff_dvd]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 | 6 => decide +kernel
    | m+7 =>
      have hc (j : ℕ) (hj : j ≤ m+5) (lo : 4 < j) : 5 ∣ conv j := by
        apply dvd_sum
        intro i _
        exact term j i.val (j-i.val) (by omega) lo _ _ (ih _ (by omega)) (ih _ (by omega))
      have h : (5:ℤ) ∣ 2 * a (m+7) := by
        rw [a, Int.mul_ediv_cancel' (dvd_sub (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 8) _)
          (twice (m+5)))]
        apply dvd_sub
        · apply dvd_mul_of_dvd_right
          apply dvd_sum
          intro i _
          exact term (m+5) i.val (m+5-i.val) (by omega) (by omega) (conv _) (conv _)
            (hc _ (by omega)) (hc _ (by omega))
        · apply dvd_sum
          intro i _
          exact term (m+7) (i.val+1) (m+6-i.val) (by omega) (by omega) _ _
            (ih _ (by omega)) (ih _ (by omega))
      omega

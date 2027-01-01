import OMAStatements.S_oeis_a381361

-- Credit: @romechenko (previous proof), @sashaMSU (shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/59567
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426429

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
private lemma term {n i : ℕ} (hn : 4 < n)
    {x y : ℤ} (hx : 4 < i → 5 ∣ x) (hy : 4 < n-i → 5 ∣ y) :
    5 ∣ (n.choose i : ℤ) * x * y := by
  by_cases h : 4 < i
  · exact ((hx h).mul_left _).mul_right _
  by_cases hj : 4 < n-i
  · exact (hy hj).mul_left _
  have hd : 5 ∣ n.choose i :=
    Nat.Prime.dvd_choose (by decide) (by omega) (by omega) (by omega)
  exact ((Int.natCast_dvd_natCast.mpr hd).mul_right _).mul_right _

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
        exact dvd_sum fun i _ => term lo (ih _ (by omega)) (ih _ (by omega))
      have h : (5:ℤ) ∣ 2 * a (m+7) := by
        rw [a, Int.mul_ediv_cancel' (dvd_sub ((by decide : (2:ℤ) ∣ 8).mul_right _)
          (twice (m+5)))]
        apply dvd_sub
        · refine (dvd_sum ?_).mul_left _
          intro i _
          exact term (by omega)
            (hc _ (by omega)) (hc _ (by omega))
        · apply dvd_sum
          intro i _
          rw [← Nat.succ_sub_succ_eq_sub (m+6) i.val]
          exact term (by omega) (ih _ (by omega)) (ih _ (by omega))
      omega

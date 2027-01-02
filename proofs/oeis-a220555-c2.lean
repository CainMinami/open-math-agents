import OMAStatements.S_oeis_a220555_c2

-- Upstream: lefttosolve statements/oeis-a220555-c2.lean (declaration OMA.S_oeis_a220555_c2.main)
-- Credit: @TataSatyaPratheek
-- Counterexample at n = 2, k = 5: A = [[0, 1], [3, 4]] has characteristic polynomial x^2 - 4x - 3,
-- irreducible over F_5, and its class mod 5 has order 24 = 5^2 - 1 (a Singer cycle of GL_2(F_5)).
-- The admissible r are 1 and 2. T(1, 5) = 1 (the basis is {[1]}), and T(2, 5) = 20: the basis is
-- {I, [[0, 1], [1, 1]]}, and the Fibonacci matrix has order 20 mod 5 (the Pisano period of 5).

open OMA.S_oeis_a220555_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a220555_c2.main) := fun h => by
  have hB : matMod 5 (!![0, 1; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; 3, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h24 : orderOf (matMod 5 (!![0, 1; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ)) = 24 := by
    rw [hB]
    refine (orderOf_eq_iff (by norm_num)).2 ⟨by decide +kernel, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide +kernel
  have hF : matMod 5 (danzerMatrix 2 1) = !![0, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hI : matMod 5 (danzerMatrix 2 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h2 : a220555 2 5 ≤ 20 := by
    unfold a220555
    refine Finset.sup_le fun N _ => ?_
    fin_cases N
    · show orderOf (matMod 5 (danzerMatrix 2 0)) ≤ 20
      rw [hI, orderOf_one]
      norm_num
    · show orderOf (matMod 5 (danzerMatrix 2 1)) ≤ 20
      rw [hF]
      exact orderOf_le_of_pow_eq_one (by norm_num) (by decide +kernel)
  have h1 : a220555 1 5 ≤ 20 := by
    unfold a220555
    refine Finset.sup_le fun N _ => ?_
    fin_cases N
    show orderOf (matMod 5 (danzerMatrix 1 0)) ≤ 20
    have hI1 : matMod 5 (danzerMatrix 1 0) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hI1, orderOf_one]
    norm_num
  obtain ⟨r, hr1, hr2, hle⟩ := h 2 5 le_rfl (by norm_num) _ (by rw [h24]; norm_num)
  rw [h24] at hle
  interval_cases r <;> omega

import OMAStatements.S_mo_343590_c2

open OMA.S_mo_343590_c2 Finset

private lemma extractCoeff (m x y : ℕ) (hx : x ≤ m) (hy : y ≤ m) :
    cycleCoeff (m+1) (m+1+1) m m ((m+1)*x + (m+1+1)*y) =
      (m.choose x : ℤ) * m.choose y := by
  have unique (i j : ℕ) (hj : j ∈ range (m+1))
      (he : (m+1)*i + (m+1+1)*j = (m+1)*x + (m+1+1)*y) :
      i = x ∧ j = y := by
    rw [Nat.add_mul (m+1) 1 j, Nat.add_mul (m+1) 1 y, one_mul, one_mul] at he
    have eq : (m+1)*(i+j)+j = (m+1)*(x+y)+y := by
      rw [Nat.mul_add, Nat.mul_add (m+1) x y]
      omega
    have hj' := mem_range.mp hj
    have h := congrArg (fun t : ℕ => t % (m+1)) eq
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj',
      Nat.mod_eq_of_lt (show y < m+1 by omega)] at h
    have hsum := Nat.eq_of_mul_eq_mul_left (show 0 < m+1 by omega)
      (show (m+1)*(i+j) = (m+1)*(x+y) by omega)
    omega
  unfold cycleCoeff
  rw [sum_eq_single_of_mem x (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem y (mem_range.mpr (by omega))]
    · simp
    · intro j hj hne
      exact if_neg fun he => hne (unique x j hj he).2
  · intro i _ hne
    exact sum_eq_zero fun j hj => if_neg fun he => hne (unique i j hj he).1

private lemma evalChar (m r u : ℕ) (hr : r+r ≤ m)
    (ho : (m+1+(m+1+1))*r ≤ u)
    (he : u+(m+1+(m+1+1))*r = (m+1)*m + (m+1+1)*m) :
    ((m+1 : ℕ) : ℤ) * twoRowCharacter u ((m+1+(m+1+1))*r)
      (m+1) (m+1+1) m m ho he (by omega) (by omega) =
      ((m+1).choose (r+1) : ℤ) * (m+1).choose r := by
  unfold twoRowCharacter
  rw [Nat.add_mul (m+1) (m+1+1) r, extractCoeff m r r (by omega) (by omega)]
  cases r with
  | zero => simp
  | succ k =>
    let r := k+1
    have ht : (m+1)*r + (m+1+1)*r - 1 = (m+1)*(r+1) + (m+1+1)*k := by
      dsimp [r]
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    rw [if_neg (by positivity), ht, extractCoeff m (r+1) k (by omega) (by omega)]
    have h₁ : (m.choose r : ℤ) * (m+1) =
        ((m+1).choose r : ℤ) * ((m : ℤ)+1-r) := by
      have h := Nat.choose_mul_succ_eq m r
      zify [show r ≤ m+1 by omega] at h
      exact h
    have h₂ : ((m+1).choose (r+1) : ℤ) * (r+1) =
        ((m+1).choose r : ℤ) * ((m : ℤ)+1-r) := by
      have h := Nat.choose_succ_right_eq (m+1) r
      zify [show r ≤ m+1 by omega] at h
      exact h
    have h₃ : (m.choose (r+1) : ℤ) = ((m+1).choose (r+1) : ℤ) - m.choose r := by
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    have h₄ : (m.choose k : ℤ) = ((m+1).choose r : ℤ) - m.choose r := by
      dsimp [r]
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [h₃, h₄]
    push_cast
    linear_combination
      (((m+1).choose (r+1) : ℤ) + (m+1).choose r) * h₁ -
      ((m+1).choose r : ℤ) * h₂

theorem OMA.solution : type_of% @OMA.S_mo_343590_c2.main := by
  intro r s
  dsimp only
  refine ⟨Nat.mul_le_mul_left _ (le_trans (min_le_left r s) (le_max_left r s)), ?_, ?_⟩
  · rw [← Nat.mul_add, max_add_min, Nat.add_mul]
  · have h := evalChar (r+s) (min r s) ((r+s+1+(r+s+1+1))*max r s)
      (by omega) (Nat.mul_le_mul_left _ (by omega))
      (by rw [← Nat.mul_add, max_add_min, Nat.add_mul])
    refine h.trans ?_
    by_cases hrs : r ≤ s
    · rw [min_eq_left hrs]
    · rw [min_eq_right (by omega : s ≤ r)]
      have h₁ : (r+s+1).choose (s+1) = (r+s+1).choose r := by
        rw [← Nat.choose_symm (show r ≤ r+s+1 by omega), show r+s+1-r = s+1 by omega]
      have h₂ : (r+s+1).choose s = (r+s+1).choose (r+1) := by
        rw [← Nat.choose_symm (show r+1 ≤ r+s+1 by omega), show r+s+1-(r+1) = s by omega]
      rw [h₁, h₂, mul_comm]

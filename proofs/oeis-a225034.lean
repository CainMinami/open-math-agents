import OMAStatements.S_oeis_a225034

-- Credit: @mbilenko03 (first-letter recurrence and coefficient identity)
-- Credit: @StarrySky123123 (two-state diagonal recurrence)
-- Source: https://oeis.org/A225034
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/14261

/-!
`ser s n` is the generating series in `z` of the number of words `w` with `n` ones and `z` zeros
such that `s ++ w` avoids 101. Splitting off the first letter gives a linear system
solved by `ser [] (n+1) = F n (n+2)`, where `F m k = q^m / (1-X)^k` and `q = 1 - X + X^2`. So
`a (n+1)` is the coefficient of `X^(n+1)` in `F n (n+3)`, and one derivative identity gives the
recurrence.
-/

namespace OMA.S_oeis_a225034

open PowerSeries

noncomputable def ser (s : List Bool) (n : ℕ) : ℤ⟦X⟧ := mk fun z =>
  {w : List Bool | w.count true = n ∧ w.count false = z ∧ ¬ [true, false, true] <:+: s ++ w}.ncard

noncomputable def F (m k : ℕ) : ℤ⟦X⟧ := (1 - X + X^2)^m * mk 1 ^ k

lemma split (S : Set (List Bool)) (h : S.Finite) (h0 : [] ∉ S) :
    S.ncard = (List.cons true ⁻¹' S).ncard + (List.cons false ⁻¹' S).ncard := by
  have f (b : Bool) : (List.cons b ⁻¹' S).ncard = (S ∩ Set.range (List.cons b)).ncard := by
    rw [← Set.preimage_inter_range, Set.ncard_preimage_of_injective_subset_range
      List.cons_injective Set.inter_subset_right]
  rw [f, f, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard S (Set.range (List.cons true)) h]
  congr 2
  ext (_ | ⟨_ | _, w⟩) <;> simp [h0]

lemma step (s : List Bool) (n : ℕ) :
    ser s (n+1) = ser (s ++ [true]) n + X * ser (s ++ [false]) (n+1) := by
  ext z
  simp only [ser, map_add, coeff_mk]
  rw [split _ ((List.finite_length_le Bool (n+1+z)).subset fun w h => by
    have := List.count_true_add_count_false w
    simp at h ⊢; omega) (by simp)]
  cases z <;> simp [Set.preimage]

lemma one (n : ℕ) : ser [] (n+1) = ser [true] n * mk 1 := by
  have h := step [] n
  rw [show ser ([] ++ [false]) (n+1) = ser [] (n+1) by simp [ser, List.infix_cons_iff],
    List.nil_append] at h
  linear_combination mk 1 * h - ser [] (n+1) * mk_one_mul_one_sub_eq_one ℤ

lemma closed (n : ℕ) : ser [true] n = F n (n+1) := by
  induction n with
  | zero =>
    ext z
    have : {w : List Bool | w.count true = 0 ∧ w.count false = z ∧
        ¬ [true, false, true] <:+: true :: w} = {List.replicate z false} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp [List.count_replicate], by simp,
        fun h => by simpa [List.count_replicate] using h.sublist.count_le true⟩, fun w h => ?_⟩
      have := List.count_true_add_count_false w
      exact List.eq_replicate_iff.2 ⟨by rw [← this, h.1, h.2.1, zero_add], fun b hb => by
        cases b; rfl; exact absurd hb (List.count_eq_zero.1 h.1)⟩
    simp [ser, F, this]
  | succ n ih =>
    have h := step [true] n
    have h' := step [true, false] n
    simp only [List.cons_append, List.nil_append] at h h'
    rw [h, h', show ser [true, true] n = ser [true] n by simp [ser, List.infix_cons_iff],
      show ser [true, false, true] n = 0 by ext; simp [ser, List.infix_cons_iff],
      show ser [true, false, false] (n+1) = ser [] (n+1) by simp [ser, List.infix_cons_iff],
      one, ih]
    unfold F
    linear_combination (-((1 - X + X^2)^n * mk 1 ^ (n+1))) * mk_one_mul_one_sub_eq_one ℤ

lemma coef (n : ℕ) : (a (n+1) : ℤ) = coeff (n+1) (F n (n+3)) := by
  rw [show F n (n+3) = ser [] (n+1) * mk 1 by rw [one, closed]; unfold F; ring]
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ser, a]
  rfl

lemma shift (n : ℕ) : ∀ m, coeff (n+m+1) (F n (n+m+2) * (1 - X - X)) = 0 := by
  induction n with
  | zero =>
    intro m
    rw [show F 0 (0+m+2) = mk 1 ^ (m+1+1) by simp [F], Nat.zero_add, mul_sub, mul_sub, mul_one,
      mul_comm _ X, map_sub, map_sub, coeff_succ_X_mul, mk_one_pow_eq_mk_choose_add, coeff_mk,
      coeff_mk, show m+1+(m+1) = m+1+m+1 by ring, Nat.choose_succ_succ, Nat.choose_symm_add]
    push_cast; ring
  | succ n ih =>
    intro m
    rw [show F (n+1) (n+1+m+2) = F n (n+(m+1)+2) - X * F n (n+m+2) by
        unfold F
        linear_combination (-(X * (1 - X + X^2)^n * mk 1 ^ (n+m+2)))
          * mk_one_mul_one_sub_eq_one ℤ,
      sub_mul, mul_assoc, map_sub, show n+1+m+1 = n+(m+1)+1 by ring, ih,
      show n+(m+1)+1 = n+m+1+1 by ring, coeff_succ_X_mul, ih, sub_zero]

lemma twice (n : ℕ) : coeff (n+2) (F n (n+3)) = 2 * (a (n+1) : ℤ) := by
  have h := shift n 1
  rw [mul_sub, mul_sub, mul_one, mul_comm _ X, map_sub, map_sub, coeff_succ_X_mul, ← coef] at h
  linear_combination h

end OMA.S_oeis_a225034

open OMA.S_oeis_a225034 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a225034.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have key : X * d⁄dX ℤ (F m (m+3) * (2*X - 1)) - (m+3) • (F m (m+3) * (2*X - 1))
      = (m+3) • F (m+1) (m+4) - (2*m+7) • (X * F m (m+3)) - (3*m) • (X * (X * F (m-1) (m+2))) := by
    have dg : d⁄dX ℤ (mk 1) = mk 1 ^ 2 := by
      ext k
      rw [coeff_derivative, mk_one_pow_eq_mk_choose_add]
      simp [add_comm]
    have hq : (m : ℤ⟦X⟧) * ((1 - X + X^2)^(m-1) * (1 - X + X^2)) = (m : ℤ⟦X⟧) * (1 - X + X^2)^m := by
      cases m <;> simp [pow_succ]
    simp [F, Derivation.leibniz, dg, two_mul]
    linear_combination X * mk 1 ^ (m+3) * hq - mk 1 ^ (m+2) * ((m+3) * (1 - X + X^2)^m * (1+X) * mk 1
      + 3 * m * X^2 * (1 - X + X^2)^(m-1)) * mk_one_mul_one_sub_eq_one ℤ
  have h := congrArg (coeff (m+3)) key
  have e : (m : ℤ) * coeff (m+1) (F (m-1) (m+2)) = m * (2 * a m) := by
    cases m
    · simp
    · exact congrArg _ (twice _)
  simp only [map_sub, map_nsmul, coeff_succ_X_mul, coeff_derivative] at h
  rw [show coeff (m+3) (F (m+1) (m+4)) = 2 * (a (m+2) : ℤ) from twice _,
    show coeff (m+2) (F m (m+3)) = 2 * (a (m+1) : ℤ) from twice m] at h
  norm_num at h ⊢
  linarith

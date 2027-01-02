import OMAStatements.S_oeis_a026743_c2
import Mathlib

open OMA.S_oeis_a026743_c2 PowerSeries

namespace OMA.P_oeis_a026743_c2

private def d (j : ℕ) : ℤ :=
  if j = 0 then 0 else T (2 * j) (j - 1)

private lemma T_zero_left (n : ℕ) : T n 0 = 1 := by
  rw [T]; simp

private lemma T_self (n : ℕ) : T n n = 1 := by
  rw [T]; simp

private lemma T_gt (n k : ℕ) (h : n < k) : T n k = 0 := by
  rw [T]
  have h1 : ¬ (k = 0 ∨ k = n) := by omega
  simp [h1, h]

private lemma T_eq_pascal_add : ∀ n k : ℕ,
    T n k = (n.choose k : ℤ) +
      ∑ j ∈ Finset.range n,
        if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
          d j * ((n - (2 * j + 2)).choose (k - j) : ℤ)
        else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    by_cases hk0 : k = 0 ∨ k = n
    · rcases hk0 with rfl | hkn
      · rw [T_zero_left, Nat.choose_zero_right]
        have hzero : ∀ j ∈ Finset.range n,
            (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ 0 then
              d j * ((n - (2 * j + 2)).choose (0 - j) : ℤ) else 0) = 0 := by
          intro j _; rw [if_neg (by omega)]
        rw [Finset.sum_eq_zero hzero, add_zero]; rfl
      · subst hkn
        rw [T_self, Nat.choose_self]
        have hzero : ∀ j ∈ Finset.range k,
            (if 1 ≤ j ∧ 2 * j + 2 ≤ k ∧ j ≤ k then
              d j * ((k - (2 * j + 2)).choose (k - j) : ℤ) else 0) = 0 := by
          intro j _
          split_ifs with h
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          · rfl
        rw [Finset.sum_eq_zero hzero, add_zero]; rfl
    · by_cases hlt : n < k
      · rw [T_gt n k hlt, Nat.choose_eq_zero_of_lt hlt]
        have hzero : ∀ j ∈ Finset.range n,
            (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
              d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) = 0 := by
          intro j _
          split_ifs with h
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          · rfl
        rw [Finset.sum_eq_zero hzero, add_zero]; rfl
      · have hn2 : 2 ≤ n := by omega
        have hk1 : 1 ≤ k := by omega
        have hkn : k < n := by omega
        have ih1 := ih (n - 1) (by omega) (k - 1)
        have ih2 := ih (n - 1) (by omega) k
        have hpas : (n.choose k : ℤ) = ((n - 1).choose (k - 1) : ℤ) + ((n - 1).choose k : ℤ) := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
          exact_mod_cast Nat.choose_succ_succ m r
        have hsum_add :
            (∑ j ∈ Finset.range (n - 1),
              if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k - 1 then
                d j * ((n - 1 - (2 * j + 2)).choose (k - 1 - j) : ℤ) else 0) +
            (∑ j ∈ Finset.range (n - 1),
              if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                d j * ((n - 1 - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
            ∑ j ∈ Finset.range (n - 1),
              if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h1 : 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k
          · by_cases hjk : j = k
            · subst hjk
              rw [if_neg (by omega), if_pos h1, if_pos h1, zero_add]
              simp
            · rw [if_pos (by omega), if_pos h1, if_pos h1, ← mul_add]
              congr 1
              have hsub1 : n - (2 * j + 2) = (n - 1 - (2 * j + 2)) + 1 := by omega
              have hsub2 : k - j = (k - 1 - j) + 1 := by omega
              rw [hsub1, hsub2]
              exact_mod_cast (Nat.choose_succ_succ (n - 1 - (2 * j + 2)) (k - 1 - j)).symm
          · rw [if_neg (by omega), if_neg h1, if_neg h1, add_zero]
        have hrange :
            ∑ j ∈ Finset.range n,
              (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
                d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
            (∑ j ∈ Finset.range (n - 1),
              if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) +
            (if n % 2 = 0 ∧ 2 * k + 2 = n then d k else 0) := by
          have hstep : ∑ j ∈ Finset.range n,
              (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
                d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
            ∑ j ∈ Finset.range (n - 1),
              (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
                d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [Finset.sum_range_succ, if_neg (by omega), add_zero, Nat.sub_add_cancel (by omega)]
          rw [hstep]
          by_cases hev : n % 2 = 0 ∧ 2 * k + 2 = n
          · rw [if_pos hev]
            have hkmem : k ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ hkmem, ← Finset.add_sum_erase _ _ hkmem]
            have hterm1 : (if 1 ≤ k ∧ 2 * k + 2 ≤ n ∧ k ≤ k then
                d k * ((n - (2 * k + 2)).choose (k - k) : ℤ) else 0) = d k := by
              rw [if_pos (by omega)]; simp
            have hterm2 : (if 1 ≤ k ∧ 2 * k + 2 ≤ n - 1 ∧ k ≤ k then
                d k * ((n - (2 * k + 2)).choose (k - k) : ℤ) else 0) = 0 := by
              rw [if_neg (by omega)]
            rw [hterm1, hterm2, zero_add]
            have heq : ∀ j ∈ (Finset.range (n - 1)).erase k,
                (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
                  d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
                (if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                  d j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) := by
              intro j hj
              have hne : j ≠ k := (Finset.mem_erase.mp hj).1
              have hiff : (1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k) ↔ (1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k) := by
                omega
              simp only [hiff]
            rw [Finset.sum_congr rfl heq, add_comm]
          · rw [if_neg hev, add_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h2j : 2 * j + 2 = n
            · by_cases hjk : j ≤ k
              · have hne : j ≠ k := by intro h; subst h; exact hev ⟨by omega, h2j⟩
                rw [if_neg (show ¬ (1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k) by omega)]
                split_ifs with h
                · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
                · rfl
              · rw [if_neg (by omega), if_neg (by omega)]
            · have hiff : (1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k) ↔ (1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k) := by
                omega
              simp only [hiff]
        rw [T, if_neg hk0, if_neg hlt]
        split_ifs with hev
        · rw [if_pos hev] at hrange
          have hd : T (n - 2) (k - 1) = d k := by
            unfold d
            rw [if_neg (by omega)]
            congr 1; omega
          rw [hd, ih1, ih2]
          linarith
        · rw [if_neg hev] at hrange
          rw [ih1, ih2]
          linarith

private lemma d_rec (m : ℕ) :
    d (m + 1) = ((2 * m + 2).choose m : ℤ) +
      ∑ j ∈ Finset.range (m + 1), d j * ((2 * (m - j)).choose (m - j) : ℤ) := by
  have hd : d (m + 1) = T (2 * m + 2) m := by
    unfold d; rw [if_neg (by omega), show 2 * (m + 1) = 2 * m + 2 by omega]; simp only [Nat.add_sub_cancel]
  rw [hd, T_eq_pascal_add (2 * m + 2) m]
  congr 1
  have hsub : ∑ j ∈ Finset.range (2 * m + 2),
      (if 1 ≤ j ∧ 2 * j + 2 ≤ 2 * m + 2 ∧ j ≤ m then
        d j * ((2 * m + 2 - (2 * j + 2)).choose (m - j) : ℤ) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        (if 1 ≤ j ∧ 2 * j + 2 ≤ 2 * m + 2 ∧ j ≤ m then
          d j * ((2 * m + 2 - (2 * j + 2)).choose (m - j) : ℤ) else 0) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  rw [hsub]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hj0 : j = 0
  · subst hj0; simp [d]
  · rw [if_pos (by omega)]
    rw [show 2 * m + 2 - (2 * j + 2) = 2 * (m - j) by omega]

private lemma a_odd (m : ℕ) : a (2 * m + 1) = 2 * a (2 * m) := by
  unfold a
  rw [Finset.sum_range_succ, T_self, Finset.sum_range_succ', T_zero_left]
  have hmid : ∑ k ∈ Finset.range (2 * m), T (2 * m + 1) (k + 1) =
      ∑ k ∈ Finset.range (2 * m), (T (2 * m) k + T (2 * m) (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [T]
    have h1 : ¬ (k + 1 = 0 ∨ k + 1 = 2 * m + 1) := by omega
    have h2 : ¬ (2 * m + 1 < k + 1) := by omega
    have h3 : ¬ ((2 * m + 1) % 2 = 0 ∧ 2 * (k + 1) + 2 = 2 * m + 1) := by omega
    rw [if_neg h1, if_neg h2, if_neg h3]
    simp only [Nat.add_sub_cancel]
  rw [hmid, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (2 * m + 1), T (2 * m) k =
      (∑ k ∈ Finset.range (2 * m), T (2 * m) k) + T (2 * m) (2 * m) := Finset.sum_range_succ _ _
  have h2 : ∑ k ∈ Finset.range (2 * m + 1), T (2 * m) k =
      (∑ k ∈ Finset.range (2 * m), T (2 * m) (k + 1)) + T (2 * m) 0 := Finset.sum_range_succ' _ _
  rw [T_self] at h1
  rw [T_zero_left] at h2
  linarith

private lemma a_even_succ (m : ℕ) : a (2 * m + 2) = 2 * a (2 * m + 1) + d m := by
  unfold a
  rw [Finset.sum_range_succ, T_self, Finset.sum_range_succ', T_zero_left]
  have hmid : ∑ k ∈ Finset.range (2 * m + 1), T (2 * m + 2) (k + 1) =
      (∑ k ∈ Finset.range (2 * m + 1), (T (2 * m + 1) k + T (2 * m + 1) (k + 1))) + d m := by
    by_cases hm : m = 0
    · subst hm
      simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one, T_zero_left, T_self, d, ↓reduceIte, add_zero]
      rw [T]; simp [T_zero_left, T_self]
    · have hmem : m - 1 ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hspec : T (2 * m + 2) (m - 1 + 1) = T (2 * m + 1) (m - 1) + T (2 * m + 1) (m - 1 + 1) + d m := by
        rw [T]
        have h1 : ¬ (m - 1 + 1 = 0 ∨ m - 1 + 1 = 2 * m + 2) := by omega
        have h2 : ¬ (2 * m + 2 < m - 1 + 1) := by omega
        have h3 : (2 * m + 2) % 2 = 0 ∧ 2 * (m - 1 + 1) + 2 = 2 * m + 2 := by omega
        rw [if_neg h1, if_neg h2, if_pos h3]
        have h4 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
        have h5 : 2 * m + 2 - 2 = 2 * m := by omega
        have h6 : m - 1 + 1 - 1 = m - 1 := by omega
        rw [h4, h5, h6]
        unfold d; rw [if_neg hm]; ring
      have hrest : ∑ k ∈ (Finset.range (2 * m + 1)).erase (m - 1), T (2 * m + 2) (k + 1) =
          ∑ k ∈ (Finset.range (2 * m + 1)).erase (m - 1), (T (2 * m + 1) k + T (2 * m + 1) (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ m - 1 := (Finset.mem_erase.mp hk).1
        have hlt : k < 2 * m + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
        rw [T]
        have h1 : ¬ (k + 1 = 0 ∨ k + 1 = 2 * m + 2) := by omega
        have h2 : ¬ (2 * m + 2 < k + 1) := by omega
        have h3 : ¬ ((2 * m + 2) % 2 = 0 ∧ 2 * (k + 1) + 2 = 2 * m + 2) := by omega
        rw [if_neg h1, if_neg h2, if_neg h3]
        simp only [Nat.add_sub_cancel, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
      rw [hspec, hrest]; ring
  rw [hmid, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (2 * m + 2), T (2 * m + 1) k =
      (∑ k ∈ Finset.range (2 * m + 1), T (2 * m + 1) k) + T (2 * m + 1) (2 * m + 1) :=
    Finset.sum_range_succ _ _
  have h2 : ∑ k ∈ Finset.range (2 * m + 2), T (2 * m + 1) k =
      (∑ k ∈ Finset.range (2 * m + 1), T (2 * m + 1) (k + 1)) + T (2 * m + 1) 0 :=
    Finset.sum_range_succ' _ _
  rw [T_self] at h1
  rw [T_zero_left] at h2
  linarith

private noncomputable def B_gf : ℚ⟦X⟧ :=
  mk fun r => if r % 2 = 0 then ((2 * (r / 2)).choose (r / 2) : ℚ) else 0

private noncomputable def E_gf : ℚ⟦X⟧ :=
  mk fun r => if r % 2 = 0 ∧ 2 ≤ r then (r.choose (r / 2 - 1) : ℚ) else 0

private noncomputable def D_gf : ℚ⟦X⟧ :=
  mk fun r => if r % 2 = 0 then (d (r / 2) : ℚ) else 0

private noncomputable def G_gf : ℚ⟦X⟧ := mk fun n => (a n : ℚ)

private lemma B_sq : (1 - 4 * X ^ 2) * B_gf ^ 2 = 1 := by
  have hode : (1 - 4 * X ^ 2) * d⁄dX ℚ B_gf = 4 * X * B_gf := by
    ext r
    simp only [sub_mul, one_mul, map_sub, pow_two, mul_assoc,
      show (4 : ℚ⟦X⟧) = C 4 from rfl, coeff_C_mul]
    rcases r with _ | r
    · simp [B_gf, coeff_derivative, coeff_zero_eq_constantCoeff]
    · simp only [coeff_succ_X_mul, coeff_derivative, B_gf, coeff_mk]
      rcases r with _ | r
      · simp [coeff_zero_eq_constantCoeff]; norm_num
      · simp only [coeff_succ_X_mul, coeff_derivative, coeff_mk]
        by_cases hev : r % 2 = 0
        · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
          have h1 : (2 * m + 1 + 1 + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
          simp [h1, h2]
        · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
          have h1 : (2 * m + 1 + 1 + 1 + 1) % 2 = 0 := by omega
          have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
          have h3 : (2 * m + 1 + 1 + 1 + 1) / 2 = m + 2 := by omega
          have h4 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          rw [if_pos h1, if_pos h2, h3, h4]
          have hch : ((2 * (m + 2)).choose (m + 2) : ℚ) * ((m + 2 : ℕ) : ℚ) =
              2 * (2 * (m : ℚ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℚ) := by
            simp only [Nat.cast_choose (K := ℚ) (by omega : m + 2 ≤ 2 * (m + 2)),
              Nat.cast_choose (K := ℚ) (by omega : m + 1 ≤ 2 * (m + 1))]
            rw [show 2 * (m + 2) - (m + 2) = m + 2 by omega,
              show 2 * (m + 1) - (m + 1) = m + 1 by omega,
              show 2 * (m + 2) = 2 * m + 4 by omega,
              show 2 * (m + 1) = 2 * m + 2 by omega]
            simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
            have : (((m + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
            have : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp; ring
          push_cast at hch ⊢
          linarith
  have hd : d⁄dX ℚ ((1 - 4 * X ^ 2) * B_gf ^ 2) = 0 := by
    have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := by
      rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
    simp [Derivation.leibniz, Derivation.leibniz_pow, z]
    linear_combination 2 * B_gf * hode
  ext n
  rcases n with _ | n
  · simp [B_gf, pow_two, coeff_zero_eq_constantCoeff]
  · have := congrArg (coeff n) hd
    rw [coeff_derivative, map_zero] at this
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp this).resolve_right hn
    simpa [coeff_one, Nat.succ_ne_zero] using h0

private lemma E_eq_B : 2 * X ^ 2 * E_gf = (1 - 2 * X ^ 2) * B_gf - 1 := by
  ext r
  simp only [sub_mul, one_mul, map_sub, pow_two, mul_assoc,
    show (2 : ℚ⟦X⟧) = C 2 from rfl, coeff_C_mul]
  rcases r with _ | _ | r
  · simp [B_gf, E_gf, coeff_zero_eq_constantCoeff]
  · simp [B_gf, E_gf, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
  · simp only [coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero, E_gf, B_gf, coeff_mk]
    by_cases hev : r % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
      rcases m with _ | m
      · simp
      · have h1 : (2 * (m + 1)) % 2 = 0 ∧ 2 ≤ 2 * (m + 1) := by omega
        have h2 : (2 * (m + 1) + 1 + 1) % 2 = 0 := by omega
        have h3 : (2 * (m + 1)) % 2 = 0 := by omega
        rw [if_pos h1, if_pos h2, if_pos h3]
        rw [show 2 * (m + 1) / 2 - 1 = m by omega,
          show (2 * (m + 1) + 1 + 1) / 2 = m + 2 by omega,
          show 2 * (m + 1) / 2 = m + 1 by omega]
        simp only [Nat.cast_choose (K := ℚ) (by omega : m ≤ 2 * (m + 1)),
          Nat.cast_choose (K := ℚ) (by omega : m + 2 ≤ 2 * (m + 2)),
          Nat.cast_choose (K := ℚ) (by omega : m + 1 ≤ 2 * (m + 1))]
        rw [show 2 * (m + 1) - m = m + 2 by omega,
          show 2 * (m + 2) - (m + 2) = m + 2 by omega,
          show 2 * (m + 1) - (m + 1) = m + 1 by omega,
          show 2 * (m + 2) = 2 * m + 4 by omega,
          show 2 * (m + 1) = 2 * m + 2 by omega]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        have : ((m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp; ring
    · have h1 : ¬ (r % 2 = 0 ∧ 2 ≤ r) := by omega
      have h2 : (r + 1 + 1) % 2 ≠ 0 := by omega
      simp [h1, h2, hev]

private lemma D_eq : D_gf = E_gf + X ^ 2 * D_gf * B_gf := by
  ext r
  rw [map_add, pow_two, mul_assoc, mul_assoc]
  rcases r with _ | _ | r
  · simp [D_gf, E_gf, d, coeff_zero_eq_constantCoeff]
  · simp [D_gf, E_gf, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
  · simp only [coeff_succ_X_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i D_gf * coeff j B_gf)]
    by_cases hev : r % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
      have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
      have h2 : (2 * m + 1 + 1) % 2 = 0 ∧ 2 ≤ 2 * m + 1 + 1 := by omega
      conv_lhs => simp only [D_gf, coeff_mk, if_pos h1]
      conv_rhs => rw [show coeff (2 * m + 1 + 1) E_gf = ((2 * m + 2).choose m : ℚ) by
        simp only [E_gf, coeff_mk, if_pos h2]
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, show (2 * m + 2) / 2 - 1 = m by omega]]
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
      have hsum : ∑ i ∈ Finset.range (2 * m + 1), coeff i D_gf * coeff (2 * m - i) B_gf =
          ∑ j ∈ Finset.range (m + 1), (d j : ℚ) * ((2 * (m - j)).choose (m - j) : ℚ) := by
        have hsplit : ∑ i ∈ Finset.range (2 * m + 1), coeff i D_gf * coeff (2 * m - i) B_gf =
            ∑ i ∈ (Finset.range (m + 1)).image (2 * ·), coeff i D_gf * coeff (2 * m - i) B_gf := by
          symm
          apply Finset.sum_subset
          · intro x hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_range] at hj ⊢; omega
          · intro x hx hnot
            by_cases hx2 : x % 2 = 0
            · exfalso; apply hnot
              rw [Finset.mem_image]
              exact ⟨x / 2, Finset.mem_range.mpr (by rw [Finset.mem_range] at hx; omega), by omega⟩
            · simp [D_gf, hx2]
        rw [hsplit, Finset.sum_image (fun _ _ _ _ h => by omega)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [D_gf, B_gf, coeff_mk, show (2 * j) % 2 = 0 by omega,
          show (2 * m - 2 * j) % 2 = 0 by omega, ↓reduceIte,
          show 2 * j / 2 = j by omega, show (2 * m - 2 * j) / 2 = m - j by omega]
      rw [hsum]
      exact_mod_cast d_rec m
    · have h1 : (r + 1 + 1) % 2 ≠ 0 := by omega
      have h2 : ¬ ((r + 1 + 1) % 2 = 0 ∧ 2 ≤ r + 1 + 1) := by omega
      have hL0 : coeff (r + 1 + 1) D_gf = 0 := by simp [D_gf, h1]
      have hE0 : coeff (r + 1 + 1) E_gf = 0 := by simp [E_gf, h1]
      rw [hL0, hE0, zero_add]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hi2 : i % 2 = 0
      · have hsub : (r - i) % 2 ≠ 0 := by omega
        simp [B_gf, hsub]
      · simp [D_gf, hi2]

private lemma G_eq : G_gf * (1 - 4 * X ^ 2) = (1 + 2 * X) * (1 + X ^ 2 * D_gf) := by
  ext n
  have hL : coeff n (G_gf * (1 - 4 * X ^ 2)) =
      if n < 2 then (a n : ℚ) else (a n : ℚ) - 4 * (a (n - 2) : ℚ) := by
    rw [mul_sub, mul_one, map_sub, mul_comm G_gf, pow_two, mul_assoc, mul_assoc,
      show (4 : ℚ⟦X⟧) = C 4 from rfl, coeff_C_mul]
    rcases n with _ | _ | n
    · simp [G_gf, coeff_zero_eq_constantCoeff]
    · simp [G_gf, coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    · simp [G_gf, coeff_succ_X_mul]
  have hR : coeff n ((1 + 2 * X) * (1 + X ^ 2 * D_gf)) =
      if n = 0 then 1 else if n = 1 then 2
      else if n % 2 = 0 then (d (n / 2 - 1) : ℚ) else 2 * (d (n / 2 - 1) : ℚ) := by
    have hexp : (1 + 2 * X) * (1 + X ^ 2 * D_gf) =
        1 + 2 * X + X ^ 2 * D_gf + 2 * X ^ 3 * D_gf := by ring
    rw [hexp]
    rcases n with _ | _ | _ | n
    · simp [pow_two, pow_succ, coeff_zero_eq_constantCoeff]
    · simp [pow_two, pow_succ, mul_assoc, show (2 : ℚ⟦X⟧) = C 2 from rfl,
        coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    · simp [pow_two, pow_succ, mul_assoc, show (2 : ℚ⟦X⟧) = C 2 from rfl,
        coeff_succ_X_mul, coeff_zero_eq_constantCoeff, D_gf, d]
    · simp only [map_add, pow_two, pow_succ, mul_assoc, show (2 : ℚ⟦X⟧) = C 2 from rfl,
        coeff_C_mul, coeff_succ_X_mul, coeff_one, coeff_X, Nat.succ_ne_zero, ↓reduceIte,
        show n + 1 + 1 + 1 ≠ 1 by omega, zero_add, D_gf, coeff_mk]
      by_cases hev : (n + 1) % 2 = 0
      · have h1 : (n + 1 + 1 + 1) % 2 = 0 := by omega
        have h2 : n % 2 ≠ 0 := by omega
        have h3 : (n + 1) / 2 = (n + 1 + 1 + 1) / 2 - 1 := by omega
        simp [h1, h2, hev, h3]
      · have h1 : (n + 1 + 1 + 1) % 2 ≠ 0 := by omega
        have h2 : n % 2 = 0 := by omega
        have h3 : n / 2 = (n + 1 + 1 + 1) / 2 - 1 := by omega
        simp [h1, h2, hev, h3]
  rw [hL, hR]
  rcases n with _ | _ | n
  · simp [a, T_zero_left]
  · simp [a, Finset.sum_range_succ, T_zero_left, T_self]
  · simp only [show ¬ (n + 2 < 2) by omega, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega,
      ↓reduceIte, Nat.add_sub_cancel]
    by_cases hev : (n + 2) % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      subst hm
      rw [if_pos hev, show (2 * m + 2) / 2 - 1 = m by omega,
        show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 2 - 2 = 2 * m by omega]
      have h1 := a_even_succ m
      have h2 := a_odd m
      have h1q : (a (2 * m + 2) : ℚ) = 2 * (a (2 * m + 1) : ℚ) + (d m : ℚ) := by exact_mod_cast h1
      have h2q : (a (2 * m + 1) : ℚ) = 2 * (a (2 * m) : ℚ) := by exact_mod_cast h2
      linarith
    · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      subst hm
      rw [if_neg hev, show (2 * m + 1 + 2) / 2 - 1 = m by omega,
        show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega]
      have h1 := a_odd (m + 1)
      have h2 := a_even_succ m
      have h1q : (a (2 * (m + 1) + 1) : ℚ) = 2 * (a (2 * (m + 1)) : ℚ) := by exact_mod_cast h1
      have h2q : (a (2 * m + 2) : ℚ) = 2 * (a (2 * m + 1) : ℚ) + (d m : ℚ) := by exact_mod_cast h2
      have h4 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h1q, h4, h2q]
      ring

end OMA.P_oeis_a026743_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a026743_c2.main := by
  intro n hn
  set B := OMA.P_oeis_a026743_c2.B_gf
  set E := OMA.P_oeis_a026743_c2.E_gf
  set D := OMA.P_oeis_a026743_c2.D_gf
  set G := OMA.P_oeis_a026743_c2.G_gf
  set R : ℚ⟦X⟧ := (1 + 2 * X) * B
  have hB := OMA.P_oeis_a026743_c2.B_sq
  have hE := OMA.P_oeis_a026743_c2.E_eq_B
  have hD := OMA.P_oeis_a026743_c2.D_eq
  have hG := OMA.P_oeis_a026743_c2.G_eq
  have h1 : (1 - 2 * X) * R ^ 2 = 1 + 2 * X := by
    linear_combination (1 + 2 * X) * hB
  have h2 : 2 * (1 - 4 * X ^ 2 - X ^ 4) * G = (1 - 3 * X ^ 2) * R + (1 + 2 * X) * (1 + X ^ 2) := by
    have hmul : (1 - 4 * X ^ 2) * (2 * (1 - 4 * X ^ 2 - X ^ 4) * G -
        ((1 - 3 * X ^ 2) * R + (1 + 2 * X) * (1 + X ^ 2))) = 0 := by
      linear_combination
        2 * (1 - 4 * X ^ 2 - X ^ 4) * hG
        + (1 + 2 * X) * (1 - 4 * X ^ 2) * (1 + X ^ 2 * B) * (2 * X ^ 2 * hD + hE)
        + (1 + 2 * X) * (2 * X ^ 6 * D + X ^ 2 * (1 - 2 * X ^ 2)) * hB
    have hne : (1 - 4 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp [pow_two] at this
    have h0 := (mul_eq_zero.mp hmul).resolve_left hne
    linear_combination h0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have z : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have t1 := congrArg (d⁄dX ℚ) h2
  have t2 := congrArg (d⁄dX ℚ) h1
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at t1 t2
  have e1 : (2 - 8 * X ^ 2) * d⁄dX ℚ R = 4 * R := by
    linear_combination (1 - 2 * X) * R * t2 + (2 * R + (-2 + 4 * X) * d⁄dX ℚ R) * h1
  have key : -4 * G + 4 * d⁄dX ℚ (X * G) - 8 * (X * G) + 36 * (X * (X * G)) - 44 * (X * (X * d⁄dX ℚ (X * G))) + 56 * (X * (X * (X * G))) - 140 * (X * (X * (X * (X * G)))) + 156 * (X * (X * (X * (X * d⁄dX ℚ (X * G))))) - 88 * (X * (X * (X * (X * (X * G))))) + 252 * (X * (X * (X * (X * (X * (X * G)))))) - 164 * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G))))))) - 24 * (X * (X * (X * (X * (X * (X * (X * G))))))) - 48 * (X * (X * (X * (X * (X * (X * (X * (X * G)))))))) - 48 * (X * (X * (X * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G))))))))) = 8 * X ^ 2 + 16 * X ^ 3 - 48 * X ^ 4 - 96 * X ^ 5 + 24 * X ^ 6 + 48 * X ^ 7 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination (2 * X - 14 * X ^ 3 + 24 * X ^ 5) * t1 + (X - 6 * X ^ 3 + 9 * X ^ 5) * e1 + (-4 * X + 12 * X ^ 2 + 12 * X ^ 3 - 48 * X ^ 4) * h2
  have hcoeff := congrArg (coeff (m + 8)) key
  have hq :
      ((m + 8 : ℕ) : ℚ) * (a (m + 8) : ℚ) - 2 * (a (m + 8 - 1) : ℚ)
      + (-11 * ((m + 8 : ℕ) : ℚ) + 20) * (a (m + 8 - 2) : ℚ)
      + 14 * (a (m + 8 - 3) : ℚ)
      + (39 * ((m + 8 : ℕ) : ℚ) - 152) * (a (m + 8 - 4) : ℚ)
      - 22 * (a (m + 8 - 5) : ℚ)
      + (-41 * ((m + 8 : ℕ) : ℚ) + 268) * (a (m + 8 - 6) : ℚ)
      - 6 * (a (m + 8 - 7) : ℚ)
      + 12 * (-((m + 8 : ℕ) : ℚ) + 6) * (a (m + 8 - 8) : ℚ) = 0 := by
    simp [G, OMA.P_oeis_a026743_c2.G_gf, ← map_ofNat (C (R := ℚ)), coeff_derivative, coeff_X,
      -Derivation.leibniz] at hcoeff
    push_cast at hcoeff ⊢
    linear_combination (1 / 4 : ℚ) * hcoeff
  exact_mod_cast hq

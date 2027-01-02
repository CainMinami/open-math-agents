import OMAStatements.S_oeis_a026672_c2
import Mathlib

open OMA.S_oeis_a026672_c2 PowerSeries

namespace OMA.P_oeis_a026672_c2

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
          b j * ((n - (2 * j + 2)).choose (k - j) : ℤ)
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
              b j * ((n - (2 * j + 2)).choose (0 - j) : ℤ) else 0) = 0 := by
          intro j _; rw [if_neg (by omega)]
        rw [Finset.sum_eq_zero hzero, add_zero]; rfl
      · subst hkn
        rw [T_self, Nat.choose_self]
        have hzero : ∀ j ∈ Finset.range k,
            (if 1 ≤ j ∧ 2 * j + 2 ≤ k ∧ j ≤ k then
              b j * ((k - (2 * j + 2)).choose (k - j) : ℤ) else 0) = 0 := by
          intro j _
          split_ifs with h
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          · rfl
        rw [Finset.sum_eq_zero hzero, add_zero]; rfl
    · by_cases hlt : n < k
      · rw [T_gt n k hlt, Nat.choose_eq_zero_of_lt hlt]
        have hzero : ∀ j ∈ Finset.range n,
            (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
              b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) = 0 := by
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
                b j * ((n - 1 - (2 * j + 2)).choose (k - 1 - j) : ℤ) else 0) +
            (∑ j ∈ Finset.range (n - 1),
              if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                b j * ((n - 1 - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
            ∑ j ∈ Finset.range (n - 1),
              if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0 := by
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
                b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
            (∑ j ∈ Finset.range (n - 1),
              if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) +
            (if n % 2 = 0 ∧ 2 * k + 2 = n then b k else 0) := by
          have hstep : ∑ j ∈ Finset.range n,
              (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
                b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
            ∑ j ∈ Finset.range (n - 1),
              (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
                b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [Finset.sum_range_succ, if_neg (by omega), add_zero, Nat.sub_add_cancel (by omega)]
          rw [hstep]
          by_cases hev : n % 2 = 0 ∧ 2 * k + 2 = n
          · rw [if_pos hev]
            have hkmem : k ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
            rw [← Finset.add_sum_erase _ _ hkmem, ← Finset.add_sum_erase _ _ hkmem]
            have hterm1 : (if 1 ≤ k ∧ 2 * k + 2 ≤ n ∧ k ≤ k then
                b k * ((n - (2 * k + 2)).choose (k - k) : ℤ) else 0) = b k := by
              rw [if_pos (by omega)]; simp
            have hterm2 : (if 1 ≤ k ∧ 2 * k + 2 ≤ n - 1 ∧ k ≤ k then
                b k * ((n - (2 * k + 2)).choose (k - k) : ℤ) else 0) = 0 := by
              rw [if_neg (by omega)]
            rw [hterm1, hterm2, zero_add]
            have heq : ∀ j ∈ (Finset.range (n - 1)).erase k,
                (if 1 ≤ j ∧ 2 * j + 2 ≤ n ∧ j ≤ k then
                  b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) =
                (if 1 ≤ j ∧ 2 * j + 2 ≤ n - 1 ∧ j ≤ k then
                  b j * ((n - (2 * j + 2)).choose (k - j) : ℤ) else 0) := by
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
          have hd : T (n - 2) (k - 1) = b k := by
            unfold b
            rw [if_neg (by omega)]
            congr 1; omega
          rw [hd, ih1, ih2]
          linarith
        · rw [if_neg hev] at hrange
          rw [ih1, ih2]
          linarith

private lemma b_rec (m : ℕ) :
    b (m + 1) = ((2 * m + 2).choose m : ℤ) +
      ∑ j ∈ Finset.range (m + 1), b j * ((2 * (m - j)).choose (m - j) : ℤ) := by
  have hd : b (m + 1) = T (2 * m + 2) m := by
    unfold b; rw [if_neg (by omega), show 2 * (m + 1) = 2 * m + 2 by omega]; simp only [Nat.add_sub_cancel]
  rw [hd, T_eq_pascal_add (2 * m + 2) m]
  congr 1
  have hsub : ∑ j ∈ Finset.range (2 * m + 2),
      (if 1 ≤ j ∧ 2 * j + 2 ≤ 2 * m + 2 ∧ j ≤ m then
        b j * ((2 * m + 2 - (2 * j + 2)).choose (m - j) : ℤ) else 0) =
      ∑ j ∈ Finset.range (m + 1),
        (if 1 ≤ j ∧ 2 * j + 2 ≤ 2 * m + 2 ∧ j ≤ m then
          b j * ((2 * m + 2 - (2 * j + 2)).choose (m - j) : ℤ) else 0) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  rw [hsub]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hj0 : j = 0
  · subst hj0; simp [b]
  · rw [if_pos (by omega)]
    rw [show 2 * m + 2 - (2 * j + 2) = 2 * (m - j) by omega]

private noncomputable def B : ℚ⟦X⟧ :=
  mk fun r => ((2 * r).choose r : ℚ)

private noncomputable def E : ℚ⟦X⟧ :=
  mk fun r => if r = 0 then 0 else ((2 * r).choose (r - 1) : ℚ)

private noncomputable def G : ℚ⟦X⟧ :=
  mk fun r => (b r : ℚ)

private lemma B_sq : (1 - 4 * X) * B ^ 2 = 1 := by
  have hode : (1 - 4 * X) * d⁄dX ℚ B = 2 * B := by
    ext r
    simp only [sub_mul, one_mul, map_sub, mul_assoc,
      show (4 : ℚ⟦X⟧) = C 4 from rfl, show (2 : ℚ⟦X⟧) = C 2 from rfl, coeff_C_mul]
    rw [coeff_derivative]
    rcases r with _ | r
    · simp [B, coeff_zero_eq_constantCoeff]
    · rw [coeff_succ_X_mul, coeff_derivative]
      simp only [B, coeff_mk]
      have hch : ((2 * (r + 2)).choose (r + 2) : ℚ) * ((r + 2 : ℕ) : ℚ) =
          2 * (2 * (r : ℚ) + 3) * ((2 * (r + 1)).choose (r + 1) : ℚ) := by
        simp only [Nat.cast_choose (K := ℚ) (by omega : r + 2 ≤ 2 * (r + 2)),
          Nat.cast_choose (K := ℚ) (by omega : r + 1 ≤ 2 * (r + 1))]
        rw [show 2 * (r + 2) - (r + 2) = r + 2 by omega,
          show 2 * (r + 1) - (r + 1) = r + 1 by omega,
          show 2 * (r + 2) = 2 * r + 4 by omega,
          show 2 * (r + 1) = 2 * r + 2 by omega]
        simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        have : (((r + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
        have : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp; ring
      push_cast at hch ⊢
      linarith
  have hd : d⁄dX ℚ ((1 - 4 * X) * B ^ 2) = 0 := by
    have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := by
      rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
    simp [Derivation.leibniz, Derivation.leibniz_pow, z]
    linear_combination 2 * B * hode
  ext n
  rcases n with _ | n
  · simp [B, pow_two, coeff_zero_eq_constantCoeff]
  · have := congrArg (coeff n) hd
    rw [coeff_derivative, map_zero] at this
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp this).resolve_right hn
    simpa [coeff_one, Nat.succ_ne_zero] using h0

private lemma E_eq_B : 2 * X * E = (1 - 2 * X) * B - 1 := by
  ext r
  simp only [sub_mul, one_mul, map_sub, mul_assoc,
    show (2 : ℚ⟦X⟧) = C 2 from rfl, coeff_C_mul]
  rcases r with _ | r
  · simp [B, E, coeff_zero_eq_constantCoeff]
  · simp only [coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero, E, B, coeff_mk]
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp only [Nat.cast_choose (K := ℚ) (by omega : r ≤ 2 * (r + 1)),
        Nat.cast_choose (K := ℚ) (by omega : r + 2 ≤ 2 * (r + 2)),
        Nat.cast_choose (K := ℚ) (by omega : r + 1 ≤ 2 * (r + 1))]
      rw [show 2 * (r + 1) - r = r + 2 by omega,
        show 2 * (r + 2) - (r + 2) = r + 2 by omega,
        show 2 * (r + 1) - (r + 1) = r + 1 by omega,
        show 2 * (r + 2) = 2 * r + 4 by omega,
        show 2 * (r + 1) = 2 * r + 2 by omega]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      have : ((r.factorial : ℕ) : ℚ) ≠ 0 := by positivity
      have : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp; ring

private lemma G_eq : G = E + X * G * B := by
  ext r
  rw [map_add, mul_assoc]
  rcases r with _ | m
  · simp [G, E, b, coeff_zero_eq_constantCoeff]
  · simp only [coeff_succ_X_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i G * coeff j B)]
    simp only [G, E, coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrec := b_rec m
    have hq : (b (m + 1) : ℚ) = ((2 * m + 2).choose m : ℚ) +
        ∑ j ∈ Finset.range (m + 1), (b j : ℚ) * ((2 * (m - j)).choose (m - j) : ℚ) := by
      exact_mod_cast hrec
    rw [hq, show 2 * (m + 1) = 2 * m + 2 by omega]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [G, B]

end OMA.P_oeis_a026672_c2

open OMA.P_oeis_a026672_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026672_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let S : ℚ⟦X⟧ := (1 - 4 * X) * B
  have h1 : S ^ 2 = 1 - 4 * X := by
    dsimp only [S]
    calc ((1 - 4 * X) * B) ^ 2
        = (1 - 4 * X) * ((1 - 4 * X) * B ^ 2) := by ring
      _ = 1 - 4 * X := by rw [B_sq, mul_one]
  have hD : (-2 * X + 8 * X ^ 2 + 2 * X ^ 3) * G = 1 - 5 * X + 2 * X ^ 2 + (-1 + 3 * X) * S := by
    have hrel : 2 * X * (1 - 4 * X - X * S) * G = (1 - 2 * X) * S - (1 - 4 * X) := by
      have hG := congrArg (fun p => 2 * X * (1 - 4 * X) * p) G_eq
      have hE := congrArg (fun p => (1 - 4 * X) * p) E_eq_B
      dsimp only [S]
      linear_combination hG + hE
    have h14 : (1 - 4 * X : ℚ⟦X⟧) ≠ 0 := fun h => by
      have := congrArg constantCoeff h
      simp at this
    apply mul_left_cancel₀ h14
    linear_combination (1 - 4 * X + X * S) * (-hrel) - 2 * X ^ 3 * G * h1 - (1 - 2 * X) * X * h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, ← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : d⁄dX ℚ G * (-X + 11 * X ^ 2 - 39 * X ^ 3 + 41 * X ^ 4 + 12 * X ^ 5) +
      G * (-1 + 10 * X - 27 * X ^ 2 + 8 * X ^ 3 + 18 * X ^ 4) = -2 * X + 6 * X ^ 2 + 6 * X ^ 3 := by
    apply mul_left_cancel₀ (show (-4 : ℚ⟦X⟧) ≠ 0 by simp [← map_ofNat C])
    linear_combination (-2 + 14 * X - 24 * X ^ 2) * e2 + (-10 + 36 * X) * hD +
      (1 - 6 * X + 9 * X ^ 2) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, ← map_ofNat C] at d1
  simp only [map_ofNat] at d1
  have h2 : d⁄dX ℚ (d⁄dX ℚ G) * (-X ^ 2 + 8 * X ^ 3 - 15 * X ^ 4 - 4 * X ^ 5) +
      d⁄dX ℚ G * (4 * X - 22 * X ^ 2 + 24 * X ^ 3 - 2 * X ^ 4) +
      G * (6 - 32 * X + 12 * X ^ 2 + 12 * X ^ 3) = 10 * X + 6 * X ^ 2 :=
    mul_left_cancel₀ (show (3 * X - 1 : ℚ⟦X⟧) ≠ 0 from
      fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h)
      (by linear_combination 6 * h - X * d1)
  have hc := congrArg (coeff (m + 3)) h2
  have hq :
      (6 + 5 * ((m + 3 : ℕ) : ℚ) - ((m + 3 : ℕ) : ℚ) ^ 2) * (b (m + 3) : ℚ)
      + (6 - 46 * ((m + 3 : ℕ) : ℚ) + 8 * ((m + 3 : ℕ) : ℚ) ^ 2) * (b (m + 2) : ℚ)
      + (-126 + 99 * ((m + 3 : ℕ) : ℚ) - 15 * ((m + 3 : ℕ) : ℚ) ^ 2) * (b (m + 1) : ℚ)
      + (-30 + 26 * ((m + 3 : ℕ) : ℚ) - 4 * ((m + 3 : ℕ) : ℚ) ^ 2) * (b m : ℚ) = 0 := by
    rcases m with _ | _ | m <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C, G] at hc ⊢ <;>
    linarith
  have hsub1 : m + 3 - 1 = m + 2 := by omega
  have hsub2 : m + 3 - 2 = m + 1 := by omega
  have hsub3 : m + 3 - 3 = m := by omega
  rw [hsub1, hsub2, hsub3]
  exact_mod_cast hq

import OMAStatements.S_oeis_a387957
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A387957Proof

open Finset PowerSeries
open scoped BigOperators

abbrev Multiplicities (n : ℕ) := Fin n → Fin 4 → Fin (n + 1)

def size {n : ℕ} (m : Multiplicities n) : ℕ :=
  ∑ j : Fin n, ∑ c : Fin 4, (j.val + 1) * (m j c).val

def colour {n : ℕ} (m : Multiplicities n) : ℕ :=
  ∑ j : Fin n, ∑ c : Fin 4, c.val * (m j c).val

def flip (n : ℕ) : Multiplicities n ≃ Multiplicities n where
  toFun m j c := m j (Equiv.swap 1 3 c)
  invFun m j c := m j (Equiv.swap 1 3 c)
  left_inv m := by funext j c; simp [Equiv.swap_apply_self]
  right_inv m := by funext j c; simp [Equiv.swap_apply_self]

lemma flip_zero : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
lemma flip_two : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide

lemma size_flip (n : ℕ) (m : Multiplicities n) : size (flip n m) = size m := by
  unfold size
  apply sum_congr rfl
  intro j _
  simp [Fin.sum_univ_four, flip, flip_zero, flip_two]
  ring

lemma colour_flip (n : ℕ) (m : Multiplicities n) :
    (colour (flip n m) % 4 = 3) ↔ (colour m % 4 = 1) := by
  have h : colour (flip n m) + colour m =
      4 * ∑ j : Fin n, ((m j 1).val + (m j 2).val + (m j 3).val) := by
    unfold colour
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    simp [Fin.sum_univ_four, flip, flip_zero, flip_two]
    ring
  omega

def count (n r : ℕ) : ℚ :=
  ∑ m : Multiplicities n, if size m = n ∧ colour m % 4 = r then 1 else 0

lemma count_one (n : ℕ) : count n 1 = (OMA.S_oeis_a387957.a n : ℚ) := by
  unfold count
  rw [← sum_filter]
  simp [size, colour, OMA.S_oeis_a387957.a]
  congr 1

lemma count_odd (n : ℕ) : count n 1 = count n 3 := by
  unfold count
  apply Fintype.sum_equiv (flip n)
  intro m
  simp only [size_flip, colour_flip]

lemma parity_weight (c : ℕ) :
    (1 : ℚ) - (-1 : ℚ) ^ c =
      2 * (if c % 4 = 1 then 1 else 0) + 2 * (if c % 4 = 3 then 1 else 0) := by
  have h : (-1 : ℚ) ^ c = (-1 : ℚ) ^ (c % 4) := by
    conv_lhs => rw [← Nat.mod_add_div c 4]
    rw [pow_add, pow_mul]
    norm_num
  rw [h]
  have hbound : c % 4 < 4 := Nat.mod_lt c (by decide)
  interval_cases hmod : c % 4 <;> norm_num [hmod]

abbrev Series := PowerSeries ℚ

noncomputable def base (q : ℚ) (j : ℕ) (c : Fin 4) : Series :=
  C (q ^ c.val) * X ^ (j + 1)

noncomputable def weighted (n : ℕ) (q : ℚ) : Series :=
  ∏ j : Fin n, ∏ c : Fin 4, ∑ k : Fin (n + 1), base q j.val c ^ k.val

lemma coeff_weighted (n : ℕ) (q : ℚ) :
    coeff n (weighted n q) =
      ∑ m : Multiplicities n, if size m = n then q ^ colour m else 0 := by
  simp only [weighted, Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [base, size, colour, mul_pow, ← map_pow, ← pow_mul, prod_mul_distrib,
    ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul_X_pow, eq_comm]

lemma coefficient_count (n : ℕ) :
    coeff n (weighted n 1) - coeff n (weighted n (-1)) =
      4 * (OMA.S_oeis_a387957.a n : ℚ) := by
  rw [coeff_weighted, coeff_weighted, ← sum_sub_distrib]
  calc
    _ = 2 * count n 1 + 2 * count n 3 := by
      unfold count
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      by_cases h : size m = n
      · simp only [h, if_true, one_pow, true_and]
        exact parity_weight (colour m)
      · simp [h]
    _ = _ := by rw [← count_odd, count_one]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a390217.lean (geometric factors and product congruence)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b85fd0737474990d43daa318e473060b764126b/proofs/oeis-a389343.lean (geometric factors and coefficient extraction)
/-- Truncation of a geometric factor. -/
lemma geom (n j : ℕ) (z : ℚ) : (X : Series) ^ (n + 1) ∣
    (∑ k : Fin (n + 1), (C z * X ^ (j + 1) : Series) ^ k.val) - (1 - C z * X ^ (j + 1))⁻¹ := by
  let y : Series := C z * X ^ (j + 1)
  change _ ∣ (∑ k : Fin (n + 1), y ^ k.val) - (1 - y)⁻¹
  rw [Fin.sum_univ_eq_sum_range]
  have hc : constantCoeff (1 - y) ≠ 0 := by simp [y, pow_succ]
  have e := (eq_mul_inv_iff_mul_eq hc).2 (geom_sum_mul_neg y (n + 1))
  rw [e, sub_mul, one_mul, sub_sub_cancel_left, dvd_neg]
  apply Dvd.dvd.mul_right
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [y, pow_succ])) _

/-- Transport the product through the quotient by the truncation ideal. -/
lemma prod_dvd {ι : Type*} [Fintype ι] (r : Series) (f g : ι → Series) (h : ∀ i, r ∣ f i - g i) :
    r ∣ (∏ i, f i) - ∏ i, g i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at *
  simpa only [map_prod] using prod_congr rfl (fun i _ => h i)

lemma coeff_geometric (n : ℕ) (q : ℚ) :
    coeff n (weighted n q) =
      coeff n (∏ j : Fin n, ∏ c : Fin 4, (1 - base q j.val c)⁻¹) := by
  have hd : (X : Series) ^ (n + 1) ∣ weighted n q -
      ∏ j : Fin n, ∏ c : Fin 4, (1 - base q j.val c)⁻¹ :=
    prod_dvd _ _ _ fun j => prod_dvd _ _ _ fun c => geom n j.val (q ^ c.val)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)

lemma unsigned_factor (j : ℕ) :
    (∏ c : Fin 4, (1 - base 1 j c)⁻¹) = ((1 - (X : Series) ^ (j + 1))⁻¹) ^ 4 := by
  simp [base]

lemma signed_factor (j : ℕ) :
    (∏ c : Fin 4, (1 - base (-1) j c)⁻¹) =
      ((1 - (X : Series) ^ (2 * (j + 1)))⁻¹) ^ 2 := by
  unfold base
  rw [Fin.prod_univ_four, Nat.mul_comm 2, pow_mul]
  norm_num
  rw [← PowerSeries.mul_inv_rev, ← PowerSeries.mul_inv_rev, ← PowerSeries.mul_inv_rev]
  rw [sq ((1 - ((X : Series)^(j+1))^2)⁻¹), ← PowerSeries.mul_inv_rev]
  congr 1
  ring

end A387957Proof

open A387957Proof PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a387957.main := by
  intro n
  have h := coefficient_count n
  rw [coeff_geometric, coeff_geometric] at h
  simp_rw [unsigned_factor, signed_factor] at h
  rw [prod_range, prod_range, map_sub]
  linarith

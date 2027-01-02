import OMAStatements.S_oeis_a302393_c3
import Mathlib

/-!
Index a partition by the deficit of its smallest part from the mean and
the gap between its first two parts. Raising the mean by two preserves
all old weights. In the two new rows, increasing the deficit by four
adds six terms apiece, giving a constant second difference.
-/

open Finset PowerSeries OMA.S_oeis_a302393_c3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a302393_c3.main := by
  let e := fun x : ℕ => 1 - x % 2
  let w := fun x i j : ℕ => e x + e (x + j) + e (x + 3*i - j)
  let row := fun x i : ℕ => ∑ j ∈ range (3*i/2 + 1), w x i j
  have he (x : ℕ) : e x = if x % 2 = 0 then 1 else 0 := by
    unfold e
    split <;> omega
  have count (x y z : ℕ) : evenParts (x,y,z) = e x + e y + e z := by
    simp [evenParts, List.countP_cons, he, add_comm, add_assoc]
  have formula (n : ℕ) : a n = ∑ i ∈ range n, row (n-i) i := by
    symm
    unfold row a
    rw [sum_sigma']
    refine sum_bij (fun p _ => (n-p.1, n-p.1+p.2, n-p.1+3*p.1-p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      simp only [mem_sigma, mem_range] at h
      simp only [parts3, mem_filter, mem_product, mem_Icc]
      omega
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk eq
      simp only [mem_sigma, mem_range] at hi hk
      simp only [Prod.mk.injEq] at eq
      have : i = k := by omega
      have : j = l := by omega
      subst k l
      rfl
    · rintro ⟨x,y,z⟩ h
      simp only [parts3, mem_filter, mem_product, mem_Icc] at h
      refine ⟨⟨n-x,y-x⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_range]
        omega
      · simp only [Prod.mk.injEq]
        omega
    · rintro ⟨i,j⟩ _
      exact (count _ _ _).symm
  have shift (x i : ℕ) : row (x+2) i = row x i := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    unfold w e
    omega
  let d := fun n : ℕ => row 2 n + row 1 (n+1)
  have diff (n : ℕ) : a (n+2) = a n + d n := by
    rw [formula, formula, sum_range_succ, sum_range_succ]
    have h : (∑ i ∈ range n, row (n+2-i) i) = ∑ i ∈ range n, row (n-i) i := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show n+2-i = n-i+2 by omega, shift]
    rw [h, show n+2-n = 2 by omega, show n+2-(n+1) = 1 by omega, add_assoc]
  have grow (x i : ℕ) : row x (i+4) = 6 * e x + 6 + row x i := by
    unfold row
    rw [show 3*(i+4)/2+1 = 6+(3*i/2+1) by omega, sum_range_add]
    congr 1
    · have pair (j : ℕ) (hj : j ≤ 4) :
          w x (i+4) j + w x (i+4) (j+1) = 2 * e x + 2 := by
        unfold w e
        omega
      simp only [sum_range_succ, sum_range_zero, zero_add]
      have h0 := pair 0 (by decide)
      have h2 := pair 2 (by decide)
      have h4 := pair 4 (by decide)
      norm_num at h0 h2 h4
      omega
    · apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      unfold w e
      omega
  have step (n : ℕ) : d (n+4) = d n + 18 := by
    unfold d
    rw [grow, show n+4+1 = n+1+4 by omega, grow]
    norm_num [e]
    omega
  let A := PowerSeries.mk (fun n => (a n : ℤ))
  let B := A - A * X^2
  let D := B - B * X^4
  have hb (n : ℕ) : coeff (n+2) B = (d n : ℤ) := by
    unfold B A
    rw [map_sub, coeff_mul_X_pow, coeff_mk, coeff_mk, diff, Nat.cast_add, add_sub_cancel_left]
  have hd (n : ℕ) : coeff (n+6) D = 18 := by
    unfold D
    rw [map_sub, coeff_mul_X_pow B 4 (n+2), hb (n+4), hb, step]
    omega
  have init : coeff 0 B = 0 ∧ coeff 1 B = 0 := by
    norm_num [B, A, coeff_mul_X_pow', coeff_mk, formula, row, w, e, sum_range_succ]
  have vals : d 0 = 5 ∧ d 1 = 8 ∧ d 2 = 13 ∧ d 3 = 16 := by
    unfold d row w e
    decide
  let P : PowerSeries ℤ := C 5 * X^2 + C 3 * X^3 + C 5 * X^4 + C 3 * X^5 + C 2 * X^6
  have hp (n : ℕ) : coeff n P =
      (if n = 2 then 5 else 0) + (if n = 3 then 3 else 0) +
      (if n = 4 then 5 else 0) + (if n = 5 then 3 else 0) + (if n = 6 then 2 else 0) := by
    simp only [P, map_add, coeff_C_mul, coeff_X_pow]
    simp [mul_ite]
  have series : D - D * X = P := by
    apply PowerSeries.ext
    intro n
    rw [map_sub, hp]
    by_cases hn : n < 7
    · have small (i : ℕ) (hi : i < 6) : coeff i D = coeff i B := by
        rw [show D = B - B * X^4 from rfl, map_sub, coeff_mul_X_pow']
        split
        · have : i-4 = 0 ∨ i-4 = 1 := by omega
          rcases this with h | h <;> rw [h] <;> simp [init]
        · exact sub_zero _
      have h0 := (small 0 (by decide)).trans init.1
      have h1 := (small 1 (by decide)).trans init.2
      have h2 := (small 2 (by decide)).trans (hb 0)
      have h3 := (small 3 (by decide)).trans (hb 1)
      have h4 := (small 4 (by decide)).trans (hb 2)
      have h5 := (small 5 (by decide)).trans (hb 3)
      have h6 : coeff 6 D = 18 := hd 0
      rw [vals.1] at h2
      rw [vals.2.1] at h3
      rw [vals.2.2.1] at h4
      rw [vals.2.2.2] at h5
      interval_cases n
      · rw [coeff_zero_mul_X, h0]
        decide
      · rw [coeff_succ_mul_X 0, h1, h0]
        decide
      · rw [coeff_succ_mul_X 1, h2, h1]
        decide
      · rw [coeff_succ_mul_X 2, h3, h2]
        decide
      · rw [coeff_succ_mul_X 3, h4, h3]
        decide
      · rw [coeff_succ_mul_X 4, h5, h4]
        decide
      · rw [coeff_succ_mul_X 5, h6, h5]
        decide
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ n by omega)
      rw [coeff_succ_mul_X (k+6), hd (k+1), hd k]
      split_ifs <;> omega
  constructor
  · change A * _ = _
    rw [show A * ((1-X)^3 * (1+X)^2 * (1+X^2)) = D - D * X by unfold D B; ring, series]
    unfold P
    norm_num
    ring
  · intro n hn
    have tail (k : ℕ) :
        ((a (k+6) : ℤ) - a (k+4)) - ((a (k+2) : ℤ) - a k) = 18 := by
      have h := hd k
      unfold D B A at h
      rw [map_sub, coeff_mul_X_pow _ 4 (k+2), map_sub, map_sub,
        coeff_mul_X_pow _ 2 (k+4), coeff_mul_X_pow _ 2 k] at h
      simpa only [coeff_mk] using h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ n by omega)
    rw [show k+7-1 = k+6 by omega,
      show k+7-2 = k+5 by omega,
      show k+7-3 = k+4 by omega,
      show k+7-4 = k+3 by omega,
      show k+7-5 = k+2 by omega,
      show k+7-6 = k+1 by omega,
      show k+7-7 = k by omega]
    have h : ((a (k+7) : ℤ) - a (k+5)) - ((a (k+3) : ℤ) - a (k+1)) = 18 := tail (k+1)
    linear_combination h - tail k

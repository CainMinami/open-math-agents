import OMAStatements.S_mo_485162_c2

open Finset OMA.S_mo_485162_c2

namespace CentralDigits

private theorem digit {ι : Type} (s : Finset ι) (c e : ι → ℕ) (q d : ℕ)
    (bound : ∑ i ∈ s, c i < q) :
    ((∑ i ∈ s, c i * q ^ e i) / q ^ d) % q =
      ∑ i ∈ s, if e i = d then c i else 0 := by
  have hq : 0 < q := by omega
  have hd : 0 < q ^ d := by positivity
  let low (i : ι) := if e i < d then c i * q ^ e i else 0
  let mid (i : ι) := if e i = d then c i else 0
  let high (i : ι) := if d < e i then c i * q ^ (e i - (d+1)) else 0
  have splitTerm (i : ι) :
      c i * q ^ e i = low i + q ^ d * (mid i + q * high i) := by
    unfold low mid high
    rcases lt_trichotomy (e i) d with hl | he | hg
    · simp [hl, hl.ne, hl.not_gt]
    · simp [he, mul_comm]
    · rw [if_neg hg.not_gt, if_neg hg.ne', if_pos hg]
      have h : q ^ e i = q ^ d * q * q ^ (e i - (d+1)) := by
        rw [← pow_succ, ← pow_add, Nat.add_sub_of_le (by omega)]
      rw [h]
      ring
  have lo : ∑ i ∈ s, low i < q ^ d := by
    apply Nat.lt_of_mul_lt_mul_right
    calc
      (∑ i ∈ s, low i) * q ≤ (∑ i ∈ s, c i) * q ^ d := by
        rw [sum_mul, sum_mul]
        apply sum_le_sum
        intro i _
        unfold low
        split
        · rw [mul_assoc, ← pow_succ]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
        · simp
      _ < q ^ d * q := by rw [mul_comm (q ^ d)]; exact Nat.mul_lt_mul_of_pos_right bound hd
  have mi : ∑ i ∈ s, mid i < q := by
    refine lt_of_le_of_lt (sum_le_sum ?_) bound
    intro i _
    unfold mid
    split <;> simp
  simp_rw [splitTerm, sum_add_distrib, ← mul_sum]
  rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt lo, zero_add,
    sum_add_distrib, ← mul_sum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt mi]

private def row (n : ℕ) := range (2 * n + 1)

private theorem center (n : ℕ) : n ∈ row n := by
  unfold row
  rw [mem_range]
  omega

private theorem expand (n q : ℕ) :
    (q+1) ^ (2*n) = ∑ i ∈ row n, (2*n).choose i * q ^ i := by
  rw [add_pow]
  simp [row, mul_comm]

private theorem mass (n : ℕ) : ∑ i ∈ row n, (2*n).choose i = 4 ^ n := by
  rw [row, Nat.sum_range_choose, pow_mul]
  rfl

private def side (n i : ℕ) := if i = n then 0 else (2*n).choose i

private theorem expandSide (n q : ℕ) :
    offCenter q n (B n) = ∑ i ∈ row n, side n i * q ^ i := by
  unfold offCenter B
  rw [expand, Nat.sub_eq_of_eq_add]
  rw [← sum_erase_add _ (fun i => (2*n).choose i * q ^ i) (center n),
      ← sum_erase_add _ (fun i => side n i * q ^ i) (center n)]
  simp only [side, if_true, zero_mul, add_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [if_neg (mem_erase.mp hi).1]

private theorem productDigit (n k q : ℕ) (f g : ℕ → ℕ)
    (bound : (∑ i ∈ row n, f i) * (∑ j ∈ row k, g j) < q) :
    ((∑ i ∈ row n, f i * q ^ i) * (∑ j ∈ row k, g j * q ^ j) / q ^ (n+k)) % q =
    ∑ p ∈ row n ×ˢ row k, if p.1 + p.2 = n+k then f p.1 * g p.2 else 0 := by
  have h := digit (row n ×ˢ row k) (fun p => f p.1 * g p.2)
    (fun p => p.1 + p.2) q (n+k) (by rw [sum_product, ← sum_mul_sum]; exact bound)
  rw [← h, sum_product, sum_mul_sum]
  simp only [pow_add, mul_assoc, mul_left_comm]

private theorem sideMass (n : ℕ) : ∑ i ∈ row n, side n i ≤ 4 ^ n := by
  rw [← mass]
  apply sum_le_sum
  intro i _
  unfold side
  split <;> simp

private theorem addFormula (n k : ℕ) : B (n+k) = addition n k (B n) (B k) := by
  let q := 4 ^ (n+k) + 1
  have hb : 4 ^ n * 4 ^ k < q := by
    unfold q
    rw [← pow_add]
    omega
  have full : B (n+k) =
      ((q+1) ^ (2*n) * (q+1) ^ (2*k) / q ^ (n+k)) % q := by
    rw [← pow_add, ← mul_add, expand,
        digit (row (n+k)) ((2*(n+k)).choose) (fun i => i) q (n+k)
          (by rw [mass]; exact Nat.lt_succ_self _)]
    simp [center, B]
  rw [full, expand, expand, productDigit n k q _ _ (by rw [mass, mass]; exact hb)]
  change _ = B n * B k + (offCenter q n (B n) * offCenter q k (B k) / q ^ (n+k)) % q
  rw [expandSide, expandSide, productDigit n k q _ _
    (lt_of_le_of_lt (Nat.mul_le_mul (sideMass n) (sideMass k)) hb)]
  have hc : (n,k) ∈ row n ×ˢ row k := mem_product.mpr ⟨center n, center k⟩
  rw [← add_sum_erase _ (fun p : ℕ × ℕ => if p.1 + p.2 = n+k then
        (2*n).choose p.1 * (2*k).choose p.2 else 0) hc,
      ← add_sum_erase _ (fun p : ℕ × ℕ => if p.1 + p.2 = n+k then
        side n p.1 * side k p.2 else 0) hc]
  simp only [if_true, side, zero_mul, zero_add, B]
  congr 1
  apply sum_congr rfl
  rintro ⟨i,j⟩ hp
  have h : ¬ (i = n ∧ j = k) := fun he => (mem_erase.mp hp).1 (Prod.ext he.1 he.2)
  by_cases hs : i + j = n + k
  · have hi : i ≠ n := by omega
    have hj : j ≠ k := by omega
    simp [hi, hj]
  · simp [hs]

end CentralDigits

theorem OMA.solution : type_of% @OMA.S_mo_485162_c2.main := by
  refine ⟨CentralDigits.addFormula, fun n => ?_⟩
  rw [two_mul]
  exact CentralDigits.addFormula n n

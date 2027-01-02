import OMAStatements.S_oeis_a000695_c2

namespace OMA.S_oeis_a000695_c2

private theorem bounds (n : ℕ) (h : 0 < n) : 1 ≤ width n ∧ width n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [width]
    split
    · omega
    · have := ih (n / 2) (by omega) (by omega)
      omega

private theorem powerWidth (m : ℕ) : width (2^m) = 2^m := by
  induction m with
  | zero => rw [pow_zero, width]; simp
  | succ m ih =>
    have hp : 0 < 2^m := by positivity
    rw [pow_succ, width, if_neg (by omega), Nat.mul_div_cancel _ (by decide : 0 < 2), ih,
      Nat.mul_comm]

private theorem shiftWidth (m n : ℕ) (hn : 0 < n) (hlt : n < 2^m) :
    width (2^m + n) = width n := by
  induction m generalizing n with
  | zero => simp at hlt; omega
  | succ m ih =>
    rw [pow_succ] at hlt ⊢
    rw [width.eq_1 (2^m * 2 + n), width.eq_1 n]
    split
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), show (2^m * 2 + n) / 2 = 2^m + n / 2 by omega,
        ih _ (by omega) (by omega)]

private theorem size (k n : ℕ) : (levels k n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := bounds (n+1) (by omega)
    simp only [levels]
    split <;> simp only [List.length_cons, List.length_append, List.length_map,
      List.length_take, List.length_drop, ih]
    all_goals omega

-- A new block evolves independently until its last carry.
private theorem block (k m n : ℕ) (h : n < 2^m) :
    levels k (2^m + n) = levels k n ++ levels k (2^m) := by
  induction n with
  | zero => simp [levels]
  | succ n ih =>
    have hw := (bounds (n+1) (by omega)).2
    rw [← Nat.add_assoc, levels, levels.eq_2 k n, ih (by omega), Nat.add_assoc, shiftWidth m _ (by omega) h]
    have hs := size k n
    split
    · rfl
    · rw [List.take_append_of_le_length (by omega),
        List.drop_append_of_le_length (by omega), List.append_assoc]

private def value (k n : ℕ) := Nat.ofDigits k (Nat.digits 2 n)

private theorem digit (k n : ℕ) : value k n = n % 2 + k * value k (n / 2) := by
  by_cases h : n = 0
  · simp [h, value]
  · unfold value
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, Nat.ofDigits_cons]

private theorem highBit (k m n : ℕ) (h : n < 2^m) :
    value k (2^m + n) = k^m + value k n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    rw [pow_zero, pow_zero, digit k (1+0)]
    simp [value]
  | succ m ih =>
    rw [pow_succ] at h ⊢
    rw [digit k (2^m * 2 + n), digit k n,
      show (2^m * 2 + n) % 2 = n % 2 by omega,
      show (2^m * 2 + n) / 2 = 2^m + n / 2 by omega,
      ih _ (by omega), pow_succ]
    ring

private theorem powers (k : ℕ) (hk : 2 < k) (m : ℕ) :
    (∃ xs, levels k (2^m) = xs ++ [1]) ∧
    (levels k (2^m)).sum = k^m ∧
    (k-1) * (levels k (2^m - 1)).sum + 1 = k^m := by
  induction m with
  | zero =>
    have hw : width 1 = 1 := powerWidth 0
    simp [levels, hw]
  | succ m ih =>
    obtain ⟨⟨xs, hx⟩, hs, ht⟩ := ih
    have hp : 0 < 2^m := by positivity
    have he : 2^(m+1) = 2^m + 2^m := by rw [pow_succ]; omega
    have pre : levels k (2^(m+1)-1) =
        levels k (2^m-1) ++ levels k (2^m) := by
      rw [he, show 2^m + 2^m - 1 = 2^m + (2^m-1) by omega, block k m _ (by omega)]
    have count : (k-1) * (levels k (2^(m+1)-1)).sum + 1 = k^(m+1) := by
      rw [pre, List.sum_append, hs, mul_add, add_right_comm, ht, pow_succ,
        Nat.sub_mul, one_mul, Nat.mul_comm k]
      have : k^m ≤ k^m * k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    let ys := levels k (2^(m+1)-1)
    have hy : ys = (levels k (2^m-1) ++ xs) ++ [1] := by
      unfold ys
      rw [pre, hx, List.append_assoc]
    have hlen : ys.length = 2^(m+1)-1 := size _ _
    have hd : ys.drop (2^(m+1)-2) = [1] := by
      rw [hy] at hlen ⊢
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      rw [show 2^(m+1)-2 = (levels k (2^m-1) ++ xs).length by rw [List.length_append]; omega,
        List.drop_left]
    have full : levels k (2^(m+1)) = ys.map (fun a => (k-1)*a) ++ [1] := by
      have eq := levels.eq_2 k (2^(m+1)-1)
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2^(m+1)), powerWidth] at eq
      rw [eq, if_neg (by omega)]
      unfold ys at hd
      have takeEq : ys.take (2^(m+1)-1) = ys := by rw [← hlen]; exact List.take_length
      unfold ys at takeEq
      rw [hd, takeEq]
    refine ⟨⟨_, full⟩, ?_, count⟩
    rw [full, List.sum_append]
    have hm := List.sum_map_mul_left ys id (k-1)
    simp only [id_eq, List.map_id] at hm
    rw [hm]
    exact count

private theorem correct (k : ℕ) (hk : 2 < k) (m n : ℕ) (h : n < 2^m) :
    (levels k n).sum = value k n := by
  induction m generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this, levels, value]
  | succ m ih =>
    by_cases hn : n < 2^m
    · exact ih n hn
    rw [pow_succ] at h
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    have hr : r < 2^m := by omega
    rw [block k m r hr, List.sum_append, (powers k hk m).2.1,
      ih r hr, highBit k m r hr, add_comm]

end OMA.S_oeis_a000695_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a000695_c2.main := by
  intro k hk n
  exact OMA.S_oeis_a000695_c2.correct k hk n n Nat.lt_two_pow_self

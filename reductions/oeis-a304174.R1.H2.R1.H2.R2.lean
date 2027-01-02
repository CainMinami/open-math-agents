import OMAReductions.R_oeis_a304174_R1_H2_R1
import Mathlib

-- Reduction oeis-a304174.R1.H2.R1.H2.R2 of step oeis-a304174.R1.H2.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_oeis_a304174_R1_H2_R1_H2_R2

-- Source: https://oeis.org/A304174
-- Use a finite bound away from multiples of three and a separate
-- visit count for exponentially growing bands of large odd inputs.
open OMA.S_oeis_a304174 Finset

/-- A finite certificate. Every nonmultiple of three in this range
should reach 1 within 600 steps, with a quantitative gap to the record. -/
def H1 : Prop := ∀ n : ℕ, n < 4194304 → n % 3 ≠ 0 →
  ∃ k : ℕ, k ≤ 600 ∧ T^[k] n = 1 ∧ (∀ j < k, T^[j] n ≠ 1) ∧
    (2 : ℚ)^halvings n k ≤
      (9999/10000 * (2^61 / (3^32 * 993))) * 3^(k-halvings n k) * n

/-- Only the numbers of visits to high bands are needed. -/
def H2 : Prop := ∀ row tail : ℕ, 300 < row → 4194304 ≤ 9*row+7 →
    T^[tail] (9*row+7) = 1 → (∀ i < tail, T^[i] (9*row+7) ≠ 1) →
    ∀ j : ℕ, ((Finset.range tail).filter fun i =>
      let a := T^[i] (9*row+7)
      a % 2 ≠ 0 ∧ 2^j * 4194304 ≤ a ∧ a < 2^(j+1) * 4194304).card ≤
        (128:ℚ) * (7/4)^j

theorem weights {k : ℕ} (u : ℕ → ℕ)
    (visits : ∀ j : ℕ, ((range k).filter fun i =>
      u i % 2 ≠ 0 ∧ 2^j * 4194304 ≤ u i ∧ u i < 2^(j+1) * 4194304).card ≤
        (128:ℚ) * (7/4)^j) :
    (∑ i ∈ range k, if u i % 2 = 0 ∨ u i < 4194304 then (0:ℚ)
      else 1 / (3*u i + 1 : ℚ)) ≤ 1/12288 := by
  let J := (range k).sup (fun i => Nat.log 2 (u i / 4194304)) + 1
  let P := fun (i j : ℕ) =>
    u i % 2 ≠ 0 ∧ 2^j * 4194304 ≤ u i ∧ u i < 2^(j+1) * 4194304
  let W := fun j : ℕ => 1 / (3 * (2:ℚ)^j * 4194304)
  have pos (j) : 0 ≤ W j := by dsimp [W]; positivity
  classical
  have bound (i : ℕ) (hi : i ∈ range k) :
      (if u i % 2 = 0 ∨ u i < 4194304 then (0:ℚ) else 1/(3*u i + 1 : ℚ)) ≤
        ∑ j ∈ range J, if P i j then W j else 0 := by
    have nn (j : ℕ) (_ : j ∈ range J) : (0:ℚ) ≤ if P i j then W j else 0 := by
      split <;> simp [pos]
    split
    next => exact sum_nonneg nn
    next h =>
      push Not at h
      let j := Nat.log 2 (u i / 4194304)
      have hj : j ∈ range J := mem_range.mpr (Nat.lt_succ_of_le (le_sup
        (f := fun i => Nat.log 2 (u i / 4194304)) hi))
      have lo : 2^j * 4194304 ≤ u i :=
        (Nat.le_div_iff_mul_le (by decide)).mp (Nat.pow_log_le_self _ (by omega))
      have up : u i < 2^(j+1)*4194304 :=
        (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_pow_succ_log_self (by decide) _)
      apply le_trans _ (Finset.single_le_sum nn hj)
      rw [if_pos (show P i j from ⟨h.1,lo,up⟩)]
      apply one_div_le_one_div_of_le (by positivity)
      have e : (2:ℚ)^j * 4194304 ≤ u i := by exact_mod_cast lo
      linarith
  apply (sum_le_sum bound).trans
  rw [sum_comm]
  have column (j : ℕ) (_ : j ∈ range J) :
      (∑ i ∈ range k, if P i j then W j else 0) ≤
        (1/98304:ℚ) * (7/8)^j := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (visits j) (pos j))
    unfold W
    rw [show (7/8:ℚ) = (7/4)/2 by norm_num, div_pow (7/4:ℚ) 2 j]
    field_simp
    linarith
  apply (sum_le_sum column).trans
  rw [← mul_sum]
  have h := geom_sum_mul_neg (7/8:ℚ) J
  linarith [show 0 ≤ (7/8:ℚ)^J by positivity]

theorem below (h : H1) {n k : ℕ} (hn : n < 4194304) (ht : n % 3 ≠ 0)
    (hit : T^[k] n = 1) (first : ∀ j < k, T^[j] n ≠ 1) :
    (2 : ℚ)^halvings n k ≤
      (9999/10000 * (2^61 / (3^32 * 993))) * 3^(k-halvings n k) * n := by
  obtain ⟨l,_,hl,hf,le⟩ := h n hn ht
  rcases lt_trichotomy k l with lt|e|gt
  · exact (hf _ lt hit).elim
  · exact e.symm ▸ le
  · exact (first _ gt hl).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a304174.R1.lean
-- Credit: @ordinarybob (PR 180169), for the two halving identities.
lemma half_succ (start length : ℕ) :
    halvings start (length+1) = halvings (T start) length + if start % 2 = 0 then 1 else 0 := by
  simp only [halvings, Finset.card_filter, Finset.sum_range_succ', Function.iterate_succ_apply,
    Function.iterate_zero_apply]
  rfl

lemma half_le (start length : ℕ) : halvings start length ≤ length := by
  simpa [halvings] using (Finset.card_filter_le (Finset.range length) (fun step => T^[step] start % 2 = 0))


/-- Each high odd input costs at most 1/(3n+1) in the inverse
multiplicative estimate. The bound for small inputs absorbs the entire
remaining suffix. -/
theorem loss (h : H1) (w : ℕ → ℚ)
    (hw : ∀ n, w n = if n % 2 = 0 ∨ n < 4194304 then 0 else 1 / (3*n + 1 : ℚ))
    (n k : ℕ) (ht : n % 3 ≠ 0) (hit : T^[k] n = 1)
    (first : ∀ j < k, T^[j] n ≠ 1) :
    (1 - ∑ i ∈ range k, w (T^[i] n)) * 2^halvings n k ≤
      (9999/10000 * (2^61 / (3^32 * 993))) * 3^(k-halvings n k) * n := by
  have nn (x : ℕ) : 0 ≤ w x := by rw [hw];split <;> positivity
  induction k generalizing n with
  | zero =>
    have he : n = 1 := hit
    simpa using below h (by omega : n < 4194304) ht hit first
  | succ k ih =>
    by_cases small : n < 4194304
    · apply le_trans _ (below h small ht hit first)
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (sum_nonneg fun i _ => nn _))
    rw [Function.iterate_succ_apply] at hit
    have ht' : T n % 3 ≠ 0 := by unfold T; split <;> omega
    have first' : ∀ j < k, T^[j] (T n) ≠ 1 := by
      intro j hj
      simpa only [Function.iterate_succ_apply] using first (j+1) (by omega)
    have recBound := ih _ ht' hit first'
    rw [sum_range_succ',half_succ]
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
    by_cases even : n % 2 = 0
    · have ne : (n : ℚ) = 2 * (T n : ℚ) := by
        exact_mod_cast (show n = 2 * T n by simp only [T,if_pos even];omega)
      rw [hw n, if_pos (Or.inl even), if_pos even, add_zero, Nat.succ_sub_succ, pow_succ, ne]
      linarith
    · have ne : (T n : ℚ) = 3 * n + 1 := by
        exact_mod_cast (show T n = 3*n+1 by simp [T,even])
      have sub : k+1 - halvings (T n) k = k - halvings (T n) k + 1 := by
        have := half_le (T n) k
        omega
      rw [hw n, if_neg (not_or.mpr ⟨even,small⟩), if_neg even, add_zero, sub, pow_succ (3 : ℚ) (k - halvings (T n) k)]
      rw [ne] at recBound
      let L := ∑ i ∈ range k, w (T^[i] (T n))
      have lp : 0 ≤ L := sum_nonneg (fun _ _ => nn _)
      have denom : (0:ℚ) < 3 * n + 1 := by positivity
      have aux : (1 - (L + 1/(3*n+1:ℚ))) * (3*n+1) ≤ (1-L)*(3*n) := by
        field_simp
        nlinarith
      apply le_of_mul_le_mul_right _ denom
      have pos : (0:ℚ) ≤ 2^halvings (T n) k := by positivity
      have a := mul_le_mul_of_nonneg_right aux pos
      have b := mul_le_mul_of_nonneg_right recBound (show (0:ℚ) ≤ 3*n by positivity)
      dsimp only [L] at a
      linarith

theorem main : H1 → H2 → OMA.R_oeis_a304174_R1_H2_R1.H2 := by
  intro finite bands row tail hr hit first
  let s := 9*row+7
  have ht : s % 3 ≠ 0 := by unfold s;omega
  let H := halvings s tail
  let Q : ℚ := 3^(tail-H)
  let C : ℚ := 2^61 / (3^32*993)
  have hq : 0 < Q := by unfold Q; positivity
  have hc : 0 < C := by unfold C; positivity
  have e : (s : ℚ) = 9*row+7 := by unfold s;push_cast;rfl
  change (2:ℚ)^(H+2) / (3^(tail-H+1)*(12*row+9)) ≤ C
  rw [pow_add,pow_succ (3:ℚ) (tail-H),div_le_iff₀ (by positivity)]
  change (2:ℚ)^H * 2^2 ≤ C * (Q*3*(12*row+9))
  by_cases low : s < 4194304
  · have base : (2:ℚ)^H ≤ (9999/10000 * C)*Q*s := below finite low ht hit first
    have r : (300:ℚ) < row := by exact_mod_cast hr
    have lin : (9999/10000:ℚ) * s * 4 ≤ 3 * (12*row+9) := by linarith
    apply (mul_le_mul_of_nonneg_right base (show 0 ≤ (2:ℚ)^2 by norm_num)).trans
    convert mul_le_mul_of_nonneg_left lin (show 0 ≤ C*Q by positivity) using 1 <;> ring
  · let w (n : ℕ) : ℚ := if n % 2 = 0 ∨ n < 4194304 then 0 else 1 / (3*n + 1 : ℚ)
    let L := ∑ i ∈ range tail, w (T^[i] s)
    have wl : L ≤ 1/12288 :=
      weights (fun i => T^[i] s) (bands row tail hr (le_of_not_gt low) hit first)
    have raw : (1-L)*(2:ℚ)^H ≤ 9999/10000*C*Q*s := loss finite w (fun _ => rfl) s tail ht hit first
    have base : (1-1/12288)*(2:ℚ)^H ≤ 9999/10000*C*Q*s :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : (1:ℚ)-1/12288 ≤ 1-L)
        (by positivity)) raw
    have r : (4194304:ℚ) ≤ s := by exact_mod_cast le_of_not_gt low
    have lin : (9999/10000:ℚ) * s * 4 ≤ (1-1/12288) * 3 * (12*row+9) := by linarith
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 1-1/12288 by norm_num)
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right base (show 0 ≤ (2:ℚ)^2 by norm_num)).trans
    convert mul_le_mul_of_nonneg_left lin (show 0 ≤ C*Q by positivity) using 1 <;> ring

end OMA.R_oeis_a304174_R1_H2_R1_H2_R2

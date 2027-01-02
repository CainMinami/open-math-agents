import OMAStatements.S_mo_88260
import Mathlib

namespace OMA.P_mo_88260

open Nat OMA.S_mo_88260

/-- Common form of the scaled numerator (`x = 1`) and denominator (`x = -1`). -/
def F (x : ℤ) (s t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t + 1), (t.choose j : ℤ) * (x ^ j * (s + (t - j))!)

/-- Scaled numerator: `pp s t = (s+t)! * padeNum s t`. -/
def pp (s t : ℕ) : ℤ := F 1 t s

/-- Scaled denominator: `qq s t = (s+t)! * padeDen s t`. -/
def qq (s t : ℕ) : ℤ := F (-1) s t

lemma F1 (x : ℤ) (s t : ℕ) : F x s (t + 1) = F x (s + 1) t + x * F x s t := by
  unfold F
  rw [Finset.sum_choose_succ_mul fun i j => x ^ i * ((s + j)! : ℤ), Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j hj => ?_
  · rw [show s + (t + 1 - j) = s + 1 + (t - j) by rw [Finset.mem_range] at hj; omega]
  · ring

lemma F2 (x : ℤ) (t : ℕ) : ∀ s : ℕ,
    F x (s + 1) (t + 1) = (s + 1) * F x s (t + 1) + (t + 1) * F x (s + 1) t := by
  induction t with
  | zero => intro s; simp [F, Finset.sum_range_succ, factorial_succ]; ring
  | succ t ih =>
    intro s
    have h := ih (s + 1)
    push_cast at h ⊢
    linear_combination F1 x (s + 1) (t + 1) - (s + 1) * F1 x s (t + 1) + h
      - (t + 1) * F1 x (s + 1) t + x * ih s

lemma pp1 (s t : ℕ) : pp (s + 1) t = pp s (t + 1) + pp s t := by simp [pp, F1]

lemma pp2 (s t : ℕ) : pp (s + 1) (t + 1) = (s + 1) * pp s (t + 1) + (t + 1) * pp (s + 1) t := by
  unfold pp
  linear_combination F2 1 s t

lemma qq1 (s t : ℕ) : qq (s + 1) t = qq s (t + 1) + qq s t := by simp [qq, F1]

lemma qq2 (s t : ℕ) : qq (s + 1) (t + 1) = (s + 1) * qq s (t + 1) + (t + 1) * qq (s + 1) t :=
  F2 _ t s

lemma key {f : ℕ → ℕ → ℤ} (h1 : ∀ s t, f (s + 1) t = f s (t + 1) + f s t)
    (h2 : ∀ s t : ℕ, f (s + 1) (t + 1) = (s + 1) * f s (t + 1) + (t + 1) * f (s + 1) t) (s t : ℕ) :
    f (s + 2) t = (s + 1) * f s (t + 1) + (t + 2) * f (s + 1) t ∧
      f s (t + 2) = s * f s (t + 1) + (t + 1) * f (s + 1) t ∧ f s t = f (s + 1) t - f s (t + 1) :=
  ⟨by linear_combination h1 (s + 1) t + h2 s t, by linear_combination h2 s t - h1 s (t + 1),
    by linear_combination -h1 s t⟩

lemma pp0 (t : ℕ) : pp (t + 1) 0 = (t + 1) * pp t 0 + 1 := by
  induction t with
  | zero => simp [pp, F, Finset.sum_range_succ]
  | succ t ih =>
    push_cast
    linear_combination pp1 (t + 1) 0 + pp2 t 0 - (t + 1) * pp1 t 0 + ih

/-- Horizontal neighbours `(s, t)` and `(s + 1, t)`. -/
lemma detH (s t : ℕ) : pp (s + 1) t * qq s t - pp s t * qq (s + 1) t = (-1) ^ t * s ! * t ! := by
  induction t with
  | zero => simp [pp0, qq, F, factorial_succ]; ring
  | succ t ih =>
    rw [pp1, qq1] at ih
    rw [pp2, qq2, pp1, qq1, pow_succ, factorial_succ]
    push_cast
    linear_combination (-t - 1) * ih

/-- Entries two steps apart on one antidiagonal. -/
lemma det2 (s t : ℕ) : pp (s + 2) t * qq s (t + 2) - pp s (t + 2) * qq (s + 2) t =
    s ! * t ! * ((-1) ^ t * (t + 1 - s)) := by
  obtain ⟨a, b, c⟩ := key pp1 pp2 s t
  obtain ⟨d, e, f⟩ := key qq1 qq2 s t
  have h := detH s t
  rw [c, f] at h
  rw [a, b, d, e]
  linear_combination (t + 1 - s) * h

lemma pos (t : ℕ) : ∀ s, 0 < qq (s + 1) t ∧ 0 ≤ qq s (t + 1) := by
  induction t with
  | zero =>
    intro s
    simp [qq, F, Finset.sum_range_succ]
    exact ⟨by positivity, factorial_le (le_succ s)⟩
  | succ t ih =>
    intro s
    have := (ih s).1
    have := (ih s).2
    have h : 0 < qq s (t + 2) := by
      rw [(key qq1 qq2 s t).2.1]
      positivity
    exact ⟨by rw [qq2]; positivity, h.le⟩

lemma qq_pos (s t : ℕ) (h : s ≠ 0 ∨ t ≠ 1) : 0 < qq s t := by
  rcases s with _ | s
  · rcases t with _ | _ | t
    · simp [qq, F]
    · simp at h
    · have := (pos t 0).1
      have := (pos t 0).2
      rw [(key qq1 qq2 0 t).2.1]
      positivity
  · exact (pos t s).1

lemma r_eq (s t : ℕ) : r s t = (pp s t : ℚ) / qq s t := by
  have h (x : ℤ) (m n : ℕ) : ∑ j ∈ Finset.range (n + 1), (x : ℚ) ^ j * ((m + n - j)! * n !) /
      ((m + n)! * j ! * (n - j)!) = F x m n / (m + n)! := by
    unfold F
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range_succ_iff] at hj
    rw [Nat.cast_choose ℚ hj, Nat.add_sub_assoc hj]
    ring
  have hN : padeNum s t = pp s t / (s + t)! := by
    unfold padeNum pp
    rw [add_comm s t, ← h]
    simp
  have hD : padeDen s t = qq s t / (s + t)! := by
    unfold padeDen qq
    rw [← h]
    simp
  rw [r, hN, hD, div_div_div_cancel_right₀ (by positivity)]

lemma r_lt (a b c d : ℕ) (h1 : 0 < qq a b) (h2 : 0 < qq c d) :
    r a b < r c d ↔ 0 < pp c d * qq a b - pp a b * qq c d := by
  rw [r_eq, r_eq, div_lt_div_iff₀ (mod_cast h1) (mod_cast h2), sub_pos]
  norm_cast

/-- Steps of both chains: `m` even for the lower bounds, odd for the upper bounds. -/
lemma R_trans (n m : ℕ) (h : m + 2 ≤ n) :
    (r (n - m) m < r (n - (m + 2)) (m + 2) ↔ 0 < (-1) ^ m * ((n : ℤ) - 2 * m - 3)) ∧
    (r (n - (m + 2)) (m + 2) < r (n - m) m ↔ 0 < (-1) ^ m * (2 * m + 3 - (n : ℤ))) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 2 + m := ⟨n - (m + 2), by omega⟩
  have h1 := qq_pos (s + 2) m (by omega)
  have h2 := qq_pos s (m + 2) (by omega)
  have hf : (0 : ℤ) < s ! * m ! := by positivity
  rw [Nat.add_sub_cancel, show s + 2 + m - (m + 2) = s by omega, r_lt _ _ _ _ h1 h2,
    r_lt _ _ _ _ h2 h1, det2,
    show pp s (m + 2) * qq (s + 2) m - pp (s + 2) m * qq s (m + 2) =
      s ! * m ! * ((-1) ^ m * (s - m - 1)) by linear_combination -det2 s m,
    mul_pos_iff_of_pos_left hf, mul_pos_iff_of_pos_left hf]
  push_cast
  ring_nf
  decide

lemma L_trans (n i : ℕ) (h : 2 * i + 2 ≤ n) :
    (L n i < L n (i + 1) ↔ 4 * i + 3 < n) ∧ (L n (i + 1) < L n i ↔ n < 4 * i + 3) := by
  have := R_trans n (2 * i) h
  rw [(even_two_mul i).neg_one_pow, one_mul, one_mul] at this
  exact ⟨this.1.trans (by omega), this.2.trans (by omega)⟩

lemma U_trans (n i : ℕ) (h : 2 * i + 3 ≤ n) :
    (U n (i + 1) < U n i ↔ 4 * i + 5 < n) ∧ (U n i < U n (i + 1) ↔ n < 4 * i + 5) := by
  have := R_trans n (2 * i + 1) h
  rw [(odd_two_mul_add_one i).neg_one_pow] at this
  exact ⟨this.2.trans (by omega), this.1.trans (by omega)⟩

lemma L_next (n i : ℕ) (h : 2 * i ≤ n) : L n i < L (n + 1) i := by
  have a := qq_pos (n - 2 * i) (2 * i) (by omega)
  have b := qq_pos (n - 2 * i + 1) (2 * i) (by omega)
  rw [L, L, Nat.sub_add_comm h, r_lt _ _ _ _ a b, detH, (even_two_mul i).neg_one_pow]
  positivity

lemma U_next (n i : ℕ) (h : 2 * i + 1 ≤ n) (h2 : 2 ≤ n) : U (n + 1) i < U n i := by
  have a := qq_pos (n - (2 * i + 1)) (2 * i + 1) (by omega)
  have b := qq_pos (n - (2 * i + 1) + 1) (2 * i + 1) (by omega)
  have : (0 : ℤ) < (n - (2 * i + 1))! * (2 * i + 1)! := by positivity
  rw [U, U, Nat.sub_sub, Nat.sub_sub, Nat.sub_add_comm h, r_lt _ _ _ _ b a, ← neg_sub, detH,
    (odd_two_mul_add_one i).neg_one_pow]
  linarith

end OMA.P_mo_88260

open OMA.P_mo_88260 OMA.S_mo_88260 in
theorem OMA.solution : type_of% @OMA.S_mo_88260.main := by
  intro n hn
  have hL := L_trans n (n / 4) (by omega)
  have e3 : L n (n / 4) = L n (n / 4 + 1) ↔ n % 4 = 3 := by
    rw [le_antisymm_iff, ← not_lt, ← not_lt, hL.1, hL.2]
    omega
  have e6 (h : 2 * ((n - 2) / 4) + 3 ≤ n) :
      U n ((n - 2) / 4) = U n ((n - 2) / 4 + 1) ↔ n % 4 = 1 := by
    rw [le_antisymm_iff, ← not_lt, ← not_lt, (U_trans n _ h).1, (U_trans n _ h).2]
    omega
  refine ⟨fun i _ => (L_trans n i (by omega)).1.2 (by omega), not_lt.1 (mt hL.1.1 (by omega)), e3,
    fun i _ _ => (L_trans n i (by omega)).2.2 (by omega),
    fun i _ => (U_trans n i (by omega)).1.2 (by omega),
    fun h => ⟨not_lt.1 (mt (U_trans n _ h).1.1 (by omega)), e6 h⟩,
    fun i _ h => (U_trans n i h).2.2 (by omega), ?_, ?_⟩
  · refine le_trans ?_ (L_next n ((n + 1) / 4) (by omega)).le
    rcases (show (n + 1) / 4 = n / 4 ∨ (n + 1) / 4 = n / 4 + 1 ∧ n % 4 = 3 by omega) with
      h | ⟨h, h'⟩ <;> rw [h]
    exact (e3.2 h').le
  · refine (U_next n ((n + 1 - 2) / 4) (by omega) hn).le.trans ?_
    rcases (show (n + 1 - 2) / 4 = (n - 2) / 4 ∨ (n + 1 - 2) / 4 = (n - 2) / 4 + 1 ∧ n % 4 = 1 by
      omega) with h | ⟨h, h'⟩ <;> rw [h]
    exact ((e6 (by omega)).2 h').ge

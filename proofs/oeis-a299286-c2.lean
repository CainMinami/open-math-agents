import OMAStatements.S_oeis_a299286_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a299286_c2 PowerSeries
open Finset hiding mk

def U (l : ℤ) : ℤ := (|2*l+1|+5)/8
def V (l : ℤ) : ℤ := (|2*l+1|+1)/8

lemma D (u v a b x y : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : region (u+a) (v+b) x y) : ∃ i j, region u v i j ∧ region a b (x-i) (y-j) := by
  let i := max (min x u) (-v)
  refine ⟨i, max (min y (min u (u-i))) (max (-v) (-v-i)), ?_⟩
  simp only [i, region] at *
  omega

lemma UV (l : ℤ) : 0 ≤ U l ∧ 0 ≤ V l ∧ U l ≤ |l| ∧ V l ≤ |l| := by
  simp only [U, V, abs_eq_max_neg]; omega

lemma E (k l : ℤ) (h : l = k+1 ∨ l = k-1) :
    |l| ≤ |k|+1 ∧ U k + max (shift l - shift k) 0 + |l| ≤ U l + |k|+1 ∧
    V k + max (shift k - shift l) 0 + |l| ≤ V l + |k|+1 ∧
    (|k| < |l| → U k + max (shift l - shift k) 0 = U l ∧ V k + max (shift k - shift l) 0 = V l) := by
  simp only [U, V, shift, abs_eq_max_neg]; omega

lemma reach_iff (n : ℕ) : ∀ l x y : ℤ, reach n l x y ↔
    |l| ≤ n ∧ region (n - |l| + U l) (n - |l| + V l) x y := by
  induction n with
  | zero =>
    intro l x y
    rw [reach, Nat.cast_zero, abs_nonpos_iff]
    exact and_congr_right fun h => by norm_num [h, region, U, V]; omega
  | succ n ih =>
    intro l x y
    rw [reach]
    push_cast
    constructor
    · rintro ⟨k, i, j, h, ⟨rfl, hs⟩ | ⟨hl, hs⟩⟩
      on_goal 2 => have := E k l hl
      all_goals
        rw [ih] at h
        unfold region at *; omega
    · rintro ⟨hl, hr⟩
      by_cases h : |l| ≤ n
      · have := UV l
        obtain ⟨i, j, h1, h2⟩ := D (n - |l| + U l) (n - |l| + V l) 1 1 x y (by omega) (by omega)
          zero_le_one zero_le_one (by convert hr using 1 <;> ring)
        exact ⟨l, i, j, (ih _ _ _).2 ⟨h, h1⟩, .inl ⟨rfl, h2⟩⟩
      · obtain ⟨k, hk, hn⟩ : ∃ k : ℤ, (l = k+1 ∨ l = k-1) ∧ |k| = n := by
          rcases abs_cases l with h0 | h0
          · exact ⟨l-1, by omega, by rw [abs_of_nonneg] <;> omega⟩
          · exact ⟨l+1, by omega, by rw [abs_of_nonpos] <;> omega⟩
        have e := (E k l hk).2.2.2 (by omega)
        have := UV k
        obtain ⟨i, j, h1, h2⟩ := D (U k) (V k) _ _ x y this.1 this.2.1
          (le_max_right _ 0) (le_max_right _ 0) (by rw [e.1, e.2]; convert hr using 1 <;> omega)
        exact ⟨k, i, j, (ih _ _ _).2 ⟨hn.le, by simpa [hn] using h1⟩, .inr ⟨hk, h2⟩⟩

def L2 (u v : ℤ) : ℤ := u^2+v^2+4*u*v+3*(u+v)+2

lemma sum_aux (c : ℤ) (w n : ℕ) (h : w ≤ n) :
    2 * ∑ i ∈ range n, (if i < w then c - i else 0) = 2*w*c - w*(w-1) := by
  rw [← sum_filter, show (range n).filter (· < w) = range w by ext; simp; omega]
  clear h
  induction w with
  | zero => simp
  | succ w ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma layer_eq (n : ℕ) (l : ℤ) (hl : |l| ≤ n) :
    2 * layer n l = L2 (n - |l| + U l) (n - |l| + V l) := by
  have := UV l
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n:ℤ) - |l| + U l)
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (n:ℤ) - |l| + V l)
  have r : ∀ x a b : ℤ, (∀ y, region u v x y ↔ a ≤ y ∧ y ≤ b) → row n l x = max (b+1-a) 0 := by
    intro x a b h
    rw [row, show {y | reach n l x y} = Icc a b by ext; simp [reach_iff, hl, hu, hv, h],
      Set.ncard_coe_finset, Int.card_Icc, Int.toNat_eq_max]
  have r0 : row n l 0 = u+v+1 := by
    rw [r 0 (-v) u fun y => by unfold region; omega]; omega
  have rp : ∀ i : ℕ, row n l (i+1) = if i < u then (u:ℤ)+v-i else 0 := by
    intro i
    split_ifs
    · rw [r _ (-v) (u-i-1) fun y => by unfold region; omega]; omega
    · rw [r _ 1 0 fun y => by unfold region; omega]; omega
  have rm : ∀ i : ℕ, row n l (-(i+1)) = if i < v then (u:ℤ)+v-i else 0 := by
    intro i
    split_ifs
    · rw [r _ (-v+i+1) u fun y => by unfold region; omega]; omega
    · rw [r _ 1 0 fun y => by unfold region; omega]; omega
  simp only [layer, L2, hu, hv, r0, rp, rm, sum_add_distrib]
  linear_combination sum_aux (u+v) u n (by omega) + sum_aux (u+v) v n (by omega)

def F (N : ℤ) (m : ℕ) : ℤ := L2 (N-m+U m) (N-m+V m) + L2 (N-m+U (-m)) (N-m+V (-m))

lemma hermite (m : ℕ) : U m + V m + U (-m) + V (-m) = m := by
  simp only [U, V, abs_eq_max_neg]; omega

lemma F_succ (N : ℤ) (m : ℕ) : F (N+1) m = F N m + 24*N - 18*m + 24 := by
  unfold F L2; linear_combination 6 * hermite m

lemma F4 (m : ℕ) : F (m+4) (m+4) = F m m + 6*m+24 := by
  have : U (m+4) = U m + 1 ∧ V (m+4) = V m + 1 ∧ U (-(m+4)) = U (-m) + 1 ∧
      V (-(m+4)) = V (-m) + 1 := by
    simp only [U, V, abs_eq_max_neg]; omega
  simp only [F, L2, Nat.cast_add, Nat.cast_ofNat, this]
  linear_combination 6 * hermite m

lemma a_eq (n : ℕ) : 2 * a n = L2 n n + ∑ i ∈ range n, F n (i+1) := by
  unfold a
  rw [mul_add, mul_sum, layer_eq n 0 (by simp)]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [mul_add, layer_eq n (i+1) (abs_le.2 (by omega)), layer_eq n (-(i+1)) (abs_le.2 (by omega)),
    abs_neg, abs_of_nonneg (by omega : (0:ℤ) ≤ i+1)]
  simp [F]

lemma K (N : ℤ) (m : ℕ) : ∑ i ∈ range m, F (N+1) (i+1) =
    ∑ i ∈ range m, F N (i+1) + 24*N*m + 15*m - 9*m^2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, sum_range_succ, ih, F_succ]; push_cast; ring

lemma step (n : ℕ) : 2 * (a (n+1) - a n) = 15*n^2+27*n+12 + F (n+1) (n+1) := by
  have h := a_eq (n+1)
  have h' := a_eq n
  rw [sum_range_succ] at h
  push_cast at h
  rw [K] at h
  unfold L2 at h h'
  linear_combination h - h'

lemma W (n : ℕ) : a (n+5) - a (n+4) = a (n+1) - a n + 63*n+189 := by
  have h := step (n+4)
  have h' := step n
  have e := F4 (n+1)
  push_cast at h e
  ring_nf at h h' e ⊢
  linarith

lemma rec (n : ℕ) : a (n+7) = 3*a (n+6) - 3*a (n+5) + a (n+4) + a (n+3) -
      3*a (n+2) + 3*a (n+1) - a n := by
  have h := W n
  have h1 := W (n+1)
  have h2 := W (n+2)
  push_cast at h1 h2
  ring_nf at h h1 h2 ⊢
  linarith

lemma gf : mk a * ((1 - X)^4 * (1 + X) * (1 + X^2)) =
      (1 + 8*X + 14*X^2 + 17*X^3 + 14*X^4 + 8*X^5 + X^6 : PowerSeries ℤ) := by
  have v : ∀ m : ℕ, a m = (L2 m m + ∑ i ∈ range m, F m (i+1))/2 := fun m => by
    have := a_eq m; omega
  have e : mk a * ((1 - X)^4 * (1 + X) * (1 + X^2)) =
      mk a - 3*(mk a*X^1) + 3*(mk a*X^2) - mk a*X^3 - mk a*X^4 + 3*(mk a*X^5) - 3*(mk a*X^6)
        + mk a*X^7 := by ring
  rw [e]
  ext n
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk,
    coeff_one, coeff_X, coeff_X_pow, coeff_C]
  rcases lt_or_ge n 7 with h | h
  · interval_cases n <;> simp only [v] <;> decide
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc]
    norm_num
    linarith [rec m]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a299286_c2.main := by
  exact ⟨OMA_Helpers.rec, OMA_Helpers.gf⟩

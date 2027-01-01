import OMAStatements.S_oeis_a299286_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a299286_c2

def U (l : ℤ) : ℤ := if 0 ≤ l then (l+3)/4 else (-l+2)/4
def V (l : ℤ) : ℤ := if 0 ≤ l then (l+1)/4 else (-l)/4

lemma D1 (u v x y : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : region (u+1) v x y) :
    ∃ i j, region u v i j ∧ region 1 0 (x-i) (y-j) := by
  unfold region at *
  by_cases h1 : x = u+1
  · exact ⟨x-1, y, by omega, by omega⟩
  by_cases h2 : y = u+1
  · exact ⟨x, y-1, by omega, by omega⟩
  by_cases h3 : x + y = u+1
  · exact ⟨x-1, y, by omega, by omega⟩
  · exact ⟨x, y, by omega, by omega⟩

lemma D2 (u v x y : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : region u (v+1) x y) :
    ∃ i j, region u v i j ∧ region 0 1 (x-i) (y-j) := by
  have h' : region (v+1) u (-x) (-y) := by unfold region at *; omega
  obtain ⟨i, j, h1, h2⟩ := D1 v u (-x) (-y) hv hu h'
  refine ⟨-i, -j, ?_, ?_⟩ <;> unfold region at * <;> omega

lemma D3 (u v x y : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : region (u+1) (v+1) x y) :
    ∃ i j, region u v i j ∧ region 1 1 (x-i) (y-j) := by
  obtain ⟨i, j, h1, h2⟩ := D1 u (v+1) x y hu (by omega) h
  obtain ⟨i', j', h3, h4⟩ := D2 u v i j hu hv h1
  refine ⟨i', j', h3, ?_⟩
  unfold region at *; omega

lemma UV_nonneg (l : ℤ) : 0 ≤ U l ∧ 0 ≤ V l := by
  unfold U V; split_ifs <;> omega

lemma region_add {u v u' v' a b x y i j : ℤ} (h : region u v i j)
    (h2 : region a b (x-i) (y-j)) (hu : u + a ≤ u') (hv : v + b ≤ v') : region u' v' x y := by
  unfold region at *; omega

lemma up (k : ℤ) (hk : 0 ≤ k) : U (k+1) = U k + max (shift (k+1) - shift k) 0 ∧
    V (k+1) = V k + max (shift k - shift (k+1)) 0 := by
  unfold U V shift
  rw [if_pos hk, if_pos hk, if_pos (by omega), if_pos (by omega)]
  omega

lemma down (k : ℤ) (hk : k ≤ 0) : U (k-1) = U k + max (shift (k-1) - shift k) 0 ∧
    V (k-1) = V k + max (shift k - shift (k-1)) 0 := by
  unfold U V shift
  split_ifs <;> omega

lemma shift_cases (k : ℤ) : shift k = 0 ∨ shift k = 1 := by unfold shift; omega

lemma D (u v a b x y : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : region (u + max (a-b) 0) (v + max (b-a) 0) x y)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ∃ i j, region u v i j ∧ region (max (a-b) 0) (max (b-a) 0) (x-i) (y-j) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨x, y, by simpa using h, by unfold region; simp⟩
  · simpa using D2 u v x y hu hv (by simpa using h)
  · simpa using D1 u v x y hu hv (by simpa using h)
  · exact ⟨x, y, by simpa using h, by unfold region; simp⟩

lemma reach_iff (n : ℕ) : ∀ l x y : ℤ, reach n l x y ↔
    (|l| ≤ n ∧ region (n - |l| + U l) (n - |l| + V l) x y) := by
  induction n with
  | zero =>
    intro l x y
    unfold reach
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      simp [region, U, V]
    · rintro ⟨h1, h2⟩
      have : l = 0 := by simpa using h1
      subst this
      simp [region, U, V] at h2
      omega
  | succ n ih =>
    intro l x y
    unfold reach
    constructor
    · rintro ⟨k, i, j, h, hs⟩
      rw [ih] at h
      obtain ⟨hk, hr⟩ := h
      rcases hs with ⟨rfl, hs⟩ | ⟨hl, hs⟩
      · refine ⟨by push_cast; omega, region_add hr hs ?_ ?_⟩ <;> push_cast <;> omega
      · have key : |l| ≤ |k| + 1 ∧
          (n - |k| + U k) + max (shift l - shift k) 0 ≤ ((n+1:ℕ):ℤ) - |l| + U l ∧
          (n - |k| + V k) + max (shift k - shift l) 0 ≤ ((n+1:ℕ):ℤ) - |l| + V l := by
          push_cast
          rcases hl with rfl | rfl
          · rcases le_or_gt 0 k with h0 | h0
            · have := up k h0
              rw [abs_of_nonneg h0, abs_of_nonneg (by omega : 0 ≤ k+1)]
              omega
            · have h3 := down (k+1) (by omega)
              rw [add_sub_cancel_right] at h3
              have := shift_cases k
              have := shift_cases (k+1)
              rw [abs_of_neg h0, abs_of_nonpos (by omega : k+1 ≤ 0)]
              omega
          · rcases le_or_gt k 0 with h0 | h0
            · have := down k h0
              rw [abs_of_nonpos h0, abs_of_nonpos (by omega : k-1 ≤ 0)]
              omega
            · have h3 := up (k-1) (by omega)
              rw [sub_add_cancel] at h3
              have := shift_cases k
              have := shift_cases (k-1)
              rw [abs_of_pos h0, abs_of_nonneg (by omega : 0 ≤ k-1)]
              omega
        exact ⟨by push_cast; omega, region_add hr hs key.2.1 key.2.2⟩
    · rintro ⟨hl, hr⟩
      push_cast at hl hr
      by_cases h : |l| ≤ n
      · have := UV_nonneg l
        obtain ⟨i, j, h1, h2⟩ := D3 (n - |l| + U l) (n - |l| + V l) x y (by omega) (by omega)
          (by convert hr using 1 <;> ring)
        exact ⟨l, i, j, (ih _ _ _).2 ⟨h, h1⟩, Or.inl ⟨rfl, h2⟩⟩
      · have hl' : |l| = n + 1 := by omega
        rw [hl'] at hr
        rcases le_or_gt 0 l with h0 | h0
        · rw [abs_of_nonneg h0] at hl'
          subst hl'
          have hn : (0:ℤ) ≤ n := by positivity
          obtain ⟨e1, e2⟩ := up n hn
          rw [e1, e2] at hr
          have := UV_nonneg n
          obtain ⟨i, j, h1, h2⟩ := D (U n) (V n) _ _ x y this.1 this.2
            (by simpa using hr) (shift_cases (n+1)) (shift_cases n)
          refine ⟨n, i, j, (ih _ _ _).2 ⟨by rw [abs_of_nonneg hn], ?_⟩, Or.inr ⟨Or.inl rfl, h2⟩⟩
          rw [abs_of_nonneg hn]; simpa using h1
        · rw [abs_of_neg h0] at hl'
          obtain rfl : l = -(n:ℤ) - 1 := by omega
          have hn : -(n:ℤ) ≤ 0 := by omega
          obtain ⟨e1, e2⟩ := down _ hn
          rw [e1, e2] at hr
          have := UV_nonneg (-n)
          obtain ⟨i, j, h1, h2⟩ := D (U (-n)) (V (-n)) _ _ x y this.1 this.2
            (by simpa using hr) (shift_cases (-n-1)) (shift_cases (-n))
          refine ⟨-n, i, j, (ih _ _ _).2 ⟨by rw [abs_of_nonpos hn]; omega, ?_⟩,
            Or.inr ⟨Or.inr rfl, h2⟩⟩
          rw [abs_of_nonpos hn]; simpa using h1

lemma card_Icc' (a b : ℤ) (S : Set ℤ) (h : ∀ y, y ∈ S ↔ a ≤ y ∧ y ≤ b) :
    (S.ncard : ℤ) = max (b + 1 - a) 0 := by
  have : S = ↑(Finset.Icc a b) := by ext y; simp [h]
  rw [this, Set.ncard_coe_finset, Int.card_Icc, Int.toNat_eq_max]

lemma sum_aux (c : ℤ) (w n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (if i < w then c - i else 0) =
      2 * (min n w : ℕ) * c - (min n w : ℕ) * ((min n w : ℕ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    by_cases h : n < w
    · rw [if_pos h, min_eq_left h.le, min_eq_left (by omega)]
      push_cast; ring
    · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega)]
      ring

lemma layer_eq (n : ℕ) (l : ℤ) (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n) (hl : |l| ≤ n)
    (h1 : n - |l| + U l = u) (h2 : n - |l| + V l = v) :
    2 * layer n l = (u:ℤ)^2 + v^2 + 4*u*v + 3*(u+v) + 2 := by
  have hS : ∀ x y, y ∈ {y : ℤ | reach n l x y} ↔ region u v x y := by
    intro x y
    rw [Set.mem_setOf_eq, reach_iff, h1, h2]
    simp [hl]
  have r0 : row n l 0 = u + v + 1 := by
    unfold row
    rw [card_Icc' (-v) u _ (fun y => by rw [hS]; unfold region; omega)]
    omega
  have rp : ∀ i : ℕ, row n l (↑i+1) = if i < u then ((u:ℤ)+v) - i else 0 := by
    intro i
    unfold row
    split_ifs with h
    · rw [card_Icc' (-v) (u-i-1) _ (fun y => by rw [hS]; unfold region; omega)]
      omega
    · rw [card_Icc' 1 0 _ (fun y => by rw [hS]; unfold region; omega)]
      omega
  have rm : ∀ i : ℕ, row n l (-(↑i+1)) = if i < v then ((u:ℤ)+v) - i else 0 := by
    intro i
    unfold row
    split_ifs with h
    · rw [card_Icc' (-v+i+1) u _ (fun y => by rw [hS]; unfold region; omega)]
      omega
    · rw [card_Icc' 1 0 _ (fun y => by rw [hS]; unfold region; omega)]
      omega
  have s1 := sum_aux ((u:ℤ)+v) u n
  have s2 := sum_aux ((u:ℤ)+v) v n
  rw [min_eq_right hu] at s1
  rw [min_eq_right hv] at s2
  unfold layer
  simp only [r0, rp, rm]
  rw [Finset.sum_add_distrib]
  linear_combination s1 + s2

def L2 (u v : ℤ) : ℤ := u^2 + v^2 + 4*u*v + 3*(u+v) + 2

def f (N : ℤ) (i : ℕ) : ℤ :=
  L2 (N - (i+1) + ((i+4)/4 : ℕ)) (N - (i+1) + ((i+2)/4 : ℕ)) +
  L2 (N - (i+1) + ((i+3)/4 : ℕ)) (N - (i+1) + ((i+1)/4 : ℕ))

lemma layer_eq' (n : ℕ) (l : ℤ) (hl : |l| ≤ n) :
    2 * layer n l = L2 (n - |l| + U l) (n - |l| + V l) := by
  have h0 := UV_nonneg l
  have h3 : U l ≤ |l| ∧ V l ≤ |l| := by
    unfold U V
    rcases le_or_gt 0 l with h | h
    · rw [if_pos h, if_pos h, abs_of_nonneg h]; omega
    · rw [if_neg (by omega), if_neg (by omega), abs_of_neg h]; omega
  have := layer_eq n l (n - |l| + U l).toNat (n - |l| + V l).toNat (by omega) (by omega) hl
    (by omega) (by omega)
  rw [this, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  rfl

lemma a_eq (n : ℕ) : 2 * a n = L2 n n + ∑ i ∈ Finset.range n, f n i := by
  have z : 2 * layer n 0 = L2 n n := by
    rw [layer_eq' n 0 (by simp)]
    simp [U, V]
  have s : 2 * ∑ i ∈ Finset.range n, (layer n (↑i+1) + layer n (-(↑i+1))) =
      ∑ i ∈ Finset.range n, f n i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.1 hi
    have e1 : |(i:ℤ)+1| = i+1 := abs_of_nonneg (by omega)
    have e2 : |-((i:ℤ)+1)| = i+1 := by rw [abs_neg, e1]
    rw [mul_add, layer_eq' n _ (by omega), layer_eq' n _ (by omega), e1, e2]
    unfold f U V
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    congr 2 <;> push_cast <;> omega
  unfold a
  rw [mul_add, z, s]

lemma f0 (N : ℤ) (q : ℕ) : f N (4*q) =
    L2 (N-4*q-1+(q+1)) (N-4*q-1+q) + L2 (N-4*q-1+q) (N-4*q-1+q) := by
  unfold f
  rw [show (4*q+4)/4 = q+1 by omega, show (4*q+2)/4 = q by omega, show (4*q+3)/4 = q by omega,
    show (4*q+1)/4 = q by omega]
  unfold L2; push_cast; ring
lemma f1 (N : ℤ) (q : ℕ) : f N (4*q+1) =
    L2 (N-4*q-2+(q+1)) (N-4*q-2+q) + L2 (N-4*q-2+(q+1)) (N-4*q-2+q) := by
  unfold f
  rw [show (4*q+1+4)/4 = q+1 by omega, show (4*q+1+2)/4 = q by omega,
    show (4*q+1+3)/4 = q+1 by omega, show (4*q+1+1)/4 = q by omega]
  unfold L2; push_cast; ring
lemma f2 (N : ℤ) (q : ℕ) : f N (4*q+2) =
    L2 (N-4*q-3+(q+1)) (N-4*q-3+(q+1)) + L2 (N-4*q-3+(q+1)) (N-4*q-3+q) := by
  unfold f
  rw [show (4*q+2+4)/4 = q+1 by omega, show (4*q+2+2)/4 = q+1 by omega,
    show (4*q+2+3)/4 = q+1 by omega, show (4*q+2+1)/4 = q by omega]
  unfold L2; push_cast; ring
lemma f3 (N : ℤ) (q : ℕ) : f N (4*q+3) =
    L2 (N-4*q-4+(q+1)) (N-4*q-4+(q+1)) + L2 (N-4*q-4+(q+1)) (N-4*q-4+(q+1)) := by
  unfold f
  rw [show (4*q+3+4)/4 = q+1 by omega, show (4*q+3+2)/4 = q+1 by omega,
    show (4*q+3+3)/4 = q+1 by omega, show (4*q+3+1)/4 = q+1 by omega]
  unfold L2; push_cast; ring

lemma T (N : ℤ) (q : ℕ) : ∑ i ∈ Finset.range (4*q), f N i =
    2*q - 18*q^2 + 144*q^3 + 12*N*q - 144*N*q^2 + 48*N^2*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4*(q+1) = 4*q+1+1+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, f0]
    rw [show 4*q+1+1 = 4*q+2 by ring, show 4*q+2+1 = 4*q+3 by ring, f1, f2, f3]
    unfold L2; push_cast; ring

lemma a0 (q : ℕ) : a (4*q) = 1 + 13*q + 63*q^2 + 168*q^3 := by
  have h := a_eq (4*q)
  rw [T] at h
  unfold L2 at h; push_cast at h; linarith
lemma a1 (q : ℕ) : a (4*q+1) = 11 + 76*q + 189*q^2 + 168*q^3 := by
  have h := a_eq (4*q+1)
  rw [Finset.sum_range_succ, T, f0] at h
  unfold L2 at h; push_cast at h; linarith
lemma a2 (q : ℕ) : a (4*q+2) = 44 + 202*q + 315*q^2 + 168*q^3 := by
  have h := a_eq (4*q+2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, T, f0, f1] at h
  unfold L2 at h; push_cast at h; linarith
lemma a3 (q : ℕ) : a (4*q+3) = 117 + 391*q + 441*q^2 + 168*q^3 := by
  have h := a_eq (4*q+3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, T, f0, f1, f2] at h
  unfold L2 at h; push_cast at h; linarith

lemma rec (n : ℕ) : a (n+7) = 3*a (n+6) - 3*a (n+5) + a (n+4) + a (n+3) -
      3*a (n+2) + 3*a (n+1) - a n := by
  obtain ⟨q, h | h | h | h⟩ : ∃ q, n = 4*q ∨ n = 4*q+1 ∨ n = 4*q+2 ∨ n = 4*q+3 :=
    ⟨n/4, by omega⟩
  · subst h
    rw [show 4*q+7 = 4*(q+1)+3 by ring, show 4*q+6 = 4*(q+1)+2 by ring,
      show 4*q+5 = 4*(q+1)+1 by ring, show 4*q+4 = 4*(q+1) by ring]
    simp only [a0, a1, a2, a3]; push_cast; ring
  · subst h
    rw [show 4*q+1+7 = 4*(q+2) by ring, show 4*q+1+6 = 4*(q+1)+3 by ring,
      show 4*q+1+5 = 4*(q+1)+2 by ring, show 4*q+1+4 = 4*(q+1)+1 by ring,
      show 4*q+1+3 = 4*(q+1) by ring, show 4*q+1+2 = 4*q+3 by ring,
      show 4*q+1+1 = 4*q+2 by ring]
    simp only [a0, a1, a2, a3]; push_cast; ring
  · subst h
    rw [show 4*q+2+7 = 4*(q+2)+1 by ring, show 4*q+2+6 = 4*(q+2) by ring,
      show 4*q+2+5 = 4*(q+1)+3 by ring, show 4*q+2+4 = 4*(q+1)+2 by ring,
      show 4*q+2+3 = 4*(q+1)+1 by ring, show 4*q+2+2 = 4*(q+1) by ring,
      show 4*q+2+1 = 4*q+3 by ring]
    simp only [a0, a1, a2, a3]; push_cast; ring
  · subst h
    rw [show 4*q+3+7 = 4*(q+2)+2 by ring, show 4*q+3+6 = 4*(q+2)+1 by ring,
      show 4*q+3+5 = 4*(q+2) by ring, show 4*q+3+4 = 4*(q+1)+3 by ring,
      show 4*q+3+3 = 4*(q+1)+2 by ring, show 4*q+3+2 = 4*(q+1)+1 by ring,
      show 4*q+3+1 = 4*(q+1) by ring]
    simp only [a0, a1, a2, a3]; push_cast; ring

open PowerSeries

lemma gf : mk a * ((1 - X)^4 * (1 + X) * (1 + X^2)) =
      (1 + 8*X + 14*X^2 + 17*X^3 + 14*X^4 + 8*X^5 + X^6 : PowerSeries ℤ) := by
  have v0 : a 0 = 1 := by simpa using a0 0
  have v1 : a 1 = 11 := by simpa using a1 0
  have v2 : a 2 = 44 := by simpa using a2 0
  have v3 : a 3 = 117 := by simpa using a3 0
  have v4 : a 4 = 245 := by have := a0 1; norm_num at this; exact this
  have v5 : a 5 = 444 := by have := a1 1; norm_num at this; exact this
  have v6 : a 6 = 729 := by have := a2 1; norm_num at this; exact this
  have e : mk a * ((1 - X)^4 * (1 + X) * (1 + X^2)) =
      mk a - C (3:ℤ) * (mk a * X^1) + C (3:ℤ) * (mk a * X^2) - mk a * X^3 - mk a * X^4
        + C (3:ℤ) * (mk a * X^5) - C (3:ℤ) * (mk a * X^6) + mk a * X^7 := by
    rw [show (C (3:ℤ) : PowerSeries ℤ) = 3 from map_ofNat _ 3]
    ring
  have e2 : (1 + 8*X + 14*X^2 + 17*X^3 + 14*X^4 + 8*X^5 + X^6 : PowerSeries ℤ) =
      X^0 + C (8:ℤ) * X^1 + C (14:ℤ) * X^2 + C (17:ℤ) * X^3 + C (14:ℤ) * X^4
        + C (8:ℤ) * X^5 + X^6 := by
    rw [show (C (8:ℤ) : PowerSeries ℤ) = 8 from map_ofNat _ 8,
      show (C (14:ℤ) : PowerSeries ℤ) = 14 from map_ofNat _ 14,
      show (C (17:ℤ) : PowerSeries ℤ) = 17 from map_ofNat _ 17]
    ring
  rw [e, e2]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mul_X_pow', coeff_mk]
  by_cases h : n < 7
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have h1 : m + 7 - 1 = m + 6 := by omega
    have h2 : m + 7 - 2 = m + 5 := by omega
    have h3 : m + 7 - 3 = m + 4 := by omega
    have h4 : m + 7 - 4 = m + 3 := by omega
    have h5 : m + 7 - 5 = m + 2 := by omega
    have h6 : m + 7 - 6 = m + 1 := by omega
    have h7 : m + 7 - 7 = m := by omega
    rw [h1, h2, h3, h4, h5, h6, h7]
    repeat rw [if_pos (by omega)]
    repeat rw [if_neg (by omega)]
    rw [rec m]; ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a299286_c2.main := by
  exact ⟨OMA_Helpers.rec, OMA_Helpers.gf⟩

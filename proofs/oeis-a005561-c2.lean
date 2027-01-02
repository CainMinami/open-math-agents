import OMAStatements.S_oeis_a005561_c2
import Mathlib

/-
Route (the classical reflection principle). Turning the lattice by 45 degrees, a step E, W, N or S
becomes a pair of independent steps of size one, so the free walks of length n from the origin to
(p, q) number W n p q = B n (p + q) * B n (p - q), where B n s counts the words of n signs with sum s.
The signed sum R of W over the reflections in x = -1 and y = -1 obeys the same one-step recursion as
the quadrant walks and vanishes on those lines, so it equals the number Q of quadrant walks to each
end point (Q_eq_R, by induction on the length). Summing over the end column telescopes to four
values of B (cnt_B), which are binomial coefficients (B_form) or zero by parity or size; Pascal's
rule turns them into Hanna's formula (cnt_col). The second conjunct is the former edition's proof
by caa1982 (site PR 26310), copied word for word.
-/

namespace OMA.P_oeis_a005561_c2

open OMA.S_oeis_a005561_c2

/-! ## Free walks: the numbers `B n s` of `±1` sequences of length `n` with sum `s`. -/

def B : ℕ → ℤ → ℤ
  | 0, s => if s = 0 then 1 else 0
  | n + 1, s => B n (s - 1) + B n (s + 1)

theorem B_big (n : ℕ) (s : ℤ) (h : (n : ℤ) < s ∨ s < -(n : ℤ)) : B n s = 0 := by
  induction n generalizing s with
  | zero => simp only [B]; rw [if_neg]; omega
  | succ n ih =>
    simp only [B]
    rw [ih (s - 1) (by push_cast at h; omega), ih (s + 1) (by push_cast at h; omega)]
    simp

theorem B_neg (n : ℕ) (s : ℤ) : B n (-s) = B n s := by
  induction n generalizing s with
  | zero => simp only [B, neg_eq_zero]
  | succ n ih =>
    simp only [B]
    rw [show -s - 1 = -(s + 1) by ring, show -s + 1 = -(s - 1) by ring, ih, ih]
    ring

theorem B_par (n : ℕ) (s : ℤ) (h : ((n : ℤ) + s) % 2 = 1) : B n s = 0 := by
  induction n generalizing s with
  | zero => simp only [B]; rw [if_neg]; push_cast at h; omega
  | succ n ih =>
    simp only [B]
    rw [ih (s - 1) (by push_cast at h; omega), ih (s + 1) (by push_cast at h; omega)]
    simp

theorem B_form (n k : ℕ) (s : ℤ) (h : s = (n : ℤ) - 2 * (k : ℤ)) : B n s = (n.choose k : ℤ) := by
  induction n generalizing k s with
  | zero =>
    simp only [B]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h]
    · rw [if_neg (by push_cast at h; omega), Nat.choose_eq_zero_of_lt hk]; simp
  | succ n ih =>
    simp only [B]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ih 0 (s - 1) (by push_cast at h ⊢; omega), B_big n (s + 1) (by push_cast at h; omega)]
      simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [ih (k + 1) (s - 1) (by push_cast at h ⊢; omega), ih k (s + 1) (by push_cast at h ⊢; omega),
        Nat.choose_succ_succ n k]
      push_cast; ring

/-- The shifted value used for the last term of the odd case. -/
theorem B_shift (N m : ℕ) (s : ℤ) (h : s = (N : ℤ) - 2 * (m : ℤ) + 2) :
    B N s = ((N + 1).choose m : ℤ) - (N.choose m : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [B_big N s (by omega)]; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [B_form N m s (by push_cast at h ⊢; omega), Nat.choose_succ_succ N m]
    push_cast; ring

/-! ## Free walks in the plane after the 45 degree turn: `W n p q = B n (p + q) * B n (p - q)`. -/

def W (n : ℕ) (p q : ℤ) : ℤ := B n (p + q) * B n (p - q)

theorem W_succ (n : ℕ) (p q : ℤ) :
    W (n + 1) p q = W n (p - 1) q + W n (p + 1) q + W n p (q - 1) + W n p (q + 1) := by
  simp only [W, B]
  rw [show p - 1 + q = p + q - 1 by ring, show p - 1 - q = p - q - 1 by ring,
    show p + 1 + q = p + q + 1 by ring, show p + 1 - q = p - q + 1 by ring,
    show p + (q - 1) = p + q - 1 by ring, show p - (q - 1) = p - q + 1 by ring,
    show p + (q + 1) = p + q + 1 by ring, show p - (q + 1) = p - q - 1 by ring]
  ring

/-- The reflected count for the quadrant (reflections in `x = -1` and `y = -1`). -/
def R (n : ℕ) (i j : ℤ) : ℤ :=
  W n i j - W n (-2 - i) j - W n i (-2 - j) + W n (-2 - i) (-2 - j)

theorem R_succ (n : ℕ) (i j : ℤ) :
    R (n + 1) i j = R n (i - 1) j + R n (i + 1) j + R n i (j - 1) + R n i (j + 1) := by
  simp only [R, W_succ]
  rw [show -2 - i - 1 = -2 - (i + 1) by ring, show -2 - i + 1 = -2 - (i - 1) by ring,
    show -2 - j - 1 = -2 - (j + 1) by ring, show -2 - j + 1 = -2 - (j - 1) by ring]
  ring

theorem R_left (n : ℕ) (j : ℤ) : R n (-1) j = 0 := by
  simp only [R]; rw [show (-2 : ℤ) - -1 = -1 by norm_num]; ring

theorem R_right (n : ℕ) (i : ℤ) : R n i (-1) = 0 := by
  simp only [R]; rw [show (-2 : ℤ) - -1 = -1 by norm_num]; ring

theorem W_zero (p q : ℤ) : W 0 p q = if p = 0 ∧ q = 0 then 1 else 0 := by
  simp only [W, B]
  by_cases h : p = 0 ∧ q = 0
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]; norm_num
  · rw [if_neg h]
    by_cases h1 : p + q = 0
    · rw [if_pos h1, if_neg (by omega)]; norm_num
    · rw [if_neg h1]; norm_num

theorem R_zero (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) : R 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  simp only [R, W_zero]
  rw [if_neg (by omega : ¬(-2 - i = 0 ∧ j = 0)), if_neg (by omega : ¬(i = 0 ∧ -2 - j = 0)),
    if_neg (by omega : ¬(-2 - i = 0 ∧ -2 - j = 0))]
  ring

/-! ## The walks. -/

abbrev good {n : ℕ} (w : Fin n → Fin 4) : Prop :=
  ∀ k : Fin (n + 1), 0 ≤ (pos w k).1 ∧ 0 ≤ (pos w k).2

def Q (n : ℕ) (p : ℤ × ℤ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 4 => good w ∧ pos w n = p)).card

theorem pos_snoc {n : ℕ} (v : Fin n → Fin 4) (s : Fin 4) (k : ℕ) :
    pos (Fin.snoc (α := fun _ => Fin 4) v s) k = pos v k + (if n < k then stepVec s else 0) := by
  unfold pos
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

theorem pos_ge {n : ℕ} (v : Fin n → Fin 4) (k : ℕ) (h : n ≤ k) : pos v k = pos v n := by
  unfold pos
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos (by omega), if_pos i.isLt]

theorem good_snoc {n : ℕ} (v : Fin n → Fin 4) (s : Fin 4) :
    good (Fin.snoc (α := fun _ => Fin 4) v s) ↔
      good v ∧ (0 ≤ (pos v n + stepVec s).1 ∧ 0 ≤ (pos v n + stepVec s).2) := by
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have := h ⟨k.val, by omega⟩
      rw [pos_snoc, if_neg (by simp; omega)] at this
      simpa using this
    · have := h ⟨n + 1, by omega⟩
      rw [pos_snoc, if_pos (by simp), pos_ge v (n + 1) (by omega)] at this
      exact this
  · rintro ⟨h1, h2⟩ k
    rw [pos_snoc]
    by_cases hk : n < (k : ℕ)
    · rw [if_pos hk, pos_ge v k (by omega)]; exact h2
    · rw [if_neg hk]; simpa using h1 ⟨k.val, by omega⟩

theorem Q_neg (n : ℕ) (p : ℤ × ℤ) (hp : ¬(0 ≤ p.1 ∧ 0 ≤ p.2)) : Q n p = 0 := by
  unfold Q
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro w - ⟨hg, hw⟩
  apply hp
  have := hg (Fin.last n)
  rw [Fin.val_last, hw] at this
  exact this

theorem Q_zero (p : ℤ × ℤ) : Q 0 p = if p = 0 then 1 else 0 := by
  have hpos : ∀ (w : Fin 0 → Fin 4) (k : ℕ), pos w k = 0 := by intro w k; simp [pos]
  unfold Q
  by_cases h : p = 0
  · rw [if_pos h, Finset.filter_true_of_mem]
    · simp
    · intro w _
      refine ⟨fun k => ?_, ?_⟩
      · rw [hpos]; simp
      · rw [hpos, h]
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro w - ⟨-, hw⟩
    apply h; rw [← hw, hpos]

theorem Q_succ (n : ℕ) (p : ℤ × ℤ) (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    Q (n + 1) p = ∑ s : Fin 4, Q n (p - stepVec s) := by
  unfold Q
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (n + 1) → Fin 4 => w (Fin.last n))
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.filter_filter]
  refine Finset.card_nbij' (fun w => Fin.init w) (fun v => Fin.snoc (α := fun _ => Fin 4) v s)
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    obtain ⟨⟨hg, hp'⟩, hs⟩ := hw
    have hw' : Fin.snoc (α := fun _ => Fin 4) (Fin.init w) s = w := by
      rw [← hs]; exact Fin.snoc_init_self w
    rw [← hw', good_snoc] at hg
    rw [← hw', pos_snoc, if_pos (by omega), pos_ge _ (n + 1) (by omega)] at hp'
    refine ⟨hg.1, ?_⟩
    rw [← hp']; simp
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    obtain ⟨hg, hv'⟩ := hv
    have he : pos v n + stepVec s = p := by rw [hv']; simp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [good_snoc, he]; exact ⟨hg, hp⟩
    · rw [pos_snoc, if_pos (by omega), pos_ge _ (n + 1) (by omega), he]
    · simp
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    rw [← hw.2]; exact Fin.snoc_init_self w
  · intro v _
    funext i; simp [Fin.init]

theorem Q_eq_R (n : ℕ) : ∀ i j : ℤ, -1 ≤ i → -1 ≤ j → (Q n (i, j) : ℤ) = R n i j := by
  induction n with
  | zero =>
    intro i j hi hj
    by_cases h : i = -1 ∨ j = -1
    · rcases h with rfl | rfl
      · rw [Q_neg 0 _ (by simp), R_left]; simp
      · rw [Q_neg 0 _ (by simp), R_right]; simp
    · rw [Q_zero, R_zero i j (by omega) (by omega)]
      by_cases h0 : i = 0 ∧ j = 0
      · rw [if_pos h0, if_pos (by rw [h0.1, h0.2]; rfl)]; simp
      · rw [if_neg h0, if_neg (by intro h'; apply h0; simp [Prod.ext_iff] at h'; omega)]; simp
  | succ n ih =>
    intro i j hi hj
    by_cases h : i = -1 ∨ j = -1
    · rcases h with rfl | rfl
      · rw [Q_neg _ _ (by simp), R_left]; simp
      · rw [Q_neg _ _ (by simp), R_right]; simp
    · rw [Q_succ n (i, j) (by simp; omega), R_succ, Fin.sum_univ_four]
      have s0 : stepVec 0 = (1, 0) := rfl
      have s1 : stepVec 1 = (-1, 0) := rfl
      have s2 : stepVec 2 = (0, 1) := rfl
      have s3 : stepVec 3 = (0, -1) := rfl
      rw [s0, s1, s2, s3]
      simp only [Prod.mk_sub_mk, sub_zero]
      push_cast
      rw [ih (i - 1) j (by omega) (by omega), ih (i - -1) j (by omega) (by omega),
        ih i (j - 1) (by omega) (by omega), ih i (j - -1) (by omega) (by omega)]
      rw [show i - -1 = i + 1 by ring, show j - -1 = j + 1 by ring]

/-! ## Walks ending at height `y`, summed over the end column. -/

def cnt (y : ℤ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin 4 => good w ∧ (pos w n).2 = y)).card

theorem pos_fst_le {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) : (pos w k).1 ≤ n := by
  unfold pos
  rw [Prod.fst_sum]
  calc ∑ i : Fin n, (if i.val < k then stepVec (w i) else 0).1 ≤ ∑ _i : Fin n, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · generalize w i = s
          fin_cases s <;> simp [stepVec]
        · simp
    _ = n := by simp

theorem cnt_sum (y : ℤ) (n : ℕ) : cnt y n = ∑ i ∈ Finset.range (n + 1), Q n ((i : ℤ), y) := by
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Fin 4 => (pos w n).1.toNat)
    (t := Finset.range (n + 1)) ?_]
  · apply Finset.sum_congr rfl
    intro i _
    unfold Q
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro w _
    constructor
    · rintro ⟨⟨hg, hy⟩, hi⟩
      refine ⟨hg, Prod.ext ?_ hy⟩
      have := (hg (Fin.last n)).1
      simp only [Fin.val_last] at this
      simp only
      omega
    · rintro ⟨hg, hp⟩
      refine ⟨⟨hg, by rw [hp]⟩, ?_⟩
      rw [hp]
      simp
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simp only [Finset.coe_range, Set.mem_Iio]
    have h1 := (hw.1 (Fin.last n)).1
    have h2 := pos_fst_le w n
    simp only [Fin.val_last] at h1
    omega

theorem tele (g : ℕ → ℤ) (M : ℕ) :
    ∑ i ∈ Finset.range M, (g i - g (i + 2)) = g 0 + g 1 - g M - g (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; ring

theorem W_refl_p (n : ℕ) (i q : ℤ) : W n (-2 - i) q = W n (i + 2) q := by
  unfold W
  rw [show -2 - i + q = -(i + 2 - q) by ring, show -2 - i - q = -(i + 2 + q) by ring, B_neg, B_neg]
  ring

theorem W_refl_q (n : ℕ) (p y : ℤ) : W n p (-2 - y) = W n p (y + 2) := by
  unfold W
  rw [show p + (-2 - y) = p - (y + 2) by ring, show p - (-2 - y) = p + (y + 2) by ring]
  ring

theorem W_big (N : ℕ) (q : ℤ) (hq : 0 ≤ q) (M : ℤ) (hM : (N : ℤ) < M) : W N M q = 0 := by
  unfold W
  rw [B_big N (M + q) (by omega)]
  ring

theorem W0 (N : ℕ) (q : ℤ) : W N 0 q = B N q * B N q := by
  unfold W
  rw [zero_add, zero_sub, B_neg]

theorem W1 (N : ℕ) (q : ℤ) : W N 1 q = B N (q + 1) * B N (q - 1) := by
  unfold W
  rw [show (1 : ℤ) + q = q + 1 by ring, show (1 : ℤ) - q = -(q - 1) by ring, B_neg]

theorem cnt_formula (y N : ℕ) :
    (cnt y N : ℤ) = W N 0 y + W N 1 y - W N 0 ((y : ℤ) + 2) - W N 1 ((y : ℤ) + 2) := by
  rw [cnt_sum]
  push_cast
  rw [Finset.sum_congr rfl (fun (i : ℕ) _ => Q_eq_R N (i : ℤ) (y : ℤ) (by omega) (by omega))]
  have hR : ∀ i : ℕ, R N (i : ℤ) (y : ℤ) =
      (W N (i : ℤ) y - W N ((i + 2 : ℕ) : ℤ) y) -
        (W N (i : ℤ) ((y : ℤ) + 2) - W N ((i + 2 : ℕ) : ℤ) ((y : ℤ) + 2)) := by
    intro i
    unfold R
    rw [W_refl_p, W_refl_q, W_refl_p, W_refl_q]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i _ => hR i), Finset.sum_sub_distrib,
    tele (fun i : ℕ => W N (i : ℤ) y), tele (fun i : ℕ => W N (i : ℤ) ((y : ℤ) + 2))]
  simp only [Nat.cast_zero, Nat.cast_one]
  rw [W_big N y (by omega) ((N + 1 : ℕ) : ℤ) (by push_cast; omega),
    W_big N y (by omega) ((N + 1 + 1 : ℕ) : ℤ) (by push_cast; omega),
    W_big N ((y : ℤ) + 2) (by omega) ((N + 1 : ℕ) : ℤ) (by push_cast; omega),
    W_big N ((y : ℤ) + 2) (by omega) ((N + 1 + 1 : ℕ) : ℤ) (by push_cast; omega)]
  ring

theorem cnt_B (y N : ℕ) :
    (cnt y N : ℤ) = B N y * B N y + B N ((y : ℤ) + 1) * B N ((y : ℤ) - 1) -
      B N ((y : ℤ) + 2) * B N ((y : ℤ) + 2) - B N ((y : ℤ) + 3) * B N ((y : ℤ) + 1) := by
  rw [cnt_formula, W0, W1, W0, W1]
  rw [show (y : ℤ) + 2 + 1 = y + 3 by ring, show (y : ℤ) + 2 - 1 = y + 1 by ring]

theorem cnt_small (y n : ℕ) (h : n < y) : cnt y n = 0 := by
  have hZ := cnt_B y n
  rw [B_big n y (by omega), B_big n ((y : ℤ) + 1) (by omega), B_big n ((y : ℤ) + 2) (by omega),
    B_big n ((y : ℤ) + 3) (by omega)] at hZ
  simp at hZ
  exact_mod_cast hZ

theorem cnt_diag (y : ℕ) : cnt y y = 1 := by
  have hZ := cnt_B y y
  rw [B_form y 0 y (by simp), B_big y ((y : ℤ) + 1) (by omega), B_big y ((y : ℤ) + 2) (by omega),
    B_big y ((y : ℤ) + 3) (by omega)] at hZ
  simp at hZ
  exact_mod_cast hZ

theorem cnt_col (y t N : ℕ) (hN : N = y + t + 1) :
    (cnt y N : ℚ) = ((N + 1).choose ((t + 2) / 2) : ℚ) * (N.choose ((t + 1) / 2) : ℚ) -
      ((N + 1).choose ((t + 1) / 2) : ℚ) * (N.choose (t / 2) : ℚ) := by
  have hQ : (cnt y N : ℚ) = ((cnt y N : ℤ) : ℚ) := by norm_cast
  have hZ := cnt_B y N
  obtain ⟨m, rfl | rfl⟩ : ∃ m, t = 2 * m ∨ t = 2 * m + 1 := ⟨t / 2, by omega⟩
  · rw [show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show 2 * m / 2 = m by omega]
    rw [B_par N y (by push_cast; omega), B_par N ((y : ℤ) + 2) (by push_cast; omega),
      B_form N m ((y : ℤ) + 1) (by push_cast; omega), B_form N (m + 1) ((y : ℤ) - 1) (by push_cast; omega),
      B_shift N m ((y : ℤ) + 3) (by push_cast; omega)] at hZ
    rw [hQ, hZ, Nat.choose_succ_succ N m]
    push_cast
    ring
  · rw [show (2 * m + 1 + 2) / 2 = m + 1 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega]
    rw [B_form N (m + 1) y (by push_cast; omega), B_form N m ((y : ℤ) + 2) (by push_cast; omega),
      B_par N ((y : ℤ) + 1) (by push_cast; omega), B_par N ((y : ℤ) - 1) (by push_cast; omega),
      B_par N ((y : ℤ) + 3) (by push_cast; omega)] at hZ
    rw [hQ, hZ, Nat.choose_succ_succ N m]
    push_cast
    ring

/-! ## The statement's count. -/

theorem wc (n : ℕ) : walkCount n = cnt ((3 : ℕ) : ℤ) n := by
  unfold walkCount cnt
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro w _
  simp

theorem count_eq (n : ℕ) : (walkCount n : ℚ) = a n := by
  rw [wc]
  rcases Nat.lt_or_ge n 3 with h | h
  · rw [cnt_small 3 n h]
    interval_cases n <;> simp [a]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h
    rcases t with _ | t
    · rw [zero_add, cnt_diag 3]
      simp [a, column]
    · rw [cnt_col 3 t (t + 1 + 3) (by omega)]
      simp only [a, column]
      rw [show 3 + t + 1 = t + 1 + 3 by omega]

end OMA.P_oeis_a005561_c2

open OMA.S_oeis_a005561_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a005561_c2.main := by
  refine ⟨OMA.P_oeis_a005561_c2.count_eq, ?_⟩
  -- The former edition's proof (caa1982, site PR 26310).
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases k with _ | k
  · norm_num [a, column, Nat.choose]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp (disch := omega) [a, column, add_assoc,
    show ∀ c, 3+(2*i+c)=2*i+(c+3) by omega, show ∀ c, (2*i+c)/2 = i+c/2 by omega, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*i+c-(i+m) = i+(c-m) by omega, show ∀ c, 2*i+c-i = i+c by omega,
    Nat.factorial_succ] <;>
  field_simp <;> ring

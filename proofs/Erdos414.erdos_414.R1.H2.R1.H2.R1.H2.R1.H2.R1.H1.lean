import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Step Erdos414.erdos_414.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos414.erdos_414.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @dogaozden

open Erdos414

def c (n d : ℕ) : ℕ := Nat.mul (Nat.sub 1 (Nat.mod n d))
  (Nat.sub (Nat.sub (Nat.succ n) (Nat.mul d d)) (Nat.sub (Nat.sub (Nat.succ n) (Nat.mul d d)) 2))

theorem c_eq (n d : ℕ) : c n d = (1 - n % d) * (n + 1 - d * d - (n + 1 - d * d - 2)) := rfl

noncomputable def dl (n s : ℕ) : ℕ := Nat.rec 0 (fun d ih => Nat.add ih (c n (Nat.succ d))) s

theorem dl_s (n : ℕ) : ∀ s, dl n s = ∑ i ∈ Finset.range s, c n (i + 1)
  | 0 => (Finset.sum_range_zero _).symm
  | s + 1 => by
    rw [Finset.sum_range_succ, ← dl_s n s]
    rfl

theorem dc_t (n s : ℕ) (hn : 0 < n) (hs : n ≤ s * s) : dl n s = n.divisors.card := by
  have k : ∀ d ∈ n.divisors, c n d + c n (n / d) = 2 := fun d hd => by
    obtain ⟨e, rfl⟩ := (Nat.mem_divisors.1 hd).1
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hn
    have he0 : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at hn
    rw [Nat.mul_div_cancel_left e hd0, c_eq, c_eq, Nat.mul_mod_right, Nat.mul_mod_left,
      Nat.sub_zero, Nat.one_mul, Nat.one_mul]
    rcases lt_trichotomy d e with q | rfl | q
    · have := (Nat.mul_lt_mul_left hd0).2 q
      have := (Nat.mul_lt_mul_right he0).2 q
      omega
    · omega
    · have := (Nat.mul_lt_mul_left hd0).2 q
      have := (Nat.mul_lt_mul_right he0).2 q
      omega
  have e1 := Finset.sum_congr rfl k
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors n (c n), Finset.sum_const, smul_eq_mul] at e1
  change _ + ∑ d ∈ n.divisors, c n d = _ at e1
  have e2 : ∑ d ∈ n.divisors, c n d = ∑ d ∈ Finset.range (s + 1), c n d :=
    Finset.sum_congr_of_eq_on_inter (fun d _ h => by
        have : s * s < d * d :=
          Nat.mul_self_lt_mul_self (lt_of_not_ge fun q => h (Finset.mem_range.2 (by omega)))
        rw [c_eq, show n + 1 - d * d = 0 by omega]
        rfl)
      (fun d _ h => by
        have : ¬ n % d = 0 := fun q =>
          h (Nat.mem_divisors.2 ⟨Nat.dvd_of_mod_eq_zero q, hn.ne'⟩)
        rw [c_eq, show 1 - n % d = 0 by omega, Nat.zero_mul])
      fun _ _ _ => rfl
  have z : c n 0 = 0 := by rw [c_eq, Nat.mod_zero, show 1 - n = 0 by omega, Nat.zero_mul]
  rw [Finset.sum_range_succ', z] at e2
  rw [dl_s]
  omega

noncomputable def gm (s L : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | x + 1, m =>
    match (if m.testBit (x + dl (L + x) s) then m ||| 2 ^ x else m) with
    | 0 => 0
    | k + 1 => gm s L x (k + 1)

theorem gm_t (s C L : ℕ) (hL : 0 < L) : ∀ x m, L + x ≤ s * s →
    (∀ i, m.testBit i = true → ∃ k, h^[k] (L + i) = C) →
    ∀ i, (gm s L x m).testBit i = true → ∃ k, h^[k] (L + i) = C
  | 0, m, _, H => H
  | x + 1, m, hx, H => by
    rw [gm]
    split
    · exact fun i hi => absurd hi (by simp)
    · next k e =>
      refine gm_t s C L hL x _ (by omega) fun i hi => ?_
      have e' : _ = k + 1 := e
      rw [← e'] at hi
      split_ifs at hi with t
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hi
        rcases hi with hi | hi
        · exact H i hi
        · obtain rfl := of_decide_eq_true hi
          obtain ⟨k, hk⟩ := H _ t
          rw [dc_t (L + x) s (by omega) (by omega), ← Nat.add_assoc] at hk
          exact ⟨k + 1, hk⟩
      · exact H i hi

theorem blk (s C L B N w w' : ℕ) (hL : 0 < L) (hs : L + B ≤ s * s)
    (F : gm s L B (w <<< B) % 2 ^ N = w')
    (W : ∀ i, w.testBit i = true → ∃ k, h^[k] (L + B + i) = C) :
    ∀ i, w'.testBit i = true → ∃ k, h^[k] (L + i) = C := fun i hi =>
  gm_t s C L hL B _ hs (fun j hj => by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨h1, h2⟩ := hj
      have := W _ h2
      rwa [show L + B + (j - B) = L + j by omega] at this) i (by
    rw [← F, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi
    exact hi.2)

theorem tb (N i : ℕ) : (2 ^ N - 1).testBit i = true ↔ i < N := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun n _ h2 => by
  have T1 := blk 166 27270 26471 799 128 (2 ^ 0) 340282366920938463463374607431768211455 (by omega) (by omega) (by decide +kernel)
    fun i hi => by
      rw [Nat.testBit_two_pow] at hi
      rw [← of_decide_eq_true hi]
      exact ⟨0, rfl⟩
  have T2 := blk 166 27270 25671 800 128 340282366920938463463374607431768211455 340282366920938463463374607431768211455 (by omega) (by omega)
    (by decide +kernel) T1
  have T3 := blk 166 27270 24872 799 129 340282366920938463463374607431768211455 (2 ^ 129 - 1) (by omega) (by omega)
    (by decide +kernel) T2
  have F : ∀ j < 77, gm 166 (1 + 323 * j) 323 ((2 ^ 128 - 1) <<< 323) % 2 ^ 451 = 2 ^ 451 - 1 := by
    intro j hj
    interval_cases j <;> decide +kernel
  have R := Nat.decreasingInduction (n := 77)
    (motive := fun j _ => ∀ y, 1 + 323 * j ≤ y → y ≤ 25000 → ∃ i, h^[i] y = 27270)
    (fun j hj ih y hy hb => by
      by_cases q : 1 + 323 * (j + 1) ≤ y
      · exact ih y q hb
      · have := blk 166 27270 (1 + 323 * j) 323 451 (2 ^ 128 - 1) (2 ^ 451 - 1) (by omega) (by omega)
          (F j hj) (fun i hi => ih _ (by omega) (by
            have := (tb _ _).1 hi
            omega)) (y - (1 + 323 * j)) ((tb _ _).2 (by omega))
        rwa [show 1 + 323 * j + (y - (1 + 323 * j)) = y by omega] at this)
    (fun y hy hb => by
      have := T3 (y - 24872) ((tb _ _).2 (by omega))
      rwa [show 24872 + (y - 24872) = y by omega] at this) (Nat.zero_le _)
  obtain ⟨i, hi⟩ := R n (by omega) h2
  obtain ⟨j, hj⟩ := R 1 (by omega) (by omega)
  exact ⟨i, j, hi.trans hj.symm⟩

import OMAReductions.R_oeis_a322051_R1_H1_R2_H2_R1

open OMA.S_oeis_a322051
open OMA.R_oeis_a322051_R1_H1_R2_H2_R1

namespace A322051H1Proof

private def P (t : ℕ) (a b : ℤ) : Prop :=
  ((t : ℤ) + a - b, 2 * (t : ℤ) - a) ∈ gen t

private lemma P_neg {t : ℕ} {a b : ℤ} (h : a < 0 ∨ b < 0) : ¬ P t a b := by
  intro hp
  have := corner_out hp
  omega

private lemma P_zero (a b : ℤ) : P 0 a b ↔ a = 0 ∧ b = 0 := by
  simp only [P, gen, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero]
  omega

private noncomputable def ind (q : Prop) : ℕ := by
  classical exact if q then 1 else 0

private lemma ind_eq_one {q : Prop} : ind q = 1 ↔ q := by
  classical simp [ind]

private lemma ind_eq_zero {q : Prop} : ind q = 0 ↔ ¬ q := by
  classical simp [ind]

private lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  classical simp only [ind, h]

private lemma ind_add_eq_one_iff (p q : Prop) : ind p + ind q = 1 ↔ (p ↔ ¬ q) := by
  classical unfold ind; split_ifs <;> simp_all

private lemma ind_add_ne_one_of_iff {p q : Prop} (h : p ↔ q) : ind p + ind q ≠ 1 := by
  classical unfold ind; split_ifs <;> simp_all

private lemma ind_three_ne_one {p q r : Prop} (h : p ↔ (q ↔ ¬ r)) :
    ind p + ind q + ind r ≠ 1 := by
  classical unfold ind; split_ifs <;> simp_all

private lemma ind_three_ne_one' {p q r : Prop} (h : p ↔ (q ↔ ¬ r)) :
    ind p + (ind q + ind r) ≠ 1 := by
  classical unfold ind; split_ifs <;> simp_all

private lemma ind_five_ne_one {x y z a b : Prop} (hy : y ↔ x) (hz : z ↔ x)
    (h : x ↔ (a ↔ ¬ b)) :
    ind x + ind y + ind z + ind a + ind b ≠ 1 := by
  rw [ind_congr hy, ind_congr hz]
  classical unfold ind; split_ifs <;> simp_all

private lemma ind_five_ne_one' {x y z a b : Prop} (hy : y ↔ x) (hz : z ↔ x)
    (h : x ↔ (a ↔ ¬ b)) :
    ind x + ind y + ind a + ind z + ind b ≠ 1 := by
  rw [ind_congr hy, ind_congr hz]
  classical unfold ind; split_ifs <;> simp_all

private lemma ind_four_pairs_ne_one {a b c d : Prop} (h1 : a ↔ b) (h2 : c ↔ d) :
    ind a + ind b + ind c + ind d ≠ 1 := by
  rw [ind_congr h1, ind_congr h2]
  classical unfold ind; split_ifs <;> omega

private lemma ind_four_pairs_ne_one' {a b c d : Prop} (h1 : a ↔ c) (h2 : b ↔ d) :
    ind a + ind b + ind c + ind d ≠ 1 := by
  rw [ind_congr h1, ind_congr h2]
  classical unfold ind; split_ifs <;> omega

private lemma iff_not_symm {p q r : Prop} (h : r ↔ (q ↔ ¬ p)) : (p ↔ ¬ q) ↔ r := by tauto
private lemma iff_of_not_xor {p q r : Prop} (h : r ↔ (q ↔ ¬ p)) (hnr : ¬ r) : p ↔ q := by tauto
private lemma xor_rot1 {p q r : Prop} (h : p ↔ (r ↔ ¬ q)) : p ↔ (q ↔ ¬ r) := by tauto
private lemma xor_rot2 {p q r : Prop} (h : q ↔ (r ↔ ¬ p)) : p ↔ (q ↔ ¬ r) := by tauto

private noncomputable def scnt (t : ℕ) (a b : ℤ) : ℕ :=
  ind (P t (a - 1) b) + ind (P t a (b - 2)) + ind (P t (a - 3) (b - 2)) +
  ind (P t (a - 1) (b - 4)) + ind (P t (a - 4) (b - 4)) +
  ind (P t (a - 3) (b - 6)) + ind (P t (a - 4) (b - 6))

private lemma filter_knight_card (t : ℕ) (a b : ℤ) :
    (knight.filter (fun d : ℤ × ℤ =>
      ((t : ℤ) + (a - (2 + d.2)) - (b - (3 + d.1 + d.2)), 2 * (t : ℤ) - (a - (2 + d.2))) ∈ gen t)).card =
    ind (P t a b) + scnt t a b := by
  classical
  rw [Finset.card_filter]
  have hsum : ∀ f : ℤ × ℤ → ℕ,
      ∑ d ∈ knight, f d =
        f (1, 2) + f (2, 1) + f (-1, 2) + f (-2, 1) +
        f (1, -2) + f (2, -1) + f (-1, -2) + f (-2, -1) := by
    intro f
    unfold knight
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum]
  have hite : ∀ (q : Prop) [Decidable q] (r : Prop), (q ↔ r) → (if q then 1 else 0) = ind r := by
    intro q _ r hqr
    unfold ind
    by_cases hr : r
    · rw [if_pos (hqr.2 hr), if_pos hr]
    · rw [if_neg (fun h => hr (hqr.1 h)), if_neg hr]
  have e1 : ((t : ℤ) + (a - (2 + (2 : ℤ))) - (b - (3 + (1 : ℤ) + 2)), 2 * (t : ℤ) - (a - (2 + 2))) ∈ gen t ↔
      P t (a - 4) (b - 6) := by
    unfold P; rw [show a - (2 + (2 : ℤ)) = a - 4 by ring, show b - (3 + (1 : ℤ) + 2) = b - 6 by ring]
  have e2 : ((t : ℤ) + (a - (2 + (1 : ℤ))) - (b - (3 + (2 : ℤ) + 1)), 2 * (t : ℤ) - (a - (2 + 1))) ∈ gen t ↔
      P t (a - 3) (b - 6) := by
    unfold P; rw [show a - (2 + (1 : ℤ)) = a - 3 by ring, show b - (3 + (2 : ℤ) + 1) = b - 6 by ring]
  have e3 : ((t : ℤ) + (a - (2 + (2 : ℤ))) - (b - (3 + (-1 : ℤ) + 2)), 2 * (t : ℤ) - (a - (2 + 2))) ∈ gen t ↔
      P t (a - 4) (b - 4) := by
    unfold P; rw [show a - (2 + (2 : ℤ)) = a - 4 by ring, show b - (3 + (-1 : ℤ) + 2) = b - 4 by ring]
  have e4 : ((t : ℤ) + (a - (2 + (1 : ℤ))) - (b - (3 + (-2 : ℤ) + 1)), 2 * (t : ℤ) - (a - (2 + 1))) ∈ gen t ↔
      P t (a - 3) (b - 2) := by
    unfold P; rw [show a - (2 + (1 : ℤ)) = a - 3 by ring, show b - (3 + (-2 : ℤ) + 1) = b - 2 by ring]
  have e5 : ((t : ℤ) + (a - (2 + (-2 : ℤ))) - (b - (3 + (1 : ℤ) + -2)), 2 * (t : ℤ) - (a - (2 + -2))) ∈ gen t ↔
      P t a (b - 2) := by
    unfold P; rw [show a - (2 + (-2 : ℤ)) = a by ring, show b - (3 + (1 : ℤ) + -2) = b - 2 by ring]
  have e6 : ((t : ℤ) + (a - (2 + (-1 : ℤ))) - (b - (3 + (2 : ℤ) + -1)), 2 * (t : ℤ) - (a - (2 + -1))) ∈ gen t ↔
      P t (a - 1) (b - 4) := by
    unfold P; rw [show a - (2 + (-1 : ℤ)) = a - 1 by ring, show b - (3 + (2 : ℤ) + -1) = b - 4 by ring]
  have e7 : ((t : ℤ) + (a - (2 + (-2 : ℤ))) - (b - (3 + (-1 : ℤ) + -2)), 2 * (t : ℤ) - (a - (2 + -2))) ∈ gen t ↔
      P t a b := by
    unfold P; rw [show a - (2 + (-2 : ℤ)) = a by ring, show b - (3 + (-1 : ℤ) + -2) = b by ring]
  have e8 : ((t : ℤ) + (a - (2 + (-1 : ℤ))) - (b - (3 + (-2 : ℤ) + -1)), 2 * (t : ℤ) - (a - (2 + -1))) ∈ gen t ↔
      P t (a - 1) b := by
    unfold P; rw [show a - (2 + (-1 : ℤ)) = a - 1 by ring, show b - (3 + (-2 : ℤ) + -1) = b by ring]
  rw [hite _ _ e1, hite _ _ e2, hite _ _ e3, hite _ _ e4,
      hite _ _ e5, hite _ _ e6, hite _ _ e7, hite _ _ e8]
  unfold scnt
  omega

private lemma P_succ (t : ℕ) (a b : ℤ) :
    P (t + 1) a b ↔ P t (a - 2) (b - 3) ∨ (¬ P t (a - 2) (b - 3) ∧ ind (P t a b) + scnt t a b = 1) := by
  have h := corner_rule t a b
  rw [filter_knight_card] at h
  exact h

private lemma P_succ_of_p {t : ℕ} {a b : ℤ} (h : P t (a - 2) (b - 3)) : P (t + 1) a b :=
  (P_succ t a b).2 (Or.inl h)

private lemma P_succ_eq_false_of_scnt_ge_two {t : ℕ} {a b : ℤ}
    (hp : ¬ P t (a - 2) (b - 3)) (hs : 2 ≤ scnt t a b) : ¬ P (t + 1) a b := by
  rw [P_succ]
  rintro (h | ⟨_, h⟩)
  · exact hp h
  · omega

private lemma P_domino (t : ℕ) (a b : ℤ) (r : ℕ) (h : P t a b) :
    P (t + r) (a + 2 * (r : ℤ)) (b + 3 * (r : ℤ)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have hstep : P (t + r + 1) (a + 2 * (r : ℤ) + 2) (b + 3 * (r : ℤ) + 3) := by
      apply P_succ_of_p
      simpa [add_sub_cancel_right] using ih
    have ha : a + 2 * ((r + 1 : ℕ) : ℤ) = a + 2 * (r : ℤ) + 2 := by push_cast; ring
    have hb : b + 3 * ((r + 1 : ℕ) : ℤ) = b + 3 * (r : ℤ) + 3 := by push_cast; ring
    rw [ha, hb, show t + (r + 1) = t + r + 1 by omega]
    exact hstep

/-! ### Binomial coefficients modulo 2 (elementary Lucas) -/

private def B2 (n k : ℕ) : Prop := n.choose k % 2 = 1

private lemma B2_zero_right (n : ℕ) : B2 n 0 := by simp [B2]

private lemma B2_zero_left {k : ℕ} (hk : 0 < k) : ¬ B2 0 k := by
  cases k with
  | zero => omega
  | succ k => simp [B2]

private lemma B2_succ (n k : ℕ) : B2 (n + 1) (k + 1) ↔ (B2 n k ↔ ¬ B2 n (k + 1)) := by
  unfold B2
  have h : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
  rw [h]
  omega

private lemma B2_lucas (n : ℕ) :
    (∀ k, B2 (2 * n) (2 * k) ↔ B2 n k) ∧
    (∀ k, ¬ B2 (2 * n) (2 * k + 1)) ∧
    (∀ k, B2 (2 * n + 1) (2 * k) ↔ B2 n k) ∧
    (∀ k, B2 (2 * n + 1) (2 * k + 1) ↔ B2 n k) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases k with
      | zero => simp [B2]
      | succ k =>
        unfold B2
        rw [Nat.choose_eq_zero_of_lt (by omega : 2 * 0 < 2 * (k + 1)),
            Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
    · intro k; simp [B2]
    · intro k; cases k with
      | zero => simp [B2]
      | succ k =>
        unfold B2
        rw [Nat.choose_eq_zero_of_lt (by omega : 2 * 0 + 1 < 2 * (k + 1)),
            Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
    · intro k; cases k with
      | zero => simp [B2]
      | succ k =>
        unfold B2
        rw [Nat.choose_eq_zero_of_lt (by omega : 2 * 0 + 1 < 2 * (k + 1) + 1),
            Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have step0 : ∀ k, B2 (2 * (n + 1)) (2 * k) ↔ B2 (n + 1) k := by
      intro k
      cases k with
      | zero => simp [B2]
      | succ k =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
            show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            B2_succ, h3, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, h2, B2_succ]
    have step1 : ∀ k, ¬ B2 (2 * (n + 1)) (2 * k + 1) := by
      intro k
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, B2_succ, h2, h3]
      tauto
    have step2 : ∀ k, B2 (2 * (n + 1) + 1) (2 * k) ↔ B2 (n + 1) k := by
      intro k
      cases k with
      | zero => simp [B2]
      | succ k =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, B2_succ]
        have hs1 : ¬ B2 (2 * (n + 1)) (2 * k + 1) := step1 k
        have hs0 : B2 (2 * (n + 1)) (2 * k + 1 + 1) ↔ B2 (n + 1) (k + 1) := by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; exact step0 (k + 1)
        tauto
    have step3 : ∀ k, B2 (2 * (n + 1) + 1) (2 * k + 1) ↔ B2 (n + 1) k := by
      intro k
      rw [B2_succ, step0]
      have hs1 : ¬ B2 (2 * (n + 1)) (2 * k + 1) := step1 k
      tauto
    exact ⟨step0, step1, step2, step3⟩

private lemma B2_two_even (n k : ℕ) : B2 (2 * n) (2 * k) ↔ B2 n k := (B2_lucas n).1 k
private lemma B2_two_odd (n k : ℕ) : ¬ B2 (2 * n) (2 * k + 1) := (B2_lucas n).2.1 k
private lemma B2_odd_even (n k : ℕ) : B2 (2 * n + 1) (2 * k) ↔ B2 n k := (B2_lucas n).2.2.1 k
private lemma B2_odd_odd (n k : ℕ) : B2 (2 * n + 1) (2 * k + 1) ↔ B2 n k := (B2_lucas n).2.2.2 k

private lemma B2_two (t : ℕ) : B2 t 2 ↔ t % 4 = 2 ∨ t % 4 = 3 := by
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
    rw [show 4 * r = 2 * (2 * r) by omega, show (2 : ℕ) = 2 * 1 by omega, B2_two_even,
        show (1 : ℕ) = 2 * 0 + 1 by omega]
    exact ⟨fun h => absurd h (B2_two_odd _ _), fun h => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
    rw [show 4 * r + 1 = 2 * (2 * r) + 1 by omega, show (2 : ℕ) = 2 * 1 by omega, B2_odd_even,
        show (1 : ℕ) = 2 * 0 + 1 by omega]
    exact ⟨fun h => absurd h (B2_two_odd _ _), fun h => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
    rw [show 4 * r + 2 = 2 * (2 * r + 1) by omega, show (2 : ℕ) = 2 * 1 by omega, B2_two_even,
        show (1 : ℕ) = 2 * 0 + 1 by omega, B2_odd_odd]
    exact ⟨fun _ => Or.inl (by omega), fun _ => B2_zero_right _⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
    rw [show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, show (2 : ℕ) = 2 * 1 by omega, B2_odd_even,
        show (1 : ℕ) = 2 * 0 + 1 by omega, B2_odd_odd]
    exact ⟨fun _ => Or.inr (by omega), fun _ => B2_zero_right _⟩

private lemma B2_three (t : ℕ) : B2 t 3 ↔ t % 4 = 3 := by
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
    rw [show 4 * r = 2 * (2 * r) by omega, show (3 : ℕ) = 2 * 1 + 1 by omega]
    exact ⟨fun h => absurd h (B2_two_odd _ _), fun h => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
    rw [show 4 * r + 1 = 2 * (2 * r) + 1 by omega, show (3 : ℕ) = 2 * 1 + 1 by omega, B2_odd_odd,
        show (1 : ℕ) = 2 * 0 + 1 by omega]
    exact ⟨fun h => absurd h (B2_two_odd _ _), fun h => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
    rw [show 4 * r + 2 = 2 * (2 * r + 1) by omega, show (3 : ℕ) = 2 * 1 + 1 by omega]
    exact ⟨fun h => absurd h (B2_two_odd _ _), fun h => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
    rw [show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, show (3 : ℕ) = 2 * 1 + 1 by omega, B2_odd_odd,
        show (1 : ℕ) = 2 * 0 + 1 by omega, B2_odd_odd]
    exact ⟨fun _ => by omega, fun _ => B2_zero_right _⟩

private lemma B2_add_pow_two : ∀ m t k : ℕ, k < 2 ^ m → (B2 (t + 2 ^ m) k ↔ B2 t k) := by
  intro m
  induction m with
  | zero =>
    intro t k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [B2]
  | succ m ih =>
    intro t k hk
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow] at hk ⊢
    rcases Nat.even_or_odd' t with ⟨t', rfl | rfl⟩ <;> rcases Nat.even_or_odd' k with ⟨k', rfl | rfl⟩
    · rw [show 2 * t' + 2 * 2 ^ m = 2 * (t' + 2 ^ m) by omega, B2_two_even, B2_two_even]
      exact ih t' k' (by omega)
    · rw [show 2 * t' + 2 * 2 ^ m = 2 * (t' + 2 ^ m) by omega]
      exact ⟨fun h => absurd h (B2_two_odd _ _), fun h => absurd h (B2_two_odd _ _)⟩
    · rw [show 2 * t' + 1 + 2 * 2 ^ m = 2 * (t' + 2 ^ m) + 1 by omega, B2_odd_even, B2_odd_even]
      exact ih t' k' (by omega)
    · rw [show 2 * t' + 1 + 2 * 2 ^ m = 2 * (t' + 2 ^ m) + 1 by omega, B2_odd_odd, B2_odd_odd]
      exact ih t' k' (by omega)

private lemma B2_mul_pow_two_sub_one : ∀ m M k : ℕ, 0 < M → k < 2 ^ m → B2 (M * 2 ^ m - 1) k := by
  intro m
  induction m with
  | zero =>
    intro M k _ hk
    have hk0 : k = 0 := by omega
    subst hk0; exact B2_zero_right _
  | succ m ih =>
    intro M k hM hk
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [hpow] at hk ⊢
    have hpos : 1 ≤ M * 2 ^ m := by
      have := Nat.one_le_two_pow (n := m)
      nlinarith
    have hmul : M * (2 * 2 ^ m) = 2 * (M * 2 ^ m) := by ring
    have heq : M * (2 * 2 ^ m) - 1 = 2 * (M * 2 ^ m - 1) + 1 := by omega
    rw [heq]
    rcases Nat.even_or_odd' k with ⟨k', rfl | rfl⟩
    · rw [B2_odd_even]; exact ih M k' hM (by omega)
    · rw [B2_odd_odd]; exact ih M k' hM (by omega)

/-! ### Row 0, Col 0, Col 1 -/

private lemma P_row0 (t : ℕ) : ∀ b : ℕ, P t 0 b ↔ ∃ k : ℕ, b = 2 * k ∧ B2 t k := by
  induction t with
  | zero =>
    intro b
    rw [P_zero]
    constructor
    · rintro ⟨_, hb⟩; exact ⟨0, by omega, B2_zero_right 0⟩
    · rintro ⟨k, rfl, hk⟩
      cases k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k => exact absurd hk (B2_zero_left (by omega))
  | succ t ih =>
    intro b
    rw [P_succ]
    have hp : ¬ P t (0 - 2) ((b : ℤ) - 3) := P_neg (Or.inl (by omega))
    have h1 : ¬ P t (0 - 1) (b : ℤ) := P_neg (Or.inl (by omega))
    have h3 : ¬ P t (0 - 3) ((b : ℤ) - 2) := P_neg (Or.inl (by omega))
    have h4 : ¬ P t (0 - 1) ((b : ℤ) - 4) := P_neg (Or.inl (by omega))
    have h5 : ¬ P t (0 - 4) ((b : ℤ) - 4) := P_neg (Or.inl (by omega))
    have h6 : ¬ P t (0 - 3) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
    have h7 : ¬ P t (0 - 4) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
    simp only [hp, false_or, not_false_eq_true, true_and, scnt,
      ind_eq_zero.2 h1, ind_eq_zero.2 h3, ind_eq_zero.2 h4,
      ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7, add_zero, zero_add]
    rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
    · cases k with
      | zero =>
        have h2 : ¬ P t 0 ((0 : ℕ) - 2 : ℤ) := P_neg (Or.inr (by omega))
        simp only [Nat.mul_zero, ind_eq_zero.2 h2, add_zero, ind_eq_one, ih 0]
        exact ⟨fun _ => ⟨0, rfl, B2_zero_right _⟩, fun _ => ⟨0, rfl, B2_zero_right _⟩⟩
      | succ k =>
        have hcast : ((2 * (k + 1) : ℕ) : ℤ) - 2 = ((2 * k : ℕ) : ℤ) := by push_cast; omega
        rw [hcast]
        have ha : P t 0 (2 * (k + 1) : ℕ) ↔ B2 t (k + 1) := by
          rw [ih]
          exact ⟨fun ⟨j, hj, h⟩ => by have hjk : j = k + 1 := (by omega); rwa [← hjk],
                 fun h => ⟨k + 1, rfl, h⟩⟩
        have hb : P t 0 (2 * k : ℕ) ↔ B2 t k := by
          rw [ih]
          exact ⟨fun ⟨j, hj, h⟩ => by have hjk : j = k := (by omega); rwa [← hjk],
                 fun h => ⟨k, rfl, h⟩⟩
        rw [ind_add_eq_one_iff, ha, hb]
        rw [iff_not_symm (B2_succ t k)]
        exact ⟨fun h => ⟨k + 1, rfl, h⟩,
               fun ⟨j, hj, h⟩ => by have hjk : j = k + 1 := (by omega); rwa [← hjk]⟩
    · have ha : ¬ P t 0 (2 * k + 1 : ℕ) := by rw [ih]; rintro ⟨j, hj, _⟩; omega
      have hb : ¬ P t 0 ((2 * k + 1 : ℕ) - 2 : ℤ) := by
        cases k with
        | zero => exact P_neg (Or.inr (by omega))
        | succ k =>
          have hc : ((2 * (k + 1) + 1 : ℕ) : ℤ) - 2 = ((2 * k + 1 : ℕ) : ℤ) := by push_cast; omega
          rw [hc, ih]; rintro ⟨j, hj, _⟩; omega
      simp only [ind_eq_zero.2 ha, ind_eq_zero.2 hb, add_zero]
      exact ⟨fun h => by omega, fun ⟨j, hj, _⟩ => by omega⟩

private lemma P_row0_even (t k : ℕ) : P t 0 (2 * k : ℕ) ↔ B2 t k := by
  rw [P_row0]
  exact ⟨fun ⟨j, hj, h⟩ => by have hjk : j = k := (by omega); rwa [← hjk],
         fun h => ⟨k, rfl, h⟩⟩

private lemma P_row0_odd (t k : ℕ) : ¬ P t 0 (2 * k + 1 : ℕ) := by
  rw [P_row0]; rintro ⟨j, hj, _⟩; omega

private lemma P_col0 (t : ℕ) : ∀ a : ℕ, P t a 0 ↔ B2 t a := by
  induction t with
  | zero =>
    intro a; rw [P_zero]
    cases a with
    | zero => exact ⟨fun _ => B2_zero_right 0, fun _ => ⟨rfl, rfl⟩⟩
    | succ a => exact ⟨fun ⟨h, _⟩ => by omega, fun h => absurd h (B2_zero_left (by omega))⟩
  | succ t ih =>
    intro a
    rw [P_succ]
    have hp : ¬ P t ((a : ℤ) - 2) (0 - 3) := P_neg (Or.inr (by omega))
    have h2 : ¬ P t (a : ℤ) (0 - 2) := P_neg (Or.inr (by omega))
    have h3 : ¬ P t ((a : ℤ) - 3) (0 - 2) := P_neg (Or.inr (by omega))
    have h4 : ¬ P t ((a : ℤ) - 1) (0 - 4) := P_neg (Or.inr (by omega))
    have h5 : ¬ P t ((a : ℤ) - 4) (0 - 4) := P_neg (Or.inr (by omega))
    have h6 : ¬ P t ((a : ℤ) - 3) (0 - 6) := P_neg (Or.inr (by omega))
    have h7 : ¬ P t ((a : ℤ) - 4) (0 - 6) := P_neg (Or.inr (by omega))
    simp only [hp, false_or, not_false_eq_true, true_and, scnt,
      ind_eq_zero.2 h2, ind_eq_zero.2 h3, ind_eq_zero.2 h4,
      ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7, add_zero]
    cases a with
    | zero =>
      have h1 : ¬ P t ((0 : ℕ) - 1 : ℤ) 0 := P_neg (Or.inl (by omega))
      simp only [ind_eq_zero.2 h1, add_zero, ind_eq_one, ih 0]
      exact ⟨fun _ => B2_zero_right _, fun _ => B2_zero_right _⟩
    | succ a =>
      have hc : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; omega
      rw [hc, ind_add_eq_one_iff, ih (a + 1), ih a]
      exact iff_not_symm (B2_succ t a)

private lemma P_col1 (t : ℕ) : ∀ a : ℕ, ¬ P t a 1 := by
  induction t with
  | zero => intro a; rw [P_zero]; omega
  | succ t ih =>
    intro a
    rw [P_succ]
    have hp : ¬ P t ((a : ℤ) - 2) (1 - 3) := P_neg (Or.inr (by omega))
    have h2 : ¬ P t (a : ℤ) (1 - 2) := P_neg (Or.inr (by omega))
    have h3 : ¬ P t ((a : ℤ) - 3) (1 - 2) := P_neg (Or.inr (by omega))
    have h4 : ¬ P t ((a : ℤ) - 1) (1 - 4) := P_neg (Or.inr (by omega))
    have h5 : ¬ P t ((a : ℤ) - 4) (1 - 4) := P_neg (Or.inr (by omega))
    have h6 : ¬ P t ((a : ℤ) - 3) (1 - 6) := P_neg (Or.inr (by omega))
    have h7 : ¬ P t ((a : ℤ) - 4) (1 - 6) := P_neg (Or.inr (by omega))
    have h0 : ¬ P t (a : ℤ) 1 := ih a
    have h1 : ¬ P t ((a : ℤ) - 1) 1 := by
      cases a with
      | zero => exact P_neg (Or.inl (by omega))
      | succ a =>
        have hc : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; omega
        rw [hc]; exact ih a
    simp only [hp, false_or, not_false_eq_true, true_and, scnt,
      ind_eq_zero.2 h0, ind_eq_zero.2 h1, ind_eq_zero.2 h2, ind_eq_zero.2 h3,
      ind_eq_zero.2 h4, ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7, add_zero]
    omega

/-! ### Row 1 -/

private lemma P_row1_step (t b : ℕ) :
    P (t + 1) 1 (b : ℕ) ↔
      ind (P t 1 (b : ℕ)) + ind (P t 0 (b : ℕ)) + ind (P t 1 ((b : ℤ) - 2)) +
      ind (P t 0 ((b : ℤ) - 4)) = 1 := by
  rw [P_succ]
  have hp : ¬ P t (1 - 2) ((b : ℤ) - 3) := P_neg (Or.inl (by omega))
  have h3 : ¬ P t (1 - 3) ((b : ℤ) - 2) := P_neg (Or.inl (by omega))
  have h5 : ¬ P t (1 - 4) ((b : ℤ) - 4) := P_neg (Or.inl (by omega))
  have h6 : ¬ P t (1 - 3) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
  have h7 : ¬ P t (1 - 4) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
  simp only [hp, false_or, not_false_eq_true, true_and, scnt,
    ind_eq_zero.2 h3, ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7, add_zero,
    show (1 : ℤ) - 1 = 0 by omega]
  constructor <;> intro h <;> omega

private lemma P_row1_step_0 {t : ℕ}
    (ih : ∀ b : ℕ, P t 1 b ↔ t % 2 = 1 ∧ ∃ k : ℕ, b = 4 * k ∧ B2 ((t + 1) / 2) k) (k : ℕ) :
    P (t + 1) 1 (4 * k : ℕ) ↔ (t + 1) % 2 = 1 ∧ ∃ j : ℕ, 4 * k = 4 * j ∧ B2 ((t + 1 + 1) / 2) j := by
  rw [P_row1_step]
  have h1_prev : ¬ P t 1 ((4 * k : ℕ) - 2 : ℤ) := by
    cases k with
    | zero => exact P_neg (Or.inr (by omega))
    | succ k =>
      have hc : ((4 * (k + 1) : ℕ) : ℤ) - 2 = ((4 * k + 2 : ℕ) : ℤ) := by push_cast; omega
      rw [hc, ih]; rintro ⟨_, j, hj, _⟩; omega
  rw [ind_eq_zero.2 h1_prev, add_zero]
  rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
  · have hself : ¬ P (2 * n) 1 (4 * k : ℕ) := by rw [ih]; omega
    rw [ind_eq_zero.2 hself, zero_add]
    have hn0 : P (2 * n) 0 (4 * k : ℕ) ↔ B2 n k := by
      rw [show (4 * k : ℕ) = 2 * (2 * k) by omega, P_row0_even, B2_two_even]
    cases k with
    | zero =>
      have h04 : ¬ P (2 * n) 0 ((4 * 0 : ℕ) - 4 : ℤ) := P_neg (Or.inr (by omega))
      rw [ind_eq_zero.2 h04, add_zero, ind_eq_one, hn0]
      exact ⟨fun _ => ⟨by omega, 0, rfl, B2_zero_right _⟩, fun _ => B2_zero_right _⟩
    | succ k =>
      have hc : ((4 * (k + 1) : ℕ) : ℤ) - 4 = ((4 * k : ℕ) : ℤ) := by push_cast; omega
      rw [hc]
      have hn4 : P (2 * n) 0 (4 * k : ℕ) ↔ B2 n k := by
        rw [show (4 * k : ℕ) = 2 * (2 * k) by omega, P_row0_even, B2_two_even]
      rw [ind_add_eq_one_iff, hn0, hn4]
      rw [iff_not_symm (B2_succ n k)]
      constructor
      · intro h; exact ⟨by omega, k + 1, rfl, by rwa [show (2 * n + 1 + 1) / 2 = n + 1 by omega]⟩
      · rintro ⟨_, j, hj, h⟩
        have hj' : j = k + 1 := by omega
        subst hj'
        rwa [show (2 * n + 1 + 1) / 2 = n + 1 by omega] at h
  · have hself : P (2 * n + 1) 1 (4 * k : ℕ) ↔ B2 (n + 1) k := by
      rw [ih]
      constructor
      · rintro ⟨_, j, hj, h⟩
        have hjk : j = k := by omega
        subst hjk
        rwa [show (2 * n + 1 + 1) / 2 = n + 1 by omega] at h
      · intro h
        exact ⟨by omega, k, rfl, by rwa [show (2 * n + 1 + 1) / 2 = n + 1 by omega]⟩
    have hn0 : P (2 * n + 1) 0 (4 * k : ℕ) ↔ B2 n k := by
      rw [show (4 * k : ℕ) = 2 * (2 * k) by omega, P_row0_even, B2_odd_even]
    cases k with
    | zero =>
      have h04 : ¬ P (2 * n + 1) 0 ((4 * 0 : ℕ) - 4 : ℤ) := P_neg (Or.inr (by omega))
      rw [ind_eq_zero.2 h04, add_zero, ind_eq_one.2 (hself.2 (B2_zero_right _)),
          ind_eq_one.2 (hn0.2 (B2_zero_right _))]
      omega
    | succ k =>
      have hc : ((4 * (k + 1) : ℕ) : ℤ) - 4 = ((4 * k : ℕ) : ℤ) := by push_cast; omega
      rw [hc]
      have hn4 : P (2 * n + 1) 0 (4 * k : ℕ) ↔ B2 n k := by
        rw [show (4 * k : ℕ) = 2 * (2 * k) by omega, P_row0_even, B2_odd_even]
      have hbad : ind (P (2 * n + 1) 1 (4 * (k + 1) : ℕ)) +
          ind (P (2 * n + 1) 0 (4 * (k + 1) : ℕ)) + ind (P (2 * n + 1) 0 (4 * k : ℕ)) ≠ 1 := by
        apply ind_three_ne_one
        rw [hself, hn0, hn4]; exact xor_rot1 (B2_succ n k)
      exact ⟨fun h => absurd h hbad, fun ⟨h, _⟩ => by omega⟩

private lemma P_row1_step_2 {t : ℕ}
    (ih : ∀ b : ℕ, P t 1 b ↔ t % 2 = 1 ∧ ∃ k : ℕ, b = 4 * k ∧ B2 ((t + 1) / 2) k) (k : ℕ) :
    ¬ P (t + 1) 1 (4 * k + 2 : ℕ) := by
  rw [P_row1_step]
  have hself : ¬ P t 1 (4 * k + 2 : ℕ) := by rw [ih]; rintro ⟨_, j, hj, _⟩; omega
  have hc2 : ((4 * k + 2 : ℕ) : ℤ) - 2 = ((4 * k : ℕ) : ℤ) := by push_cast; omega
  rw [ind_eq_zero.2 hself, zero_add, hc2]
  rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
  · have h0 : ¬ P (2 * n) 0 (4 * k + 2 : ℕ) := by
      rw [show (4 * k + 2 : ℕ) = 2 * (2 * k + 1) by omega, P_row0_even]; exact B2_two_odd _ _
    have h1p : ¬ P (2 * n) 1 (4 * k : ℕ) := by rw [ih]; omega
    have h04 : ¬ P (2 * n) 0 ((4 * k + 2 : ℕ) - 4 : ℤ) := by
      cases k with
      | zero => exact P_neg (Or.inr (by omega))
      | succ k =>
        have hc : ((4 * (k + 1) + 2 : ℕ) : ℤ) - 4 = ((2 * (2 * k + 1) : ℕ) : ℤ) := by push_cast; omega
        rw [hc, P_row0_even]; exact B2_two_odd _ _
    simp only [ind_eq_zero.2 h0, ind_eq_zero.2 h1p, ind_eq_zero.2 h04, add_zero]; omega
  · have h0 : P (2 * n + 1) 0 (4 * k + 2 : ℕ) ↔ B2 n k := by
      rw [show (4 * k + 2 : ℕ) = 2 * (2 * k + 1) by omega, P_row0_even, B2_odd_odd]
    have h1p : P (2 * n + 1) 1 (4 * k : ℕ) ↔ B2 (n + 1) k := by
      rw [ih]
      constructor
      · rintro ⟨_, j, hj, h⟩
        have hjk : j = k := by omega
        subst hjk
        rwa [show (2 * n + 1 + 1) / 2 = n + 1 by omega] at h
      · intro h
        exact ⟨by omega, k, rfl, by rwa [show (2 * n + 1 + 1) / 2 = n + 1 by omega]⟩
    cases k with
    | zero =>
      have h04 : ¬ P (2 * n + 1) 0 ((4 * 0 + 2 : ℕ) - 4 : ℤ) := P_neg (Or.inr (by omega))
      rw [ind_eq_zero.2 h04, add_zero, ind_eq_one.2 (h0.2 (B2_zero_right _)),
          ind_eq_one.2 (h1p.2 (B2_zero_right _))]; omega
    | succ k =>
      have hc4 : ((4 * (k + 1) + 2 : ℕ) : ℤ) - 4 = ((2 * (2 * k + 1) : ℕ) : ℤ) := by push_cast; omega
      rw [hc4]
      have h04 : P (2 * n + 1) 0 (2 * (2 * k + 1) : ℕ) ↔ B2 n k := by
        rw [P_row0_even, B2_odd_odd]
      apply ind_three_ne_one
      rw [h0, h1p, h04]; exact xor_rot2 (B2_succ n k)

private lemma P_row1 (t : ℕ) :
    ∀ b : ℕ, P t 1 b ↔ t % 2 = 1 ∧ ∃ k : ℕ, b = 4 * k ∧ B2 ((t + 1) / 2) k := by
  induction t with
  | zero => intro b; rw [P_zero]; omega
  | succ t ih =>
    intro b
    have hrem : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases hrem with hb0 | hb1 | hb2 | hb3
    · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k := ⟨b / 4, by omega⟩
      exact P_row1_step_0 ih k
    · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 1 := ⟨b / 4, by omega⟩
      rw [P_row1_step]
      have hself : ¬ P t 1 (4 * k + 1 : ℕ) := by rw [ih]; rintro ⟨_, j, hj, _⟩; omega
      have h0 : ¬ P t 0 (4 * k + 1 : ℕ) := by
        rw [show (4 * k + 1 : ℕ) = 2 * (2 * k) + 1 by omega]; exact P_row0_odd _ _
      have h1p : ¬ P t 1 ((4 * k + 1 : ℕ) - 2 : ℤ) := by
        cases k with
        | zero => exact P_neg (Or.inr (by omega))
        | succ k =>
          have hc : ((4 * (k + 1) + 1 : ℕ) : ℤ) - 2 = ((4 * k + 3 : ℕ) : ℤ) := by push_cast; omega
          rw [hc, ih]; rintro ⟨_, j, hj, _⟩; omega
      have h04 : ¬ P t 0 ((4 * k + 1 : ℕ) - 4 : ℤ) := by
        cases k with
        | zero => exact P_neg (Or.inr (by omega))
        | succ k =>
          have hc : ((4 * (k + 1) + 1 : ℕ) : ℤ) - 4 = ((2 * (2 * k) + 1 : ℕ) : ℤ) := by push_cast; omega
          rw [hc]; exact P_row0_odd _ _
      simp only [ind_eq_zero.2 hself, ind_eq_zero.2 h0, ind_eq_zero.2 h1p, ind_eq_zero.2 h04, add_zero]
      exact ⟨fun h => by omega, fun ⟨_, j, hj, _⟩ => by omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 2 := ⟨b / 4, by omega⟩
      exact ⟨fun h => absurd h (P_row1_step_2 ih k), fun ⟨_, j, hj, _⟩ => by omega⟩
    · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 3 := ⟨b / 4, by omega⟩
      rw [P_row1_step]
      have hself : ¬ P t 1 (4 * k + 3 : ℕ) := by rw [ih]; rintro ⟨_, j, hj, _⟩; omega
      have h0 : ¬ P t 0 (4 * k + 3 : ℕ) := by
        rw [show (4 * k + 3 : ℕ) = 2 * (2 * k + 1) + 1 by omega]; exact P_row0_odd _ _
      have h1p : ¬ P t 1 ((4 * k + 3 : ℕ) - 2 : ℤ) := by
        have hc : ((4 * k + 3 : ℕ) : ℤ) - 2 = ((4 * k + 1 : ℕ) : ℤ) := by push_cast; omega
        rw [hc, ih]; rintro ⟨_, j, hj, _⟩; omega
      have h04 : ¬ P t 0 ((4 * k + 3 : ℕ) - 4 : ℤ) := by
        cases k with
        | zero => exact P_neg (Or.inr (by omega))
        | succ k =>
          have hc : ((4 * (k + 1) + 3 : ℕ) : ℤ) - 4 = ((2 * (2 * k + 1) + 1 : ℕ) : ℤ) := by push_cast; omega
          rw [hc]; exact P_row0_odd _ _
      simp only [ind_eq_zero.2 hself, ind_eq_zero.2 h0, ind_eq_zero.2 h1p, ind_eq_zero.2 h04, add_zero]
      exact ⟨fun h => by omega, fun ⟨_, j, hj, _⟩ => by omega⟩

private lemma P_row1_4k (t k : ℕ) : P t 1 (4 * k : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) k := by
  rw [P_row1]
  exact ⟨fun ⟨ht, j, hj, h⟩ => ⟨ht, by have hjk : j = k := (by omega); rwa [← hjk]⟩,
         fun ⟨ht, h⟩ => ⟨ht, k, rfl, h⟩⟩

private lemma P_row1_not_4 (t b : ℕ) (hb : b % 4 ≠ 0) : ¬ P t 1 b := by
  rw [P_row1]; rintro ⟨_, k, rfl, _⟩; omega

/-! ### Row 2 -/

private lemma P_row2_odd (t : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (P t 2 (2 * k + 1 : ℕ) ↔ 1 ≤ t ∧ B2 (t - 1) (k - 1)) := by
  induction t with
  | zero => intro k hk; rw [P_zero]; omega
  | succ t ih =>
    intro k hk
    rw [P_succ]
    have hp_cast : ((2 * k + 1 : ℕ) : ℤ) - 3 = ((2 * (k - 1) : ℕ) : ℤ) := by push_cast; omega
    have hp_eq : P t (2 - 2) ((2 * k + 1 : ℕ) - 3 : ℤ) ↔ B2 t (k - 1) := by
      rw [show (2 : ℤ) - 2 = 0 by omega, hp_cast, P_row0_even]
    have h1 : ¬ P t (2 - 1) (2 * k + 1 : ℕ) := by
      rw [show (2 : ℤ) - 1 = 1 by omega]; exact P_row1_not_4 _ _ (by omega)
    have h3 : ¬ P t (2 - 3) ((2 * k + 1 : ℕ) - 2 : ℤ) := P_neg (Or.inl (by omega))
    have h4 : ¬ P t (2 - 1) ((2 * k + 1 : ℕ) - 4 : ℤ) := by
      rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
      · exact P_neg (Or.inr (by omega))
      · have hc : ((2 * k + 1 : ℕ) : ℤ) - 4 = ((2 * k - 3 : ℕ) : ℤ) := by push_cast; omega
        rw [show (2 : ℤ) - 1 = 1 by omega, hc]; exact P_row1_not_4 _ _ (by omega)
    have h5 : ¬ P t (2 - 4) ((2 * k + 1 : ℕ) - 4 : ℤ) := P_neg (Or.inl (by omega))
    have h6 : ¬ P t (2 - 3) ((2 * k + 1 : ℕ) - 6 : ℤ) := P_neg (Or.inl (by omega))
    have h7 : ¬ P t (2 - 4) ((2 * k + 1 : ℕ) - 6 : ℤ) := P_neg (Or.inl (by omega))
    simp only [hp_eq, scnt, ind_eq_zero.2 h1, ind_eq_zero.2 h3, ind_eq_zero.2 h4,
      ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7, add_zero, zero_add]
    have hgoal : (1 ≤ t + 1 ∧ B2 (t + 1 - 1) (k - 1)) ↔ B2 t (k - 1) := by simp
    rw [hgoal]
    refine ⟨?_, fun h => Or.inl h⟩
    rintro (h | ⟨hnp, hsum⟩)
    · exact h
    · exfalso
      rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
      · exact hnp (B2_zero_right _)
      · cases t with
        | zero =>
          have hself : ¬ P 0 2 (2 * k + 1 : ℕ) := by rw [P_zero]; omega
          have hprev : ¬ P 0 2 ((2 * k + 1 : ℕ) - 2 : ℤ) := by rw [P_zero]; omega
          rw [ind_eq_zero.2 hself, ind_eq_zero.2 hprev] at hsum; omega
        | succ t =>
          have hprev_cast : ((2 * k + 1 : ℕ) : ℤ) - 2 = ((2 * (k - 1) + 1 : ℕ) : ℤ) := by push_cast; omega
          rw [hprev_cast] at hsum
          have ha : P (t + 1) 2 (2 * k + 1 : ℕ) ↔ B2 t (k - 1) := by
            rw [ih k hk]; simp
          have hb : P (t + 1) 2 (2 * (k - 1) + 1 : ℕ) ↔ B2 t (k - 2) := by
            rw [ih (k - 1) (by omega), show k - 1 - 1 = k - 2 by omega]; simp
          have hpas := B2_succ t (k - 2)
          rw [show k - 2 + 1 = k - 1 by omega] at hpas
          have heq : P (t + 1) 2 (2 * k + 1 : ℕ) ↔ P (t + 1) 2 (2 * (k - 1) + 1 : ℕ) := by
            rw [ha, hb]; exact iff_of_not_xor hpas hnp
          exact ind_add_ne_one_of_iff heq hsum

private lemma P_row2_step_even (t b : ℕ) (hb : b % 2 = 0) :
    P (t + 1) 2 (b : ℕ) ↔
      ind (P t 2 (b : ℕ)) + ind (P t 1 (b : ℕ)) + ind (P t 2 ((b : ℤ) - 2)) +
      ind (P t 1 ((b : ℤ) - 4)) = 1 := by
  rw [P_succ]
  have hp : ¬ P t (2 - 2) ((b : ℤ) - 3) := by
    rw [show (2 : ℤ) - 2 = 0 by omega]
    rcases (show b < 3 ∨ 3 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 3 = ((2 * ((b - 3) / 2) + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hc]; exact P_row0_odd _ _
  have h3 : ¬ P t (2 - 3) ((b : ℤ) - 2) := P_neg (Or.inl (by omega))
  have h5 : ¬ P t (2 - 4) ((b : ℤ) - 4) := P_neg (Or.inl (by omega))
  have h6 : ¬ P t (2 - 3) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
  have h7 : ¬ P t (2 - 4) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
  simp only [hp, false_or, not_false_eq_true, true_and, scnt,
    ind_eq_zero.2 h3, ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7,
    add_zero, show (2 : ℤ) - 1 = 1 by omega]
  constructor <;> intro h <;> omega

private lemma P_row2_step_8k {t : ℕ}
    (ih0 : ∀ k : ℕ, P t 2 (8 * k : ℕ) ↔ (t % 4 = 2 ∨ t % 4 = 3) ∧ B2 (t / 4 + 1) k)
    (ih6 : ∀ k : ℕ, ¬ P t 2 (8 * k + 6 : ℕ)) (k : ℕ) :
    P (t + 1) 2 (8 * k : ℕ) ↔ ((t + 1) % 4 = 2 ∨ (t + 1) % 4 = 3) ∧ B2 ((t + 1) / 4 + 1) k := by
  cases k with
  | zero =>
    change P (t + 1) ((2 : ℕ) : ℤ) 0 ↔ ((t + 1) % 4 = 2 ∨ (t + 1) % 4 = 3) ∧ B2 ((t + 1) / 4 + 1) 0
    rw [P_col0, B2_two]
    exact ⟨fun h => ⟨h, B2_zero_right _⟩, fun ⟨h, _⟩ => h⟩
  | succ k =>
    rw [P_row2_step_even t (8 * (k + 1)) (by omega)]
    have hc2 : ((8 * (k + 1) : ℕ) : ℤ) - 2 = ((8 * k + 6 : ℕ) : ℤ) := by push_cast; omega
    have hc4 : ((8 * (k + 1) : ℕ) : ℤ) - 4 = ((4 * (2 * k + 1) : ℕ) : ℤ) := by push_cast; omega
    rw [hc2, hc4, ind_eq_zero.2 (ih6 k), add_zero]
    have h10 : P t 1 (8 * (k + 1) : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) (2 * (k + 1)) := by
      rw [show (8 * (k + 1) : ℕ) = 4 * (2 * (k + 1)) by omega, P_row1_4k]
    have h14 : P t 1 (4 * (2 * k + 1) : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) (2 * k + 1) :=
      P_row1_4k t (2 * k + 1)
    have hself := ih0 (k + 1)
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · have hs : ¬ P t 2 (8 * (k + 1) : ℕ) := by rw [hself]; omega
      have ha : ¬ P t 1 (8 * (k + 1) : ℕ) := by rw [h10]; omega
      have hb : ¬ P t 1 (4 * (2 * k + 1) : ℕ) := by rw [h14]; omega
      simp only [ind_eq_zero.2 hs, ind_eq_zero.2 ha, ind_eq_zero.2 hb, add_zero]; omega
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
      have hs : ¬ P (4 * r + 1) 2 (8 * (k + 1) : ℕ) := by rw [hself]; omega
      rw [ind_eq_zero.2 hs, zero_add]
      have ha : P (4 * r + 1) 1 (8 * (k + 1) : ℕ) ↔ B2 r (k + 1) := by
        rw [h10, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_even]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
      have hb : P (4 * r + 1) 1 (4 * (2 * k + 1) : ℕ) ↔ B2 r k := by
        rw [h14, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_odd]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
      rw [ind_add_eq_one_iff, ha, hb]
      rw [iff_not_symm (B2_succ r k), show (4 * r + 1 + 1) / 4 + 1 = r + 1 by omega]
      exact ⟨fun h => ⟨Or.inl (by omega), h⟩, fun ⟨_, h⟩ => h⟩
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
      have ha : ¬ P (4 * r + 2) 1 (8 * (k + 1) : ℕ) := by rw [h10]; omega
      have hb : ¬ P (4 * r + 2) 1 (4 * (2 * k + 1) : ℕ) := by rw [h14]; omega
      rw [ind_eq_zero.2 ha, ind_eq_zero.2 hb, add_zero, add_zero, ind_eq_one, hself]
      rw [show (4 * r + 2) / 4 + 1 = r + 1 by omega, show (4 * r + 2 + 1) / 4 + 1 = r + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => ⟨Or.inr (by omega), h⟩, fun ⟨_, h⟩ => ⟨Or.inl (by omega), h⟩⟩
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
      have hs : P (4 * r + 3) 2 (8 * (k + 1) : ℕ) ↔ B2 (r + 1) (k + 1) := by
        rw [hself, show (4 * r + 3) / 4 + 1 = r + 1 by omega]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Or.inr (by omega), h⟩⟩
      have ha : P (4 * r + 3) 1 (8 * (k + 1) : ℕ) ↔ B2 (r + 1) (k + 1) := by
        rw [h10, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega, B2_two_even]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
      have hb : ¬ P (4 * r + 3) 1 (4 * (2 * k + 1) : ℕ) := by
        rw [h14, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega]
        rintro ⟨_, h⟩; exact B2_two_odd _ _ h
      rw [ind_eq_zero.2 hb, add_zero]
      exact ⟨fun h => absurd h (ind_add_ne_one_of_iff (hs.trans ha.symm)), fun ⟨h, _⟩ => by omega⟩

private lemma P_row2_step_8k2 {t : ℕ}
    (ih0 : ∀ k : ℕ, P t 2 (8 * k : ℕ) ↔ (t % 4 = 2 ∨ t % 4 = 3) ∧ B2 (t / 4 + 1) k)
    (ih2 : ∀ k : ℕ, P t 2 (8 * k + 2 : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k) (k : ℕ) :
    P (t + 1) 2 (8 * k + 2 : ℕ) ↔ (t + 1) % 4 = 3 ∧ B2 ((t + 1 + 1) / 4) k := by
  rw [P_row2_step_even t (8 * k + 2) (by omega)]
  have h10 : ¬ P t 1 (8 * k + 2 : ℕ) := P_row1_not_4 _ _ (by omega)
  have h14 : ¬ P t 1 ((8 * k + 2 : ℕ) - 4 : ℤ) := by
    cases k with
    | zero => exact P_neg (Or.inr (by omega))
    | succ k =>
      have hc : ((8 * (k + 1) + 2 : ℕ) : ℤ) - 4 = ((8 * k + 6 : ℕ) : ℤ) := by push_cast; omega
      rw [hc]; exact P_row1_not_4 _ _ (by omega)
  have hc2 : ((8 * k + 2 : ℕ) : ℤ) - 2 = ((8 * k : ℕ) : ℤ) := by push_cast; omega
  rw [hc2, ind_eq_zero.2 h10, ind_eq_zero.2 h14, add_zero, add_zero]
  have h20 := ih0 k
  have hself := ih2 k
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have ha : ¬ P t 2 (8 * k + 2 : ℕ) := by rw [hself]; omega
    have hb : ¬ P t 2 (8 * k : ℕ) := by rw [h20]; omega
    simp only [ind_eq_zero.2 ha, ind_eq_zero.2 hb, add_zero]; omega
  · have ha : ¬ P t 2 (8 * k + 2 : ℕ) := by rw [hself]; omega
    have hb : ¬ P t 2 (8 * k : ℕ) := by rw [h20]; omega
    simp only [ind_eq_zero.2 ha, ind_eq_zero.2 hb, add_zero]; omega
  · have ha : ¬ P t 2 (8 * k + 2 : ℕ) := by rw [hself]; omega
    rw [ind_eq_zero.2 ha, zero_add, ind_eq_one, h20]
    rw [show (t + 1 + 1) / 4 = t / 4 + 1 by omega]
    exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨Or.inl hm, h⟩⟩
  · have heq : P t 2 (8 * k + 2 : ℕ) ↔ P t 2 (8 * k : ℕ) := by
      rw [hself, h20, show (t + 1) / 4 = t / 4 + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => ⟨Or.inr hm, h⟩, fun ⟨_, h⟩ => ⟨hm, h⟩⟩
    exact ⟨fun h => absurd h (ind_add_ne_one_of_iff heq), fun ⟨h, _⟩ => by omega⟩

private lemma P_row2_step_8k4 {t : ℕ}
    (ih2 : ∀ k : ℕ, P t 2 (8 * k + 2 : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k)
    (ih4 : ∀ k : ℕ, ¬ P t 2 (8 * k + 4 : ℕ)) (k : ℕ) :
    ¬ P (t + 1) 2 (8 * k + 4 : ℕ) := by
  rw [P_row2_step_even t (8 * k + 4) (by omega)]
  have hc2 : ((8 * k + 4 : ℕ) : ℤ) - 2 = ((8 * k + 2 : ℕ) : ℤ) := by push_cast; omega
  have hc4 : ((8 * k + 4 : ℕ) : ℤ) - 4 = ((8 * k : ℕ) : ℤ) := by push_cast; omega
  rw [hc2, hc4, ind_eq_zero.2 (ih4 k), zero_add]
  have h10 : P t 1 (8 * k + 4 : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) (2 * k + 1) := by
    rw [show (8 * k + 4 : ℕ) = 4 * (2 * k + 1) by omega, P_row1_4k]
  have h14 : P t 1 (8 * k : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) (2 * k) := by
    rw [show (8 * k : ℕ) = 4 * (2 * k) by omega, P_row1_4k]
  have h22 := ih2 k
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · have ha : ¬ P t 1 (8 * k + 4 : ℕ) := by rw [h10]; omega
    have hb : ¬ P t 2 (8 * k + 2 : ℕ) := by rw [h22]; omega
    have hc : ¬ P t 1 (8 * k : ℕ) := by rw [h14]; omega
    simp only [ind_eq_zero.2 ha, ind_eq_zero.2 hb, ind_eq_zero.2 hc, add_zero]; omega
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
    have hb : ¬ P (4 * r + 1) 2 (8 * k + 2 : ℕ) := by rw [h22]; omega
    rw [ind_eq_zero.2 hb, add_zero]
    have ha : P (4 * r + 1) 1 (8 * k + 4 : ℕ) ↔ B2 r k := by
      rw [h10, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_odd]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have hc : P (4 * r + 1) 1 (8 * k : ℕ) ↔ B2 r k := by
      rw [h14, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_even]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    exact ind_add_ne_one_of_iff (ha.trans hc.symm)
  · have ha : ¬ P t 1 (8 * k + 4 : ℕ) := by rw [h10]; omega
    have hb : ¬ P t 2 (8 * k + 2 : ℕ) := by rw [h22]; omega
    have hc : ¬ P t 1 (8 * k : ℕ) := by rw [h14]; omega
    simp only [ind_eq_zero.2 ha, ind_eq_zero.2 hb, ind_eq_zero.2 hc, add_zero]; omega
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
    have ha : ¬ P (4 * r + 3) 1 (8 * k + 4 : ℕ) := by
      rw [h10, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega]
      rintro ⟨_, h⟩; exact B2_two_odd _ _ h
    rw [ind_eq_zero.2 ha, zero_add]
    have hb : P (4 * r + 3) 2 (8 * k + 2 : ℕ) ↔ B2 (r + 1) k := by
      rw [h22, show (4 * r + 3 + 1) / 4 = r + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have hc : P (4 * r + 3) 1 (8 * k : ℕ) ↔ B2 (r + 1) k := by
      rw [h14, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega, B2_two_even]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    exact ind_add_ne_one_of_iff (hb.trans hc.symm)

private lemma P_row2_even (t : ℕ) :
    (∀ k : ℕ, P t 2 (8 * k : ℕ) ↔ (t % 4 = 2 ∨ t % 4 = 3) ∧ B2 (t / 4 + 1) k) ∧
    (∀ k : ℕ, P t 2 (8 * k + 2 : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k) ∧
    (∀ k : ℕ, ¬ P t 2 (8 * k + 4 : ℕ)) ∧
    (∀ k : ℕ, ¬ P t 2 (8 * k + 6 : ℕ)) := by
  induction t with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rw [P_zero]; omega
    · rw [P_zero]; omega
    · rw [P_zero]; omega
    · rw [P_zero]; omega
  | succ t ih =>
    obtain ⟨ih0, ih2, ih4, ih6⟩ := ih
    refine ⟨P_row2_step_8k ih0 ih6, P_row2_step_8k2 ih0 ih2, P_row2_step_8k4 ih2 ih4, fun k => ?_⟩
    rw [P_row2_step_even t (8 * k + 6) (by omega)]
    have hc2 : ((8 * k + 6 : ℕ) : ℤ) - 2 = ((8 * k + 4 : ℕ) : ℤ) := by push_cast; omega
    have hc4 : ((8 * k + 6 : ℕ) : ℤ) - 4 = ((8 * k + 2 : ℕ) : ℤ) := by push_cast; omega
    rw [hc2, hc4, ind_eq_zero.2 (ih6 k), ind_eq_zero.2 (ih4 k),
        ind_eq_zero.2 (P_row1_not_4 t (8 * k + 6) (by omega)),
        ind_eq_zero.2 (P_row1_not_4 t (8 * k + 2) (by omega))]
    omega

private lemma P_row2_8k (t k : ℕ) :
    P t 2 (8 * k : ℕ) ↔ (t % 4 = 2 ∨ t % 4 = 3) ∧ B2 (t / 4 + 1) k := (P_row2_even t).1 k

private lemma P_row2_8k2 (t k : ℕ) :
    P t 2 (8 * k + 2 : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k := (P_row2_even t).2.1 k

private lemma P_row2_8k4 (t k : ℕ) : ¬ P t 2 (8 * k + 4 : ℕ) := (P_row2_even t).2.2.1 k
private lemma P_row2_8k6 (t k : ℕ) : ¬ P t 2 (8 * k + 6 : ℕ) := (P_row2_even t).2.2.2 k

/-! ### Row 3 -/

private lemma P_row3_step_odd (t b : ℕ) (hb : b % 2 = 1) :
    P (t + 1) 3 (b : ℕ) ↔
      P t 1 ((b : ℤ) - 3) ∨
      (¬ P t 1 ((b : ℤ) - 3) ∧
        ind (P t 3 (b : ℕ)) + ind (P t 2 (b : ℕ)) + ind (P t 3 ((b : ℤ) - 2)) +
        ind (P t 2 ((b : ℤ) - 4)) = 1) := by
  rw [P_succ]
  have h3 : ¬ P t (3 - 3) ((b : ℤ) - 2) := by
    rw [show (3 : ℤ) - 3 = 0 by omega]
    rcases (show b < 2 ∨ 2 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 2 = ((2 * ((b - 2) / 2) + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hc]; exact P_row0_odd _ _
  have h5 : ¬ P t (3 - 4) ((b : ℤ) - 4) := P_neg (Or.inl (by omega))
  have h6 : ¬ P t (3 - 3) ((b : ℤ) - 6) := by
    rw [show (3 : ℤ) - 3 = 0 by omega]
    rcases (show b < 6 ∨ 6 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 6 = ((2 * ((b - 6) / 2) + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hc]; exact P_row0_odd _ _
  have h7 : ¬ P t (3 - 4) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
  simp only [show (3 : ℤ) - 2 = 1 by omega, show (3 : ℤ) - 1 = 2 by omega, scnt,
    ind_eq_zero.2 h3, ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7, add_zero]
  constructor <;> rintro (h | ⟨h1, h2⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega⟩

private lemma P_row3_step_4k3 {t : ℕ}
    (ih3 : ∀ k : ℕ, P t 3 (4 * k + 3 : ℕ) ↔ 1 ≤ t ∧ t % 2 = 0 ∧ B2 (t / 2) k)
    (ih1 : ∀ k : ℕ, ¬ P t 3 (4 * k + 1 : ℕ)) (k : ℕ) :
    P (t + 1) 3 (4 * k + 3 : ℕ) ↔ 1 ≤ t + 1 ∧ (t + 1) % 2 = 0 ∧ B2 ((t + 1) / 2) k := by
  rw [P_row3_step_odd t (4 * k + 3) (by omega)]
  have hpc : ((4 * k + 3 : ℕ) : ℤ) - 3 = ((4 * k : ℕ) : ℤ) := by push_cast; omega
  have hc2 : ((4 * k + 3 : ℕ) : ℤ) - 2 = ((4 * k + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [hpc, hc2, P_row1_4k, ind_eq_zero.2 (ih1 k), add_zero]
  have hgoal : (1 ≤ t + 1 ∧ (t + 1) % 2 = 0 ∧ B2 ((t + 1) / 2) k) ↔
      (t % 2 = 1 ∧ B2 ((t + 1) / 2) k) :=
    ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega, h2⟩⟩
  rw [hgoal]
  refine ⟨?_, fun h => Or.inl h⟩
  rintro (h | ⟨hnp, hsum⟩)
  · exact h
  · exfalso
    cases t with
    | zero =>
      have h0 : ¬ P 0 3 (4 * k + 3 : ℕ) := by rw [P_zero]; omega
      have h1 : ¬ P 0 2 (4 * k + 3 : ℕ) := by rw [P_zero]; omega
      have h2 : ¬ P 0 2 ((4 * k + 3 : ℕ) - 4 : ℤ) := by rw [P_zero]; omega
      rw [ind_eq_zero.2 h0, ind_eq_zero.2 h1, ind_eq_zero.2 h2] at hsum; omega
    | succ t =>
      rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
      · have hnb : ¬ B2 (n + 1) k := by
          intro hb; exact hnp ⟨by omega, by rwa [show (2 * n + 1 + 1) / 2 = n + 1 by omega]⟩
        have hs : ¬ P (2 * n + 1) 3 (4 * k + 3 : ℕ) := by rw [ih3]; omega
        rw [ind_eq_zero.2 hs, zero_add] at hsum
        cases k with
        | zero => exact hnb (B2_zero_right _)
        | succ k =>
          have hc4 : ((4 * (k + 1) + 3 : ℕ) : ℤ) - 4 = ((2 * (2 * k + 1) + 1 : ℕ) : ℤ) := by push_cast; omega
          rw [hc4] at hsum
          have ha : P (2 * n + 1) 2 (4 * (k + 1) + 3 : ℕ) ↔ B2 n (k + 1) := by
            rw [show (4 * (k + 1) + 3 : ℕ) = 2 * (2 * k + 3) + 1 by omega, P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 1 - 1 = 2 * n by omega, show 2 * k + 3 - 1 = 2 * (k + 1) by omega, B2_two_even]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          have hb : P (2 * n + 1) 2 (2 * (2 * k + 1) + 1 : ℕ) ↔ B2 n k := by
            rw [P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 1 - 1 = 2 * n by omega, show 2 * k + 1 - 1 = 2 * k by omega, B2_two_even]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          have heq : P (2 * n + 1) 2 (4 * (k + 1) + 3 : ℕ) ↔
              P (2 * n + 1) 2 (2 * (2 * k + 1) + 1 : ℕ) := by rw [ha, hb]; exact iff_of_not_xor (B2_succ n k) hnb
          exact ind_add_ne_one_of_iff heq hsum
      · have hs : P (2 * n + 2) 3 (4 * k + 3 : ℕ) ↔ B2 (n + 1) k := by
          rw [ih3, show (2 * n + 2) / 2 = n + 1 by omega]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by omega, by omega, h⟩⟩
        cases k with
        | zero =>
          have ha : P (2 * n + 2) 2 (4 * 0 + 3 : ℕ) ↔ B2 n 0 := by
            rw [show (4 * 0 + 3 : ℕ) = 2 * 1 + 1 by omega, P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show (1 : ℕ) - 1 = 2 * 0 by omega, B2_odd_even]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          have hc4 : ¬ P (2 * n + 2) 2 ((4 * 0 + 3 : ℕ) - 4 : ℤ) := P_neg (Or.inr (by omega))
          rw [ind_eq_zero.2 hc4, add_zero, ind_eq_one.2 (hs.2 (B2_zero_right _)),
              ind_eq_one.2 (ha.2 (B2_zero_right _))] at hsum; omega
        | succ k =>
          have hc4 : ((4 * (k + 1) + 3 : ℕ) : ℤ) - 4 = ((2 * (2 * k + 1) + 1 : ℕ) : ℤ) := by push_cast; omega
          rw [hc4] at hsum
          have ha : P (2 * n + 2) 2 (4 * (k + 1) + 3 : ℕ) ↔ B2 n (k + 1) := by
            rw [show (4 * (k + 1) + 3 : ℕ) = 2 * (2 * k + 3) + 1 by omega, P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * k + 3 - 1 = 2 * (k + 1) by omega, B2_odd_even]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          have hb : P (2 * n + 2) 2 (2 * (2 * k + 1) + 1 : ℕ) ↔ B2 n k := by
            rw [P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega, B2_odd_even]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          have hbad : ind (P (2 * n + 2) 3 (4 * (k + 1) + 3 : ℕ)) +
              ind (P (2 * n + 2) 2 (4 * (k + 1) + 3 : ℕ)) +
              ind (P (2 * n + 2) 2 (2 * (2 * k + 1) + 1 : ℕ)) ≠ 1 := by
            apply ind_three_ne_one
            rw [hs, ha, hb]; exact xor_rot1 (B2_succ n k)
          exact hbad hsum

private lemma P_row3_step_4k1 {t : ℕ}
    (ih3 : ∀ k : ℕ, P t 3 (4 * k + 3 : ℕ) ↔ 1 ≤ t ∧ t % 2 = 0 ∧ B2 (t / 2) k)
    (ih1 : ∀ k : ℕ, ¬ P t 3 (4 * k + 1 : ℕ)) (k : ℕ) :
    ¬ P (t + 1) 3 (4 * k + 1 : ℕ) := by
  cases k with
  | zero => exact P_col1 (t + 1) 3
  | succ k =>
    rw [P_row3_step_odd t (4 * (k + 1) + 1) (by omega)]
    have hpc : ((4 * (k + 1) + 1 : ℕ) : ℤ) - 3 = ((4 * k + 2 : ℕ) : ℤ) := by push_cast; omega
    have hc2 : ((4 * (k + 1) + 1 : ℕ) : ℤ) - 2 = ((4 * k + 3 : ℕ) : ℤ) := by push_cast; omega
    have hc4 : ((4 * (k + 1) + 1 : ℕ) : ℤ) - 4 = ((4 * k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hpc, hc2, hc4]
    have hp : ¬ P t 1 (4 * k + 2 : ℕ) := P_row1_not_4 _ _ (by omega)
    simp only [hp, false_or, not_false_eq_true, true_and, ind_eq_zero.2 (ih1 (k + 1)), zero_add]
    cases t with
    | zero =>
      have ha : ¬ P 0 2 (4 * (k + 1) + 1 : ℕ) := by rw [P_zero]; omega
      have hb : ¬ P 0 3 (4 * k + 3 : ℕ) := by rw [P_zero]; omega
      have hc : ¬ P 0 2 (4 * k + 1 : ℕ) := by rw [P_zero]; omega
      simp only [ind_eq_zero.2 ha, ind_eq_zero.2 hb, ind_eq_zero.2 hc, add_zero]; omega
    | succ t =>
      rcases Nat.even_or_odd' t with ⟨n, rfl | rfl⟩
      · have ha : ¬ P (2 * n + 1) 2 (4 * (k + 1) + 1 : ℕ) := by
          rw [show (4 * (k + 1) + 1 : ℕ) = 2 * (2 * k + 2) + 1 by omega, P_row2_odd _ _ (by omega)]
          rintro ⟨_, h⟩
          exact B2_two_odd n k (by simpa [show 2 * k + 2 - 1 = 2 * k + 1 by omega] using h)
        have hb : ¬ P (2 * n + 1) 3 (4 * k + 3 : ℕ) := by rw [ih3]; omega
        have hc : ¬ P (2 * n + 1) 2 (4 * k + 1 : ℕ) := by
          cases k with
          | zero => exact P_col1 _ _
          | succ k =>
            rw [show (4 * (k + 1) + 1 : ℕ) = 2 * (2 * k + 2) + 1 by omega, P_row2_odd _ _ (by omega)]
            rintro ⟨_, h⟩
            exact B2_two_odd n k (by simpa [show 2 * k + 2 - 1 = 2 * k + 1 by omega] using h)
        simp only [ind_eq_zero.2 ha, ind_eq_zero.2 hb, ind_eq_zero.2 hc, add_zero]; omega
      · have hb : P (2 * n + 2) 3 (4 * k + 3 : ℕ) ↔ B2 (n + 1) k := by
          rw [ih3, show (2 * n + 2) / 2 = n + 1 by omega]
          exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by omega, by omega, h⟩⟩
        cases k with
        | zero =>
          have ha : P (2 * n + 2) 2 (4 * (0 + 1) + 1 : ℕ) ↔ B2 n 0 := by
            rw [show (4 * (0 + 1) + 1 : ℕ) = 2 * 2 + 1 by omega, P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show (2 : ℕ) - 1 = 2 * 0 + 1 by omega, B2_odd_odd]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          have hc : ¬ P (2 * n + 2) 2 (4 * 0 + 1 : ℕ) := P_col1 _ _
          rw [ind_eq_zero.2 hc, add_zero, ind_eq_one.2 (ha.2 (B2_zero_right _)),
              ind_eq_one.2 (hb.2 (B2_zero_right _))]
          omega
        | succ k =>
          have hc : P (2 * n + 2) 2 (4 * (k + 1) + 1 : ℕ) ↔ B2 n k := by
            rw [show (4 * (k + 1) + 1 : ℕ) = 2 * (2 * k + 2) + 1 by omega, P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega, B2_odd_odd]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          have ha : P (2 * n + 2) 2 (4 * (k + 1 + 1) + 1 : ℕ) ↔ B2 n (k + 1) := by
            rw [show (4 * (k + 1 + 1) + 1 : ℕ) = 2 * (2 * k + 4) + 1 by omega, P_row2_odd _ _ (by omega)]
            rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * k + 4 - 1 = 2 * (k + 1) + 1 by omega, B2_odd_odd]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
          apply ind_three_ne_one
          rw [ha, hb, hc]; exact xor_rot2 (B2_succ n k)

private lemma P_row3_odd (t : ℕ) :
    (∀ k : ℕ, P t 3 (4 * k + 3 : ℕ) ↔ 1 ≤ t ∧ t % 2 = 0 ∧ B2 (t / 2) k) ∧
    (∀ k : ℕ, ¬ P t 3 (4 * k + 1 : ℕ)) := by
  induction t with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [P_zero]; omega
    · rw [P_zero]; omega
  | succ t ih =>
    exact ⟨P_row3_step_4k3 ih.1 ih.2, P_row3_step_4k1 ih.1 ih.2⟩

private lemma P_row3_4k3 (t k : ℕ) :
    P t 3 (4 * k + 3 : ℕ) ↔ 1 ≤ t ∧ t % 2 = 0 ∧ B2 (t / 2) k := (P_row3_odd t).1 k

private lemma P_row3_4k1 (t k : ℕ) : ¬ P t 3 (4 * k + 1 : ℕ) := (P_row3_odd t).2 k

private lemma P_row3_step_even (t b : ℕ) (hb : b % 2 = 0) :
    P (t + 1) 3 (b : ℕ) ↔
      ind (P t 3 (b : ℕ)) + ind (P t 2 (b : ℕ)) + ind (P t 3 ((b : ℤ) - 2)) +
      ind (P t 0 ((b : ℤ) - 2)) + ind (P t 2 ((b : ℤ) - 4)) + ind (P t 0 ((b : ℤ) - 6)) = 1 := by
  rw [P_succ]
  have hp : ¬ P t (3 - 2) ((b : ℤ) - 3) := by
    rw [show (3 : ℤ) - 2 = 1 by omega]
    rcases (show b < 3 ∨ 3 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 3 = ((b - 3 : ℕ) : ℤ) := by omega
      rw [hc]; exact P_row1_not_4 _ _ (by omega)
  have h5 : ¬ P t (3 - 4) ((b : ℤ) - 4) := P_neg (Or.inl (by omega))
  have h7 : ¬ P t (3 - 4) ((b : ℤ) - 6) := P_neg (Or.inl (by omega))
  simp only [hp, false_or, not_false_eq_true, true_and, scnt,
    ind_eq_zero.2 h5, ind_eq_zero.2 h7, add_zero,
    show (3 : ℤ) - 1 = 2 by omega, show (3 : ℤ) - 3 = 0 by omega]
  constructor <;> intro h <;> omega

private lemma P_row3_step_8k2 {t : ℕ}
    (ih2 : ∀ j : ℕ, P t 3 (4 * j + 2 : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) j)
    (ih0 : ∀ j : ℕ, P t 3 (4 * j : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) (j / 2)) (k : ℕ) :
    P (t + 1) 3 (4 * (2 * k) + 2 : ℕ) ↔ (t + 1) % 2 = 1 ∧ B2 ((t + 1 + 1) / 2) (2 * k) := by
  rw [P_row3_step_even t (4 * (2 * k) + 2) (by omega)]
  have hc2 : ((4 * (2 * k) + 2 : ℕ) : ℤ) - 2 = ((4 * (2 * k) : ℕ) : ℤ) := by push_cast; omega
  rw [hc2]
  have h2b : P t 2 (4 * (2 * k) + 2 : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k := by
    rw [show 4 * (2 * k) + 2 = 8 * k + 2 by omega, P_row2_8k2]
  have h30 : P t 3 (4 * (2 * k) : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k := by
    rw [ih0 (2 * k), show 2 * k / 2 = k by omega]
  have h24 : ¬ P t 2 ((4 * (2 * k) + 2 : ℕ) - 4 : ℤ) := by
    cases k with
    | zero => exact P_neg (Or.inr (by omega))
    | succ k =>
      have hc : ((4 * (2 * (k + 1)) + 2 : ℕ) : ℤ) - 4 = ((8 * k + 6 : ℕ) : ℤ) := by push_cast; omega
      rw [hc]; exact P_row2_8k6 _ _
  rw [ind_eq_zero.2 h24, add_zero]
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
    have hs : ¬ P (4 * r) 3 (4 * (2 * k) + 2 : ℕ) := by rw [ih2]; omega
    have h2f : ¬ P (4 * r) 2 (4 * (2 * k) + 2 : ℕ) := by rw [h2b]; omega
    have h3f : ¬ P (4 * r) 3 (4 * (2 * k) : ℕ) := by rw [h30]; omega
    simp only [ind_eq_zero.2 hs, ind_eq_zero.2 h2f, ind_eq_zero.2 h3f, zero_add]
    have h02 : P (4 * r) 0 (4 * (2 * k) : ℕ) ↔ B2 (2 * r) (2 * k) := by
      rw [show 4 * (2 * k) = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r = 2 * (2 * r) by omega, B2_two_even]
    cases k with
    | zero =>
      have h06 : ¬ P (4 * r) 0 ((4 * (2 * 0) + 2 : ℕ) - 6 : ℤ) := P_neg (Or.inr (by omega))
      rw [ind_eq_zero.2 h06, add_zero, ind_eq_one, h02]
      exact ⟨fun _ => ⟨by omega, B2_zero_right _⟩, fun _ => B2_zero_right _⟩
    | succ k =>
      have hc6 : ((4 * (2 * (k + 1)) + 2 : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1)) : ℕ) : ℤ) := by
        push_cast; omega
      rw [hc6]
      have h06 : P (4 * r) 0 (2 * (2 * (2 * k + 1)) : ℕ) ↔ B2 (2 * r) (2 * k + 1) := by
        rw [P_row0_even, show 4 * r = 2 * (2 * r) by omega, B2_two_even]
      rw [ind_add_eq_one_iff, h02, h06]
      have hpas := B2_succ (2 * r) (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hpas
      rw [iff_not_symm hpas, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega]
      exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
    have h2f : ¬ P (4 * r + 1) 2 (4 * (2 * k) + 2 : ℕ) := by rw [h2b]; omega
    have h3f : ¬ P (4 * r + 1) 3 (4 * (2 * k) : ℕ) := by rw [h30]; omega
    have h06 : ¬ P (4 * r + 1) 0 ((4 * (2 * k) + 2 : ℕ) - 6 : ℤ) := by
      cases k with
      | zero => exact P_neg (Or.inr (by omega))
      | succ k =>
        have hc6 : ((4 * (2 * (k + 1)) + 2 : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1)) : ℕ) : ℤ) := by
          push_cast; omega
        rw [hc6, P_row0_even, show 4 * r + 1 = 2 * (2 * r) + 1 by omega, B2_odd_even]
        exact B2_two_odd _ _
    simp only [ind_eq_zero.2 h2f, ind_eq_zero.2 h3f, ind_eq_zero.2 h06, add_zero]
    have hs : P (4 * r + 1) 3 (4 * (2 * k) + 2 : ℕ) ↔ B2 r k := by
      rw [ih2, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_even]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have h02 : P (4 * r + 1) 0 (4 * (2 * k) : ℕ) ↔ B2 r k := by
      rw [show 4 * (2 * k) = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r + 1 = 2 * (2 * r) + 1 by omega, B2_odd_even, B2_two_even]
    exact ⟨fun h => absurd h (ind_add_ne_one_of_iff (hs.trans h02.symm)), fun ⟨h, _⟩ => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
    have hs : ¬ P (4 * r + 2) 3 (4 * (2 * k) + 2 : ℕ) := by rw [ih2]; omega
    have h2f : ¬ P (4 * r + 2) 2 (4 * (2 * k) + 2 : ℕ) := by rw [h2b]; omega
    have h3f : ¬ P (4 * r + 2) 3 (4 * (2 * k) : ℕ) := by rw [h30]; omega
    simp only [ind_eq_zero.2 hs, ind_eq_zero.2 h2f, ind_eq_zero.2 h3f, zero_add]
    have h02 : P (4 * r + 2) 0 (4 * (2 * k) : ℕ) ↔ B2 (2 * r + 1) (2 * k) := by
      rw [show 4 * (2 * k) = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r + 2 = 2 * (2 * r + 1) by omega, B2_two_even]
    cases k with
    | zero =>
      have h06 : ¬ P (4 * r + 2) 0 ((4 * (2 * 0) + 2 : ℕ) - 6 : ℤ) := P_neg (Or.inr (by omega))
      rw [ind_eq_zero.2 h06, add_zero, ind_eq_one, h02]
      exact ⟨fun _ => ⟨by omega, B2_zero_right _⟩, fun _ => B2_zero_right _⟩
    | succ k =>
      have hc6 : ((4 * (2 * (k + 1)) + 2 : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1)) : ℕ) : ℤ) := by
        push_cast; omega
      rw [hc6]
      have h06 : P (4 * r + 2) 0 (2 * (2 * (2 * k + 1)) : ℕ) ↔ B2 (2 * r + 1) (2 * k + 1) := by
        rw [P_row0_even, show 4 * r + 2 = 2 * (2 * r + 1) by omega, B2_two_even]
      rw [ind_add_eq_one_iff, h02, h06]
      have hpas := B2_succ (2 * r + 1) (2 * k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hpas
      rw [iff_not_symm hpas, show (4 * r + 2 + 1 + 1) / 2 = 2 * r + 2 by omega]
      exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
    have hs : P (4 * r + 3) 3 (4 * (2 * k) + 2 : ℕ) ↔ B2 (r + 1) k := by
      rw [ih2, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega, B2_two_even]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have h2t : P (4 * r + 3) 2 (4 * (2 * k) + 2 : ℕ) ↔ B2 (r + 1) k := by
      rw [h2b, show (4 * r + 3 + 1) / 4 = r + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have h3t : P (4 * r + 3) 3 (4 * (2 * k) : ℕ) ↔ B2 (r + 1) k := by
      rw [h30, show (4 * r + 3 + 1) / 4 = r + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have h02 : P (4 * r + 3) 0 (4 * (2 * k) : ℕ) ↔ B2 r k := by
      rw [show 4 * (2 * k) = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, B2_odd_even, B2_odd_even]
    cases k with
    | zero =>
      have h06 : ¬ P (4 * r + 3) 0 ((4 * (2 * 0) + 2 : ℕ) - 6 : ℤ) := P_neg (Or.inr (by omega))
      rw [ind_eq_zero.2 h06, add_zero, ind_eq_one.2 (hs.2 (B2_zero_right _)),
          ind_eq_one.2 (h2t.2 (B2_zero_right _)), ind_eq_one.2 (h3t.2 (B2_zero_right _))]
      omega
    | succ k =>
      have hc6 : ((4 * (2 * (k + 1)) + 2 : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1)) : ℕ) : ℤ) := by
        push_cast; omega
      rw [hc6]
      have h06 : P (4 * r + 3) 0 (2 * (2 * (2 * k + 1)) : ℕ) ↔ B2 r k := by
        rw [P_row0_even, show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, B2_odd_even, B2_odd_odd]
      have hbad : ind (P (4 * r + 3) 3 (4 * (2 * (k + 1)) + 2 : ℕ)) +
          ind (P (4 * r + 3) 2 (4 * (2 * (k + 1)) + 2 : ℕ)) +
          ind (P (4 * r + 3) 3 (4 * (2 * (k + 1)) : ℕ)) +
          ind (P (4 * r + 3) 0 (4 * (2 * (k + 1)) : ℕ)) +
          ind (P (4 * r + 3) 0 (2 * (2 * (2 * k + 1)) : ℕ)) ≠ 1 := by
        apply ind_five_ne_one (h2t.trans hs.symm) (h3t.trans hs.symm)
        rw [hs, h02, h06]; exact xor_rot1 (B2_succ r k)
      exact ⟨fun h => absurd h hbad, fun ⟨h, _⟩ => by omega⟩

private lemma P_row3_step_8k6 {t : ℕ}
    (ih2 : ∀ j : ℕ, P t 3 (4 * j + 2 : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) j)
    (ih0 : ∀ j : ℕ, P t 3 (4 * j : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) (j / 2)) (k : ℕ) :
    P (t + 1) 3 (4 * (2 * k + 1) + 2 : ℕ) ↔ (t + 1) % 2 = 1 ∧ B2 ((t + 1 + 1) / 2) (2 * k + 1) := by
  rw [P_row3_step_even t (4 * (2 * k + 1) + 2) (by omega)]
  have hc2 : ((4 * (2 * k + 1) + 2 : ℕ) : ℤ) - 2 = ((4 * (2 * k + 1) : ℕ) : ℤ) := by push_cast; omega
  have h2b : ¬ P t 2 (4 * (2 * k + 1) + 2 : ℕ) := by
    rw [show 4 * (2 * k + 1) + 2 = 8 * k + 6 by omega]; exact P_row2_8k6 _ _
  have hc4 : ((4 * (2 * k + 1) + 2 : ℕ) : ℤ) - 4 = ((8 * k + 2 : ℕ) : ℤ) := by push_cast; omega
  have hc6 : ((4 * (2 * k + 1) + 2 : ℕ) : ℤ) - 6 = ((8 * k : ℕ) : ℤ) := by push_cast; omega
  rw [hc2, ind_eq_zero.2 h2b, add_zero, hc4, hc6]
  have h30 : P t 3 (4 * (2 * k + 1) : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k := by
    rw [ih0 (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
  have h24 : P t 2 (8 * k + 2 : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k := P_row2_8k2 t k
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
    have hs : ¬ P (4 * r) 3 (4 * (2 * k + 1) + 2 : ℕ) := by rw [ih2]; omega
    have h3f : ¬ P (4 * r) 3 (4 * (2 * k + 1) : ℕ) := by rw [h30]; omega
    have h2f : ¬ P (4 * r) 2 (8 * k + 2 : ℕ) := by rw [h24]; omega
    simp only [ind_eq_zero.2 hs, ind_eq_zero.2 h3f, ind_eq_zero.2 h2f, zero_add, add_zero]
    have h02 : P (4 * r) 0 (4 * (2 * k + 1) : ℕ) ↔ B2 (2 * r) (2 * k + 1) := by
      rw [show 4 * (2 * k + 1) = 2 * (2 * (2 * k + 1)) by omega, P_row0_even,
          show 4 * r = 2 * (2 * r) by omega, B2_two_even]
    have h06 : P (4 * r) 0 (8 * k : ℕ) ↔ B2 (2 * r) (2 * k) := by
      rw [show 8 * k = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r = 2 * (2 * r) by omega, B2_two_even]
    rw [ind_add_eq_one_iff, h02, h06]
    rw [iff_not_symm (B2_succ (2 * r) (2 * k)), show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega]
    exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
    have h3f : ¬ P (4 * r + 1) 3 (4 * (2 * k + 1) : ℕ) := by rw [h30]; omega
    have h2f : ¬ P (4 * r + 1) 2 (8 * k + 2 : ℕ) := by rw [h24]; omega
    have h02 : ¬ P (4 * r + 1) 0 (4 * (2 * k + 1) : ℕ) := by
      rw [show 4 * (2 * k + 1) = 2 * (2 * (2 * k + 1)) by omega, P_row0_even,
          show 4 * r + 1 = 2 * (2 * r) + 1 by omega, B2_odd_even]
      exact B2_two_odd _ _
    simp only [ind_eq_zero.2 h3f, ind_eq_zero.2 h2f, ind_eq_zero.2 h02, add_zero]
    have hs : P (4 * r + 1) 3 (4 * (2 * k + 1) + 2 : ℕ) ↔ B2 r k := by
      rw [ih2, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_odd]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have h06 : P (4 * r + 1) 0 (8 * k : ℕ) ↔ B2 r k := by
      rw [show 8 * k = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r + 1 = 2 * (2 * r) + 1 by omega, B2_odd_even, B2_two_even]
    exact ⟨fun h => absurd h (ind_add_ne_one_of_iff (hs.trans h06.symm)), fun ⟨h, _⟩ => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
    have hs : ¬ P (4 * r + 2) 3 (4 * (2 * k + 1) + 2 : ℕ) := by rw [ih2]; omega
    have h3f : ¬ P (4 * r + 2) 3 (4 * (2 * k + 1) : ℕ) := by rw [h30]; omega
    have h2f : ¬ P (4 * r + 2) 2 (8 * k + 2 : ℕ) := by rw [h24]; omega
    simp only [ind_eq_zero.2 hs, ind_eq_zero.2 h3f, ind_eq_zero.2 h2f, zero_add, add_zero]
    have h02 : P (4 * r + 2) 0 (4 * (2 * k + 1) : ℕ) ↔ B2 (2 * r + 1) (2 * k + 1) := by
      rw [show 4 * (2 * k + 1) = 2 * (2 * (2 * k + 1)) by omega, P_row0_even,
          show 4 * r + 2 = 2 * (2 * r + 1) by omega, B2_two_even]
    have h06 : P (4 * r + 2) 0 (8 * k : ℕ) ↔ B2 (2 * r + 1) (2 * k) := by
      rw [show 8 * k = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r + 2 = 2 * (2 * r + 1) by omega, B2_two_even]
    rw [ind_add_eq_one_iff, h02, h06]
    rw [iff_not_symm (B2_succ (2 * r + 1) (2 * k)), show (4 * r + 2 + 1 + 1) / 2 = 2 * r + 2 by omega]
    exact ⟨fun h => ⟨by omega, h⟩, fun ⟨_, h⟩ => h⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
    have hs : ¬ P (4 * r + 3) 3 (4 * (2 * k + 1) + 2 : ℕ) := by
      rw [ih2, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega]
      rintro ⟨_, h⟩; exact B2_two_odd _ _ h
    rw [ind_eq_zero.2 hs, zero_add]
    have e1 : P (4 * r + 3) 3 (4 * (2 * k + 1) : ℕ) ↔ P (4 * r + 3) 2 (8 * k + 2 : ℕ) := h30.trans h24.symm
    have h02 : P (4 * r + 3) 0 (4 * (2 * k + 1) : ℕ) ↔ B2 r k := by
      rw [show 4 * (2 * k + 1) = 2 * (2 * (2 * k + 1)) by omega, P_row0_even,
          show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, B2_odd_even, B2_odd_odd]
    have h06 : P (4 * r + 3) 0 (8 * k : ℕ) ↔ B2 r k := by
      rw [show 8 * k = 2 * (2 * (2 * k)) by omega, P_row0_even,
          show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, B2_odd_even, B2_odd_even]
    have e2 : P (4 * r + 3) 0 (4 * (2 * k + 1) : ℕ) ↔ P (4 * r + 3) 0 (8 * k : ℕ) := h02.trans h06.symm
    exact ⟨fun h => absurd h (ind_four_pairs_ne_one' e1 e2), fun ⟨h, _⟩ => by omega⟩

private lemma P_row3_step_8k {t : ℕ}
    (ih2 : ∀ j : ℕ, P t 3 (4 * j + 2 : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) j)
    (ih0 : ∀ j : ℕ, P t 3 (4 * j : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) (j / 2)) (k : ℕ) :
    P (t + 1) 3 (4 * (2 * k) : ℕ) ↔ (t + 1) % 4 = 3 ∧ B2 ((t + 1 + 1) / 4) (2 * k / 2) := by
  cases k with
  | zero =>
    change P (t + 1) ((3 : ℕ) : ℤ) 0 ↔ (t + 1) % 4 = 3 ∧ B2 ((t + 1 + 1) / 4) 0
    rw [P_col0, B2_three]
    exact ⟨fun h => ⟨h, B2_zero_right _⟩, fun ⟨h, _⟩ => h⟩
  | succ k =>
    rw [P_row3_step_even t (4 * (2 * (k + 1))) (by omega), show 2 * (k + 1) / 2 = k + 1 by omega]
    have hc2 : ((4 * (2 * (k + 1)) : ℕ) : ℤ) - 2 = ((4 * (2 * k + 1) + 2 : ℕ) : ℤ) := by push_cast; omega
    have hc4 : ((4 * (2 * (k + 1)) : ℕ) : ℤ) - 4 = ((8 * k + 4 : ℕ) : ℤ) := by push_cast; omega
    have hc6 : ((4 * (2 * (k + 1)) : ℕ) : ℤ) - 6 = ((2 * (4 * k + 1) : ℕ) : ℤ) := by push_cast; omega
    rw [hc2, hc4, hc6, ind_eq_zero.2 (P_row2_8k4 t k), add_zero]
    have h30 : P t 3 (4 * (2 * (k + 1)) : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) (k + 1) := by
      rw [ih0 (2 * (k + 1)), show 2 * (k + 1) / 2 = k + 1 by omega]
    have h20 : P t 2 (4 * (2 * (k + 1)) : ℕ) ↔ (t % 4 = 2 ∨ t % 4 = 3) ∧ B2 (t / 4 + 1) (k + 1) := by
      rw [show 4 * (2 * (k + 1)) = 8 * (k + 1) by omega, P_row2_8k]
    have h32 := ih2 (2 * k + 1)
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
      have a1 : ¬ P (4 * r) 3 (4 * (2 * (k + 1)) : ℕ) := by rw [h30]; omega
      have a2 : ¬ P (4 * r) 2 (4 * (2 * (k + 1)) : ℕ) := by rw [h20]; omega
      have a3 : ¬ P (4 * r) 3 (4 * (2 * k + 1) + 2 : ℕ) := by rw [h32]; omega
      have a4 : ¬ P (4 * r) 0 (4 * (2 * k + 1) + 2 : ℕ) := by
        rw [show 4 * (2 * k + 1) + 2 = 2 * (2 * (2 * k + 1) + 1) by omega, P_row0_even,
            show 4 * r = 2 * (2 * r) by omega]; exact B2_two_odd _ _
      have a5 : ¬ P (4 * r) 0 (2 * (4 * k + 1) : ℕ) := by
        rw [P_row0_even, show 4 * r = 2 * (2 * r) by omega,
            show 4 * k + 1 = 2 * (2 * k) + 1 by omega]; exact B2_two_odd _ _
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3,
        ind_eq_zero.2 a4, ind_eq_zero.2 a5, add_zero]; omega
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
      have a1 : ¬ P (4 * r + 1) 3 (4 * (2 * (k + 1)) : ℕ) := by rw [h30]; omega
      have a2 : ¬ P (4 * r + 1) 2 (4 * (2 * (k + 1)) : ℕ) := by rw [h20]; omega
      have a4 : ¬ P (4 * r + 1) 0 (4 * (2 * k + 1) + 2 : ℕ) := by
        rw [show 4 * (2 * k + 1) + 2 = 2 * (2 * (2 * k + 1) + 1) by omega, P_row0_even,
            show 4 * r + 1 = 2 * (2 * r) + 1 by omega, B2_odd_odd]; exact B2_two_odd _ _
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a4, zero_add, add_zero]
      have a3 : P (4 * r + 1) 3 (4 * (2 * k + 1) + 2 : ℕ) ↔ B2 r k := by
        rw [h32, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_odd]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
      have a5 : P (4 * r + 1) 0 (2 * (4 * k + 1) : ℕ) ↔ B2 r k := by
        rw [P_row0_even, show 4 * r + 1 = 2 * (2 * r) + 1 by omega,
            show 4 * k + 1 = 2 * (2 * k) + 1 by omega, B2_odd_odd, B2_two_even]
      exact ⟨fun h => absurd h (ind_add_ne_one_of_iff (a3.trans a5.symm)), fun ⟨h, _⟩ => by omega⟩
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
      have a1 : ¬ P (4 * r + 2) 3 (4 * (2 * (k + 1)) : ℕ) := by rw [h30]; omega
      have a3 : ¬ P (4 * r + 2) 3 (4 * (2 * k + 1) + 2 : ℕ) := by rw [h32]; omega
      have a4 : ¬ P (4 * r + 2) 0 (4 * (2 * k + 1) + 2 : ℕ) := by
        rw [show 4 * (2 * k + 1) + 2 = 2 * (2 * (2 * k + 1) + 1) by omega, P_row0_even,
            show 4 * r + 2 = 2 * (2 * r + 1) by omega]; exact B2_two_odd _ _
      have a5 : ¬ P (4 * r + 2) 0 (2 * (4 * k + 1) : ℕ) := by
        rw [P_row0_even, show 4 * r + 2 = 2 * (2 * r + 1) by omega,
            show 4 * k + 1 = 2 * (2 * k) + 1 by omega]; exact B2_two_odd _ _
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a3, ind_eq_zero.2 a4, ind_eq_zero.2 a5,
        zero_add, add_zero, ind_eq_one, h20]
      rw [show (4 * r + 2) / 4 + 1 = r + 1 by omega, show (4 * r + 2 + 1 + 1) / 4 = r + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨Or.inl (by omega), h⟩⟩
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
      have a3 : ¬ P (4 * r + 3) 3 (4 * (2 * k + 1) + 2 : ℕ) := by
        rw [h32, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega]
        rintro ⟨_, h⟩; exact B2_two_odd _ _ h
      rw [ind_eq_zero.2 a3, add_zero]
      have a1 : P (4 * r + 3) 3 (4 * (2 * (k + 1)) : ℕ) ↔ B2 (r + 1) (k + 1) := by
        rw [h30, show (4 * r + 3 + 1) / 4 = r + 1 by omega]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
      have a2 : P (4 * r + 3) 2 (4 * (2 * (k + 1)) : ℕ) ↔ B2 (r + 1) (k + 1) := by
        rw [h20, show (4 * r + 3) / 4 + 1 = r + 1 by omega]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Or.inr (by omega), h⟩⟩
      have a4 : P (4 * r + 3) 0 (4 * (2 * k + 1) + 2 : ℕ) ↔ B2 r k := by
        rw [show 4 * (2 * k + 1) + 2 = 2 * (2 * (2 * k + 1) + 1) by omega, P_row0_even,
            show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, B2_odd_odd, B2_odd_odd]
      have a5 : P (4 * r + 3) 0 (2 * (4 * k + 1) : ℕ) ↔ B2 r k := by
        rw [P_row0_even, show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega,
            show 4 * k + 1 = 2 * (2 * k) + 1 by omega, B2_odd_odd, B2_odd_even]
      exact ⟨fun h => absurd h (ind_four_pairs_ne_one (a1.trans a2.symm) (a4.trans a5.symm)),
             fun ⟨h, _⟩ => by omega⟩

private lemma P_row3_step_8k4 {t : ℕ}
    (ih2 : ∀ j : ℕ, P t 3 (4 * j + 2 : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) j)
    (ih0 : ∀ j : ℕ, P t 3 (4 * j : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) (j / 2)) (k : ℕ) :
    P (t + 1) 3 (4 * (2 * k + 1) : ℕ) ↔ (t + 1) % 4 = 3 ∧ B2 ((t + 1 + 1) / 4) ((2 * k + 1) / 2) := by
  rw [P_row3_step_even t (4 * (2 * k + 1)) (by omega), show (2 * k + 1) / 2 = k by omega]
  have hc2 : ((4 * (2 * k + 1) : ℕ) : ℤ) - 2 = ((4 * (2 * k) + 2 : ℕ) : ℤ) := by push_cast; omega
  have hc4 : ((4 * (2 * k + 1) : ℕ) : ℤ) - 4 = ((8 * k : ℕ) : ℤ) := by push_cast; omega
  have h2b : ¬ P t 2 (4 * (2 * k + 1) : ℕ) := by
    rw [show 4 * (2 * k + 1) = 8 * k + 4 by omega]; exact P_row2_8k4 _ _
  rw [hc2, hc4, ind_eq_zero.2 h2b, add_zero]
  have h30 : P t 3 (4 * (2 * k + 1) : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) k := by
    rw [ih0 (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
  have h32 := ih2 (2 * k)
  have h24 := P_row2_8k t k
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
    have a1 : ¬ P (4 * r) 3 (4 * (2 * k + 1) : ℕ) := by rw [h30]; omega
    have a2 : ¬ P (4 * r) 3 (4 * (2 * k) + 2 : ℕ) := by rw [h32]; omega
    have a3 : ¬ P (4 * r) 0 (4 * (2 * k) + 2 : ℕ) := by
      rw [show 4 * (2 * k) + 2 = 2 * (2 * (2 * k) + 1) by omega, P_row0_even,
          show 4 * r = 2 * (2 * r) by omega]; exact B2_two_odd _ _
    have a4 : ¬ P (4 * r) 2 (8 * k : ℕ) := by rw [h24]; omega
    have a5 : ¬ P (4 * r) 0 ((4 * (2 * k + 1) : ℕ) - 6 : ℤ) := by
      cases k with
      | zero => exact P_neg (Or.inr (by omega))
      | succ k =>
        have hc6 : ((4 * (2 * (k + 1) + 1) : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1) + 1) : ℕ) : ℤ) := by
          push_cast; omega
        rw [hc6, P_row0_even, show 4 * r = 2 * (2 * r) by omega]; exact B2_two_odd _ _
    simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3,
      ind_eq_zero.2 a4, ind_eq_zero.2 a5, add_zero]; omega
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
    have a1 : ¬ P (4 * r + 1) 3 (4 * (2 * k + 1) : ℕ) := by rw [h30]; omega
    have a4 : ¬ P (4 * r + 1) 2 (8 * k : ℕ) := by rw [h24]; omega
    have a5 : ¬ P (4 * r + 1) 0 ((4 * (2 * k + 1) : ℕ) - 6 : ℤ) := by
      cases k with
      | zero => exact P_neg (Or.inr (by omega))
      | succ k =>
        have hc6 : ((4 * (2 * (k + 1) + 1) : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1) + 1) : ℕ) : ℤ) := by
          push_cast; omega
        rw [hc6, P_row0_even, show 4 * r + 1 = 2 * (2 * r) + 1 by omega, B2_odd_odd]
        exact B2_two_odd _ _
    simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a4, ind_eq_zero.2 a5, zero_add, add_zero]
    have a2 : P (4 * r + 1) 3 (4 * (2 * k) + 2 : ℕ) ↔ B2 r k := by
      rw [h32, show (4 * r + 1 + 1) / 2 = 2 * r + 1 by omega, B2_odd_even]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have a3 : P (4 * r + 1) 0 (4 * (2 * k) + 2 : ℕ) ↔ B2 r k := by
      rw [show 4 * (2 * k) + 2 = 2 * (2 * (2 * k) + 1) by omega, P_row0_even,
          show 4 * r + 1 = 2 * (2 * r) + 1 by omega, B2_odd_odd, B2_two_even]
    exact ⟨fun h => absurd h (ind_add_ne_one_of_iff (a2.trans a3.symm)), fun ⟨h, _⟩ => by omega⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
    have a1 : ¬ P (4 * r + 2) 3 (4 * (2 * k + 1) : ℕ) := by rw [h30]; omega
    have a2 : ¬ P (4 * r + 2) 3 (4 * (2 * k) + 2 : ℕ) := by rw [h32]; omega
    have a3 : ¬ P (4 * r + 2) 0 (4 * (2 * k) + 2 : ℕ) := by
      rw [show 4 * (2 * k) + 2 = 2 * (2 * (2 * k) + 1) by omega, P_row0_even,
          show 4 * r + 2 = 2 * (2 * r + 1) by omega]; exact B2_two_odd _ _
    have a5 : ¬ P (4 * r + 2) 0 ((4 * (2 * k + 1) : ℕ) - 6 : ℤ) := by
      cases k with
      | zero => exact P_neg (Or.inr (by omega))
      | succ k =>
        have hc6 : ((4 * (2 * (k + 1) + 1) : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1) + 1) : ℕ) : ℤ) := by
          push_cast; omega
        rw [hc6, P_row0_even, show 4 * r + 2 = 2 * (2 * r + 1) by omega]; exact B2_two_odd _ _
    simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3, ind_eq_zero.2 a5,
      zero_add, add_zero, ind_eq_one, h24]
    rw [show (4 * r + 2) / 4 + 1 = r + 1 by omega, show (4 * r + 2 + 1 + 1) / 4 = r + 1 by omega]
    exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨Or.inl (by omega), h⟩⟩
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
    have a1 : P (4 * r + 3) 3 (4 * (2 * k + 1) : ℕ) ↔ B2 (r + 1) k := by
      rw [h30, show (4 * r + 3 + 1) / 4 = r + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have a2 : P (4 * r + 3) 3 (4 * (2 * k) + 2 : ℕ) ↔ B2 (r + 1) k := by
      rw [h32, show (4 * r + 3 + 1) / 2 = 2 * (r + 1) by omega, B2_two_even]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
    have a4 : P (4 * r + 3) 2 (8 * k : ℕ) ↔ B2 (r + 1) k := by
      rw [h24, show (4 * r + 3) / 4 + 1 = r + 1 by omega]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Or.inr (by omega), h⟩⟩
    have a3 : P (4 * r + 3) 0 (4 * (2 * k) + 2 : ℕ) ↔ B2 r k := by
      rw [show 4 * (2 * k) + 2 = 2 * (2 * (2 * k) + 1) by omega, P_row0_even,
          show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, B2_odd_odd, B2_odd_even]
    cases k with
    | zero =>
      have a5 : ¬ P (4 * r + 3) 0 ((4 * (2 * 0 + 1) : ℕ) - 6 : ℤ) := P_neg (Or.inr (by omega))
      rw [ind_eq_zero.2 a5, add_zero, ind_eq_one.2 (a1.2 (B2_zero_right _)),
          ind_eq_one.2 (a2.2 (B2_zero_right _)), ind_eq_one.2 (a4.2 (B2_zero_right _))]
      omega
    | succ k =>
      have hc6 : ((4 * (2 * (k + 1) + 1) : ℕ) : ℤ) - 6 = ((2 * (2 * (2 * k + 1) + 1) : ℕ) : ℤ) := by
        push_cast; omega
      rw [hc6]
      have a5 : P (4 * r + 3) 0 (2 * (2 * (2 * k + 1) + 1) : ℕ) ↔ B2 r k := by
        rw [P_row0_even, show 4 * r + 3 = 2 * (2 * r + 1) + 1 by omega, B2_odd_odd, B2_odd_odd]
      have hbad : ind (P (4 * r + 3) 3 (4 * (2 * (k + 1) + 1) : ℕ)) +
          ind (P (4 * r + 3) 3 (4 * (2 * (k + 1)) + 2 : ℕ)) +
          ind (P (4 * r + 3) 0 (4 * (2 * (k + 1)) + 2 : ℕ)) +
          ind (P (4 * r + 3) 2 (8 * (k + 1) : ℕ)) +
          ind (P (4 * r + 3) 0 (2 * (2 * (2 * k + 1) + 1) : ℕ)) ≠ 1 := by
        apply ind_five_ne_one' (a2.trans a1.symm) (a4.trans a1.symm)
        rw [a1, a3, a5]; exact xor_rot1 (B2_succ r k)
      exact ⟨fun h => absurd h hbad, fun ⟨h, _⟩ => by omega⟩

private lemma P_row3_even (t : ℕ) :
    (∀ j : ℕ, P t 3 (4 * j + 2 : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) j) ∧
    (∀ j : ℕ, P t 3 (4 * j : ℕ) ↔ t % 4 = 3 ∧ B2 ((t + 1) / 4) (j / 2)) := by
  induction t with
  | zero =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [P_zero]; omega
    · rw [P_zero]; omega
  | succ t ih =>
    obtain ⟨ih2, ih0⟩ := ih
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · exact P_row3_step_8k2 ih2 ih0 k
      · exact P_row3_step_8k6 ih2 ih0 k
    · rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · exact P_row3_step_8k ih2 ih0 k
      · exact P_row3_step_8k4 ih2 ih0 k

private lemma P_row3_4j2 (t j : ℕ) :
    P t 3 (4 * j + 2 : ℕ) ↔ t % 2 = 1 ∧ B2 ((t + 1) / 2) j := (P_row3_even t).1 j

/-! ### Row 4 (odd classes) -/

private lemma P_row4_step_odd (t b : ℕ) (hb : b % 2 = 1) :
    P (t + 1) 4 (b : ℕ) ↔
      P t 2 ((b : ℤ) - 3) ∨
      (¬ P t 2 ((b : ℤ) - 3) ∧
        ind (P t 4 (b : ℕ)) + ind (P t 3 (b : ℕ)) + ind (P t 4 ((b : ℤ) - 2)) +
        ind (P t 3 ((b : ℤ) - 4)) = 1) := by
  rw [P_succ]
  have h3 : ¬ P t (4 - 3) ((b : ℤ) - 2) := by
    rw [show (4 : ℤ) - 3 = 1 by omega]
    rcases (show b < 2 ∨ 2 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 2 = ((b - 2 : ℕ) : ℤ) := by omega
      rw [hc]; exact P_row1_not_4 _ _ (by omega)
  have h5 : ¬ P t (4 - 4) ((b : ℤ) - 4) := by
    rw [show (4 : ℤ) - 4 = 0 by omega]
    rcases (show b < 4 ∨ 4 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 4 = ((2 * ((b - 4) / 2) + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hc]; exact P_row0_odd _ _
  have h6 : ¬ P t (4 - 3) ((b : ℤ) - 6) := by
    rw [show (4 : ℤ) - 3 = 1 by omega]
    rcases (show b < 6 ∨ 6 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 6 = ((b - 6 : ℕ) : ℤ) := by omega
      rw [hc]; exact P_row1_not_4 _ _ (by omega)
  have h7 : ¬ P t (4 - 4) ((b : ℤ) - 6) := by
    rw [show (4 : ℤ) - 4 = 0 by omega]
    rcases (show b < 6 ∨ 6 ≤ b by omega) with hlt | hge
    · exact P_neg (Or.inr (by omega))
    · have hc : (b : ℤ) - 6 = ((2 * ((b - 6) / 2) + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hc]; exact P_row0_odd _ _
  simp only [show (4 : ℤ) - 2 = 2 by omega, show (4 : ℤ) - 1 = 3 by omega, scnt,
    ind_eq_zero.2 h3, ind_eq_zero.2 h5, ind_eq_zero.2 h6, ind_eq_zero.2 h7, add_zero]
  constructor <;> rintro (h | ⟨h1, h2⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega⟩

private lemma P_row4_step_8k3 {t : ℕ}
    (ih1 : ∀ k : ℕ, ¬ P t 4 (8 * k + 1 : ℕ))
    (ih3 : ∀ k : ℕ, P t 4 (8 * k + 3 : ℕ) ↔
      (t % 4 = 3 ∧ B2 ((t + 1) / 4) k) ∨ (1 ≤ t ∧ t % 4 = 0 ∧ B2 (t / 4) k)) (k : ℕ) :
    P (t + 1) 4 (8 * k + 3 : ℕ) ↔
      ((t + 1) % 4 = 3 ∧ B2 ((t + 1 + 1) / 4) k) ∨ (1 ≤ t + 1 ∧ (t + 1) % 4 = 0 ∧ B2 ((t + 1) / 4) k) := by
  rw [P_row4_step_odd t (8 * k + 3) (by omega)]
  have hpc : ((8 * k + 3 : ℕ) : ℤ) - 3 = ((8 * k : ℕ) : ℤ) := by push_cast; omega
  have hc2 : ((8 * k + 3 : ℕ) : ℤ) - 2 = ((8 * k + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [hpc, hc2, P_row2_8k, ind_eq_zero.2 (ih1 k), add_zero]
  have hgoal : (((t + 1) % 4 = 3 ∧ B2 ((t + 1 + 1) / 4) k) ∨
      (1 ≤ t + 1 ∧ (t + 1) % 4 = 0 ∧ B2 ((t + 1) / 4) k)) ↔
      ((t % 4 = 2 ∨ t % 4 = 3) ∧ B2 (t / 4 + 1) k) := by
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · constructor <;> omega
    · constructor <;> omega
    · rw [show (t + 1 + 1) / 4 = t / 4 + 1 by omega]
      exact ⟨fun h => by rcases h with ⟨_, hb⟩ | ⟨_, hm', _⟩; exact ⟨Or.inl hm, hb⟩; omega,
             fun ⟨_, hb⟩ => Or.inl ⟨by omega, hb⟩⟩
    · rw [show (t + 1) / 4 = t / 4 + 1 by omega]
      exact ⟨fun h => by rcases h with ⟨hm', _⟩ | ⟨_, _, hb⟩; omega; exact ⟨Or.inr hm, hb⟩,
             fun ⟨_, hb⟩ => Or.inr ⟨by omega, by omega, hb⟩⟩
  rw [hgoal]
  refine ⟨?_, fun h => Or.inl h⟩
  rintro (h | ⟨hnp, hsum⟩)
  · exact h
  · exfalso
    have h30 : P t 3 (8 * k + 3 : ℕ) ↔ 1 ≤ t ∧ t % 2 = 0 ∧ B2 (t / 2) (2 * k) := by
      rw [show 8 * k + 3 = 4 * (2 * k) + 3 by omega, P_row3_4k3]
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
      cases r with
      | zero =>
        have a1 : ¬ P 0 4 (8 * k + 3 : ℕ) := by rw [P_zero]; omega
        have a2 : ¬ P 0 3 (8 * k + 3 : ℕ) := by rw [P_zero]; omega
        have a3 : ¬ P 0 3 ((8 * k + 3 : ℕ) - 4 : ℤ) := by rw [P_zero]; omega
        simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3, add_zero] at hsum; omega
      | succ r =>
        have a3 : ¬ P (4 * (r + 1)) 3 ((8 * k + 3 : ℕ) - 4 : ℤ) := by
          cases k with
          | zero => exact P_neg (Or.inr (by omega))
          | succ k =>
            have hc4 : ((8 * (k + 1) + 3 : ℕ) : ℤ) - 4 = ((4 * (2 * k + 1) + 3 : ℕ) : ℤ) := by
              push_cast; omega
            rw [hc4, P_row3_4k3, show 4 * (r + 1) / 2 = 2 * (r + 1) by omega]
            rintro ⟨_, _, h⟩; exact B2_two_odd _ _ h
        rw [ind_eq_zero.2 a3, add_zero] at hsum
        have a1 : P (4 * (r + 1)) 4 (8 * k + 3 : ℕ) ↔ B2 (r + 1) k := by
          rw [ih3, show 4 * (r + 1) / 4 = r + 1 by omega]
          exact ⟨fun h => by rcases h with ⟨hm', _⟩ | ⟨_, _, hb⟩; omega; exact hb,
                 fun hb => Or.inr ⟨by omega, by omega, hb⟩⟩
        have a2 : P (4 * (r + 1)) 3 (8 * k + 3 : ℕ) ↔ B2 (r + 1) k := by
          rw [h30, show 4 * (r + 1) / 2 = 2 * (r + 1) by omega, B2_two_even]
          exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
        exact ind_add_ne_one_of_iff (a1.trans a2.symm) hsum
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 1 := ⟨t / 4, by omega⟩
      have a1 : ¬ P (4 * r + 1) 4 (8 * k + 3 : ℕ) := by rw [ih3]; omega
      have a2 : ¬ P (4 * r + 1) 3 (8 * k + 3 : ℕ) := by rw [h30]; omega
      have a3 : ¬ P (4 * r + 1) 3 ((8 * k + 3 : ℕ) - 4 : ℤ) := by
        cases k with
        | zero => exact P_neg (Or.inr (by omega))
        | succ k =>
          have hc4 : ((8 * (k + 1) + 3 : ℕ) : ℤ) - 4 = ((4 * (2 * k + 1) + 3 : ℕ) : ℤ) := by
            push_cast; omega
          rw [hc4, P_row3_4k3]; omega
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3, add_zero] at hsum; omega
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
      have hnb : ¬ B2 (r + 1) k := by
        intro hb; exact hnp ⟨Or.inl (by omega), by rwa [show (4 * r + 2) / 4 + 1 = r + 1 by omega]⟩
      have a1 : ¬ P (4 * r + 2) 4 (8 * k + 3 : ℕ) := by rw [ih3]; omega
      rw [ind_eq_zero.2 a1, zero_add] at hsum
      cases k with
      | zero => exact hnb (B2_zero_right _)
      | succ k =>
        have hc4 : ((8 * (k + 1) + 3 : ℕ) : ℤ) - 4 = ((4 * (2 * k + 1) + 3 : ℕ) : ℤ) := by
          push_cast; omega
        rw [hc4] at hsum
        have a2 : P (4 * r + 2) 3 (8 * (k + 1) + 3 : ℕ) ↔ B2 r (k + 1) := by
          rw [h30, show (4 * r + 2) / 2 = 2 * r + 1 by omega, B2_odd_even]
          exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
        have a3 : P (4 * r + 2) 3 (4 * (2 * k + 1) + 3 : ℕ) ↔ B2 r k := by
          rw [P_row3_4k3, show (4 * r + 2) / 2 = 2 * r + 1 by omega, B2_odd_odd]
          exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
        have heq : P (4 * r + 2) 3 (8 * (k + 1) + 3 : ℕ) ↔
            P (4 * r + 2) 3 (4 * (2 * k + 1) + 3 : ℕ) := by rw [a2, a3]; exact iff_of_not_xor (B2_succ r k) hnb
        exact ind_add_ne_one_of_iff heq hsum
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 3 := ⟨t / 4, by omega⟩
      have hnb : ¬ B2 (r + 1) k := by
        intro hb; exact hnp ⟨Or.inr (by omega), by rwa [show (4 * r + 3) / 4 + 1 = r + 1 by omega]⟩
      have a1 : ¬ P (4 * r + 3) 4 (8 * k + 3 : ℕ) := by
        rw [ih3, show (4 * r + 3 + 1) / 4 = r + 1 by omega]
        rintro (⟨_, hb⟩ | ⟨_, hm', _⟩)
        · exact hnb hb
        · omega
      have a2 : ¬ P (4 * r + 3) 3 (8 * k + 3 : ℕ) := by rw [h30]; omega
      have a3 : ¬ P (4 * r + 3) 3 ((8 * k + 3 : ℕ) - 4 : ℤ) := by
        cases k with
        | zero => exact P_neg (Or.inr (by omega))
        | succ k =>
          have hc4 : ((8 * (k + 1) + 3 : ℕ) : ℤ) - 4 = ((4 * (2 * k + 1) + 3 : ℕ) : ℤ) := by
            push_cast; omega
          rw [hc4, P_row3_4k3]; omega
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3, add_zero] at hsum; omega

private lemma P_row4_step_8k5 {t : ℕ}
    (ih3 : ∀ k : ℕ, P t 4 (8 * k + 3 : ℕ) ↔
      (t % 4 = 3 ∧ B2 ((t + 1) / 4) k) ∨ (1 ≤ t ∧ t % 4 = 0 ∧ B2 (t / 4) k))
    (ih5 : ∀ k : ℕ, P t 4 (8 * k + 5 : ℕ) ↔ 1 ≤ t ∧ t % 4 = 0 ∧ B2 (t / 4) k) (k : ℕ) :
    P (t + 1) 4 (8 * k + 5 : ℕ) ↔ 1 ≤ t + 1 ∧ (t + 1) % 4 = 0 ∧ B2 ((t + 1) / 4) k := by
  rw [P_row4_step_odd t (8 * k + 5) (by omega)]
  have hpc : ((8 * k + 5 : ℕ) : ℤ) - 3 = ((8 * k + 2 : ℕ) : ℤ) := by push_cast; omega
  have hc2 : ((8 * k + 5 : ℕ) : ℤ) - 2 = ((8 * k + 3 : ℕ) : ℤ) := by push_cast; omega
  have hc4 : ((8 * k + 5 : ℕ) : ℤ) - 4 = ((4 * (2 * k) + 1 : ℕ) : ℤ) := by push_cast; omega
  have h30 : ¬ P t 3 (8 * k + 5 : ℕ) := by
    rw [show 8 * k + 5 = 4 * (2 * k + 1) + 1 by omega]; exact P_row3_4k1 _ _
  rw [hpc, hc2, hc4, P_row2_8k2, ind_eq_zero.2 h30, ind_eq_zero.2 (P_row3_4k1 t (2 * k)), add_zero, add_zero]
  have hgoal : (1 ≤ t + 1 ∧ (t + 1) % 4 = 0 ∧ B2 ((t + 1) / 4) k) ↔
      (t % 4 = 3 ∧ B2 ((t + 1) / 4) k) :=
    ⟨fun ⟨_, h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega, h2⟩⟩
  rw [hgoal]
  refine ⟨?_, fun h => Or.inl h⟩
  rintro (h | ⟨hnp, hsum⟩)
  · exact h
  · exfalso
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
      cases r with
      | zero =>
        have a1 : ¬ P 0 4 (8 * k + 5 : ℕ) := by rw [P_zero]; omega
        have a2 : ¬ P 0 4 (8 * k + 3 : ℕ) := by rw [P_zero]; omega
        simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, add_zero] at hsum; omega
      | succ r =>
        have a1 : P (4 * (r + 1)) 4 (8 * k + 5 : ℕ) ↔ B2 (r + 1) k := by
          rw [ih5, show 4 * (r + 1) / 4 = r + 1 by omega]
          exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
        have a2 : P (4 * (r + 1)) 4 (8 * k + 3 : ℕ) ↔ B2 (r + 1) k := by
          rw [ih3, show 4 * (r + 1) / 4 = r + 1 by omega]
          exact ⟨fun h => by rcases h with ⟨hm', _⟩ | ⟨_, _, hb⟩; omega; exact hb,
                 fun hb => Or.inr ⟨by omega, by omega, hb⟩⟩
        exact ind_add_ne_one_of_iff (a1.trans a2.symm) hsum
    · have a1 : ¬ P t 4 (8 * k + 5 : ℕ) := by rw [ih5]; omega
      have a2 : ¬ P t 4 (8 * k + 3 : ℕ) := by rw [ih3]; omega
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, add_zero] at hsum; omega
    · have a1 : ¬ P t 4 (8 * k + 5 : ℕ) := by rw [ih5]; omega
      have a2 : ¬ P t 4 (8 * k + 3 : ℕ) := by rw [ih3]; omega
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, add_zero] at hsum; omega
    · have a1 : ¬ P t 4 (8 * k + 5 : ℕ) := by rw [ih5]; omega
      have a2 : ¬ P t 4 (8 * k + 3 : ℕ) := by
        rw [ih3]
        rintro (⟨_, hb⟩ | ⟨_, hm', _⟩)
        · exact hnp ⟨hm, hb⟩
        · omega
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, add_zero] at hsum; omega

private lemma P_row4_step_8k7 {t : ℕ}
    (ih5 : ∀ k : ℕ, P t 4 (8 * k + 5 : ℕ) ↔ 1 ≤ t ∧ t % 4 = 0 ∧ B2 (t / 4) k)
    (ih7 : ∀ k : ℕ, ¬ P t 4 (8 * k + 7 : ℕ)) (k : ℕ) :
    ¬ P (t + 1) 4 (8 * k + 7 : ℕ) := by
  rw [P_row4_step_odd t (8 * k + 7) (by omega)]
  have hpc : ((8 * k + 7 : ℕ) : ℤ) - 3 = ((8 * k + 4 : ℕ) : ℤ) := by push_cast; omega
  have hc2 : ((8 * k + 7 : ℕ) : ℤ) - 2 = ((8 * k + 5 : ℕ) : ℤ) := by push_cast; omega
  have hc4 : ((8 * k + 7 : ℕ) : ℤ) - 4 = ((4 * (2 * k) + 3 : ℕ) : ℤ) := by push_cast; omega
  rw [hpc, hc2, hc4]
  simp only [P_row2_8k4, false_or, not_false_eq_true, true_and, ind_eq_zero.2 (ih7 k), zero_add]
  have h30 : P t 3 (8 * k + 7 : ℕ) ↔ 1 ≤ t ∧ t % 2 = 0 ∧ B2 (t / 2) (2 * k + 1) := by
    rw [show 8 * k + 7 = 4 * (2 * k + 1) + 3 by omega, P_row3_4k3]
  have h34 := P_row3_4k3 t (2 * k)
  have h45 := ih5 k
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r := ⟨t / 4, by omega⟩
    cases r with
    | zero =>
      have a1 : ¬ P 0 3 (8 * k + 7 : ℕ) := by rw [P_zero]; omega
      have a2 : ¬ P 0 4 (8 * k + 5 : ℕ) := by rw [P_zero]; omega
      have a3 : ¬ P 0 3 (4 * (2 * k) + 3 : ℕ) := by rw [P_zero]; omega
      simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3, add_zero]; omega
    | succ r =>
      have a1 : ¬ P (4 * (r + 1)) 3 (8 * k + 7 : ℕ) := by
        rw [h30, show 4 * (r + 1) / 2 = 2 * (r + 1) by omega]
        rintro ⟨_, _, hb⟩; exact B2_two_odd _ _ hb
      rw [ind_eq_zero.2 a1, zero_add]
      have a2 : P (4 * (r + 1)) 4 (8 * k + 5 : ℕ) ↔ B2 (r + 1) k := by
        rw [h45, show 4 * (r + 1) / 4 = r + 1 by omega]
        exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
      have a3 : P (4 * (r + 1)) 3 (4 * (2 * k) + 3 : ℕ) ↔ B2 (r + 1) k := by
        rw [h34, show 4 * (r + 1) / 2 = 2 * (r + 1) by omega, B2_two_even]
        exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
      exact ind_add_ne_one_of_iff (a2.trans a3.symm)
  · have a1 : ¬ P t 3 (8 * k + 7 : ℕ) := by rw [h30]; omega
    have a2 : ¬ P t 4 (8 * k + 5 : ℕ) := by rw [h45]; omega
    have a3 : ¬ P t 3 (4 * (2 * k) + 3 : ℕ) := by rw [h34]; omega
    simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3, add_zero]; omega
  · obtain ⟨r, rfl⟩ : ∃ r, t = 4 * r + 2 := ⟨t / 4, by omega⟩
    have a2 : ¬ P (4 * r + 2) 4 (8 * k + 5 : ℕ) := by rw [h45]; omega
    rw [ind_eq_zero.2 a2, add_zero]
    have a1 : P (4 * r + 2) 3 (8 * k + 7 : ℕ) ↔ B2 r k := by
      rw [h30, show (4 * r + 2) / 2 = 2 * r + 1 by omega, B2_odd_odd]
      exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
    have a3 : P (4 * r + 2) 3 (4 * (2 * k) + 3 : ℕ) ↔ B2 r k := by
      rw [h34, show (4 * r + 2) / 2 = 2 * r + 1 by omega, B2_odd_even]
      exact ⟨fun ⟨_, _, hb⟩ => hb, fun hb => ⟨by omega, by omega, hb⟩⟩
    exact ind_add_ne_one_of_iff (a1.trans a3.symm)
  · have a1 : ¬ P t 3 (8 * k + 7 : ℕ) := by rw [h30]; omega
    have a2 : ¬ P t 4 (8 * k + 5 : ℕ) := by rw [h45]; omega
    have a3 : ¬ P t 3 (4 * (2 * k) + 3 : ℕ) := by rw [h34]; omega
    simp only [ind_eq_zero.2 a1, ind_eq_zero.2 a2, ind_eq_zero.2 a3, add_zero]; omega

private lemma P_row4_odd (t : ℕ) :
    (∀ k : ℕ, ¬ P t 4 (8 * k + 1 : ℕ)) ∧
    (∀ k : ℕ, P t 4 (8 * k + 3 : ℕ) ↔
      (t % 4 = 3 ∧ B2 ((t + 1) / 4) k) ∨ (1 ≤ t ∧ t % 4 = 0 ∧ B2 (t / 4) k)) ∧
    (∀ k : ℕ, P t 4 (8 * k + 5 : ℕ) ↔ 1 ≤ t ∧ t % 4 = 0 ∧ B2 (t / 4) k) ∧
    (∀ k : ℕ, ¬ P t 4 (8 * k + 7 : ℕ)) := by
  induction t with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rw [P_zero]; omega
    · rw [P_zero]; omega
    · rw [P_zero]; omega
    · rw [P_zero]; omega
  | succ t ih =>
    obtain ⟨ih1, ih3, ih5, ih7⟩ := ih
    refine ⟨fun k => ?_, P_row4_step_8k3 ih1 ih3, P_row4_step_8k5 ih3 ih5, P_row4_step_8k7 ih5 ih7⟩
    cases k with
    | zero => exact P_col1 (t + 1) 4
    | succ k =>
      rw [P_row4_step_odd t (8 * (k + 1) + 1) (by omega)]
      have hpc : ((8 * (k + 1) + 1 : ℕ) : ℤ) - 3 = ((8 * k + 6 : ℕ) : ℤ) := by push_cast; omega
      have hc2 : ((8 * (k + 1) + 1 : ℕ) : ℤ) - 2 = ((8 * k + 7 : ℕ) : ℤ) := by push_cast; omega
      have hc4 : ((8 * (k + 1) + 1 : ℕ) : ℤ) - 4 = ((4 * (2 * k + 1) + 1 : ℕ) : ℤ) := by push_cast; omega
      have h30 : ¬ P t 3 (8 * (k + 1) + 1 : ℕ) := by
        rw [show 8 * (k + 1) + 1 = 4 * (2 * k + 2) + 1 by omega]; exact P_row3_4k1 _ _
      rw [hpc, hc2, hc4]
      simp only [P_row2_8k6, false_or, not_false_eq_true, true_and,
        ind_eq_zero.2 (ih1 (k + 1)), ind_eq_zero.2 h30, ind_eq_zero.2 (ih7 k),
        ind_eq_zero.2 (P_row3_4k1 t (2 * k + 1)), add_zero]
      omega

private lemma P_row4_8k1 (t k : ℕ) : ¬ P t 4 (8 * k + 1 : ℕ) := (P_row4_odd t).1 k

/-! ### Propagated waves of guaranteed 1-cells -/

private lemma two_pow_ge_eight {m : ℕ} (hm : 3 ≤ m) : 8 ≤ 2 ^ m := by
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) hm
  simpa using this

private lemma wave0a {m M k r : ℕ} (hM : 0 < M) (hk : k < 2 ^ m) :
    P (M * 2 ^ m - 1 + r) ((2 * r : ℕ) : ℤ) ((2 * k + 3 * r : ℕ) : ℤ) := by
  have hbase : P (M * 2 ^ m - 1) 0 (2 * k : ℕ) :=
    (P_row0_even _ _).2 (B2_mul_pow_two_sub_one m M k hM hk)
  have h := P_domino (M * 2 ^ m - 1) 0 (2 * k : ℕ) r hbase
  have ha : (0 : ℤ) + 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) := by push_cast; ring
  have hb : ((2 * k : ℕ) : ℤ) + 3 * (r : ℤ) = ((2 * k + 3 * r : ℕ) : ℤ) := by push_cast; ring
  rwa [ha, hb] at h

private lemma wave0b {m M a0 r : ℕ} (hM : 0 < M) (ha0 : a0 < 2 ^ m) :
    P (M * 2 ^ m - 1 + r) ((a0 + 2 * r : ℕ) : ℤ) ((3 * r : ℕ) : ℤ) := by
  have hbase : P (M * 2 ^ m - 1) (a0 : ℕ) 0 :=
    (P_col0 _ _).2 (B2_mul_pow_two_sub_one m M a0 hM ha0)
  have h := P_domino (M * 2 ^ m - 1) (a0 : ℕ) 0 r hbase
  have ha : (a0 : ℤ) + 2 * (r : ℤ) = ((a0 + 2 * r : ℕ) : ℤ) := by push_cast; ring
  have hb : (0 : ℤ) + 3 * (r : ℤ) = ((3 * r : ℕ) : ℤ) := by push_cast; ring
  rwa [ha, hb] at h

private lemma wave1 {m M k r : ℕ} (hm : 3 ≤ m) (hM : 0 < M) (hk : 2 * k < 2 ^ m) :
    P (M * 2 ^ m - 3 + r) ((2 * r + 1 : ℕ) : ℤ) ((4 * k + 3 * r : ℕ) : ℤ) := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hmul : M * 2 ^ m = 2 * (M * 2 ^ (m - 1)) := by rw [hpow]; ring
  have hge8 : 8 ≤ M * 2 ^ m := by have := two_pow_ge_eight hm; nlinarith
  have hdiv : (M * 2 ^ m - 3 + 1) / 2 = M * 2 ^ (m - 1) - 1 := by omega
  have hmod : (M * 2 ^ m - 3) % 2 = 1 := by omega
  have hbase : P (M * 2 ^ m - 3) 1 (4 * k : ℕ) := by
    rw [P_row1_4k, hdiv]
    exact ⟨hmod, B2_mul_pow_two_sub_one (m - 1) M k hM (by omega)⟩
  have h := P_domino (M * 2 ^ m - 3) 1 (4 * k : ℕ) r hbase
  have ha : (1 : ℤ) + 2 * (r : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by push_cast; ring
  have hb : ((4 * k : ℕ) : ℤ) + 3 * (r : ℤ) = ((4 * k + 3 * r : ℕ) : ℤ) := by push_cast; ring
  rwa [ha, hb] at h

private lemma wave2 {m M k r : ℕ} (hm : 3 ≤ m) (hM : 0 < M) (hk : 4 * k < 2 ^ m) :
    P (M * 2 ^ m - 5 + r) ((2 * r + 2 : ℕ) : ℤ) ((8 * k + 2 + 3 * r : ℕ) : ℤ) := by
  have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hmul : M * 2 ^ m = 4 * (M * 2 ^ (m - 2)) := by rw [hpow]; ring
  have hge8 : 8 ≤ M * 2 ^ m := by have := two_pow_ge_eight hm; nlinarith
  have hdiv : (M * 2 ^ m - 5 + 1) / 4 = M * 2 ^ (m - 2) - 1 := by omega
  have hmod : (M * 2 ^ m - 5) % 4 = 3 := by omega
  have hbase : P (M * 2 ^ m - 5) 2 (8 * k + 2 : ℕ) := by
    rw [P_row2_8k2, hdiv]
    exact ⟨hmod, B2_mul_pow_two_sub_one (m - 2) M k hM (by omega)⟩
  have h := P_domino (M * 2 ^ m - 5) 2 (8 * k + 2 : ℕ) r hbase
  have ha : (2 : ℤ) + 2 * (r : ℤ) = ((2 * r + 2 : ℕ) : ℤ) := by push_cast; ring
  have hb : ((8 * k + 2 : ℕ) : ℤ) + 3 * (r : ℤ) = ((8 * k + 2 + 3 * r : ℕ) : ℤ) := by push_cast; ring
  rwa [ha, hb] at h

private lemma wave3 {m M j r : ℕ} (hm : 3 ≤ m) (hM : 0 < M) (hj : 2 * j < 2 ^ m) :
    P (M * 2 ^ m - 3 + r) ((2 * r + 3 : ℕ) : ℤ) ((4 * j + 2 + 3 * r : ℕ) : ℤ) := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hmul : M * 2 ^ m = 2 * (M * 2 ^ (m - 1)) := by rw [hpow]; ring
  have hge8 : 8 ≤ M * 2 ^ m := by have := two_pow_ge_eight hm; nlinarith
  have hdiv : (M * 2 ^ m - 3 + 1) / 2 = M * 2 ^ (m - 1) - 1 := by omega
  have hmod : (M * 2 ^ m - 3) % 2 = 1 := by omega
  have hbase : P (M * 2 ^ m - 3) 3 (4 * j + 2 : ℕ) := by
    rw [P_row3_4j2, hdiv]
    exact ⟨hmod, B2_mul_pow_two_sub_one (m - 1) M j hM (by omega)⟩
  have h := P_domino (M * 2 ^ m - 3) 3 (4 * j + 2 : ℕ) r hbase
  have ha : (3 : ℤ) + 2 * (r : ℤ) = ((2 * r + 3 : ℕ) : ℤ) := by push_cast; ring
  have hb : ((4 * j + 2 : ℕ) : ℤ) + 3 * (r : ℤ) = ((4 * j + 2 + 3 * r : ℕ) : ℤ) := by push_cast; ring
  rwa [ha, hb] at h

/-! ### Universal reset lemma for every interior non-dead cell -/

private lemma universal_reset {m a b T0 : ℕ} (hm : 3 ≤ m)
    (ha3 : 3 ≤ a) (ha : a < 2 ^ m) (hb2 : 2 ≤ b) (hb : b < 2 ^ (m + 1))
    (hnotdead : ¬ (a = 4 ∧ b % 8 = 1)) :
    ∃ t0 : ℕ, T0 ≤ t0 ∧ (P t0 ((a : ℤ) - 2) ((b : ℤ) - 3) ∨ 2 ≤ scnt t0 (a : ℤ) (b : ℤ)) := by
  have hW8 : 8 ≤ 2 ^ m := two_pow_ge_eight hm
  have h2W : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  set W := 2 ^ m
  set M := T0 / W + 2
  have hM : 0 < M := Nat.succ_pos _
  have hMW : T0 + 8 ≤ M * W := by
    have hdiv : T0 < (T0 / W + 1) * W := by
      have := Nat.div_add_mod T0 W
      have hlt := Nat.mod_lt T0 (by omega : 0 < W)
      nlinarith
    have : M * W = (T0 / W + 1) * W + W := by dsimp [M]; ring
    omega
  by_cases hbelow : b < 3 * (a / 2)
  · set q := b / 3
    have hq_le : 2 * q + 2 ≤ a := by omega
    have hrem : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hrem with hr0 | hr1 | hr2
    · have hq1 : 1 ≤ q := by omega
      refine ⟨M * W - 1 + (q - 1), by omega, Or.inl ?_⟩
      have h := wave0b (m := m) (M := M) (a0 := a - 2 * q) (r := q - 1) hM (by omega)
      have ea : ((a - 2 * q + 2 * (q - 1) : ℕ) : ℤ) = (a : ℤ) - 2 := by push_cast; omega
      have eb : ((3 * (q - 1) : ℕ) : ℤ) = (b : ℤ) - 3 := by push_cast; omega
      rwa [ea, eb] at h
    · have hq1 : 1 ≤ q := by omega
      refine ⟨M * W - 1 + (q - 1), by omega, Or.inr ?_⟩
      have h1 := wave0b (m := m) (M := M) (a0 := a + 1 - 2 * q) (r := q - 1) hM (by omega)
      have h2 := wave0b (m := m) (M := M) (a0 := a - 2 - 2 * q) (r := q - 1) hM (by omega)
      have ea1 : ((a + 1 - 2 * q + 2 * (q - 1) : ℕ) : ℤ) = (a : ℤ) - 1 := by push_cast; omega
      have ea2 : ((a - 2 - 2 * q + 2 * (q - 1) : ℕ) : ℤ) = (a : ℤ) - 4 := by push_cast; omega
      have eb1 : ((3 * (q - 1) : ℕ) : ℤ) = (b : ℤ) - 4 := by push_cast; omega
      rw [ea1, eb1] at h1
      rw [ea2, eb1] at h2
      unfold scnt
      rw [ind_eq_one.2 h1, ind_eq_one.2 h2]; omega
    · by_cases hge3 : 2 * q + 3 ≤ a
      · refine ⟨M * W - 1 + q, by omega, Or.inr ?_⟩
        have h1 := wave0b (m := m) (M := M) (a0 := a - 2 * q) (r := q) hM (by omega)
        have h2 := wave0b (m := m) (M := M) (a0 := a - 3 - 2 * q) (r := q) hM (by omega)
        have ea1 : ((a - 2 * q + 2 * q : ℕ) : ℤ) = (a : ℤ) := by push_cast; omega
        have ea2 : ((a - 3 - 2 * q + 2 * q : ℕ) : ℤ) = (a : ℤ) - 3 := by push_cast; omega
        have eb1 : ((3 * q : ℕ) : ℤ) = (b : ℤ) - 2 := by push_cast; omega
        rw [ea1, eb1] at h1
        rw [ea2, eb1] at h2
        unfold scnt
        rw [ind_eq_one.2 h1, ind_eq_one.2 h2]; omega
      · have haq : a = 2 * q + 2 := by omega
        have hq1 : 1 ≤ q := by omega
        refine ⟨M * W - 5 + (q - 1), by omega, Or.inl ?_⟩
        have h := wave2 (m := m) (M := M) (k := 0) (r := q - 1) hm hM (by omega)
        have ea : ((2 * (q - 1) + 2 : ℕ) : ℤ) = (a : ℤ) - 2 := by push_cast; omega
        have eb : ((8 * 0 + 2 + 3 * (q - 1) : ℕ) : ℤ) = (b : ℤ) - 3 := by push_cast; omega
        rwa [ea, eb] at h
  · rcases Nat.even_or_odd' a with ⟨j, rfl | rfl⟩
    · have hj2 : 2 ≤ j := by omega
      set d := b - 3 * j
      have hbd : b = 3 * j + d := by omega
      rcases Nat.even_or_odd' d with ⟨k, hd | hd⟩
      · refine ⟨M * W - 1 + (j - 1), by omega, Or.inl ?_⟩
        have h := wave0a (m := m) (M := M) (k := k) (r := j - 1) hM (by omega)
        have ea : ((2 * (j - 1) : ℕ) : ℤ) = ((2 * j : ℕ) : ℤ) - 2 := by push_cast; omega
        have eb : ((2 * k + 3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) - 3 := by push_cast; omega
        rwa [ea, eb] at h
      · have hdmod : d % 4 = 1 ∨ d % 8 = 7 ∨ d % 8 = 3 := by omega
        rcases hdmod with h1 | h7 | h3
        · set k' := d / 4
          refine ⟨M * W - 3 + (j - 1), by omega, Or.inr ?_⟩
          have h1w := wave1 (m := m) (M := M) (k := k' + 1) (r := j - 1) hm hM (by omega)
          have h2w := wave1 (m := m) (M := M) (k := k') (r := j - 1) hm hM (by omega)
          have ea : ((2 * (j - 1) + 1 : ℕ) : ℤ) = ((2 * j : ℕ) : ℤ) - 1 := by push_cast; omega
          have eb1 : ((4 * (k' + 1) + 3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) := by push_cast; omega
          have eb2 : ((4 * k' + 3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) - 4 := by push_cast; omega
          rw [ea, eb1] at h1w
          rw [ea, eb2] at h2w
          unfold scnt
          rw [ind_eq_one.2 h1w, ind_eq_one.2 h2w]; omega
        · set k' := d / 8
          refine ⟨M * W - 5 + (j - 2), by omega, Or.inl ?_⟩
          have h := wave2 (m := m) (M := M) (k := k' + 1) (r := j - 2) hm hM (by omega)
          have ea : ((2 * (j - 2) + 2 : ℕ) : ℤ) = ((2 * j : ℕ) : ℤ) - 2 := by push_cast; omega
          have eb : ((8 * (k' + 1) + 2 + 3 * (j - 2) : ℕ) : ℤ) = (b : ℤ) - 3 := by push_cast; omega
          rwa [ea, eb] at h
        · have hj3 : 3 ≤ j := by
            by_contra hlt
            have hj2' : j = 2 := by omega
            exact hnotdead ⟨by omega, by omega⟩
          set k' := d / 8
          refine ⟨M * W - 3 + (j - 3), by omega, Or.inr ?_⟩
          have h1w := wave3 (m := m) (M := M) (j := 2 * k' + 2) (r := j - 3) hm hM (by omega)
          have h2w := wave3 (m := m) (M := M) (j := 2 * k' + 1) (r := j - 3) hm hM (by omega)
          have ea : ((2 * (j - 3) + 3 : ℕ) : ℤ) = ((2 * j : ℕ) : ℤ) - 3 := by push_cast; omega
          have eb1 : ((4 * (2 * k' + 2) + 2 + 3 * (j - 3) : ℕ) : ℤ) = (b : ℤ) - 2 := by push_cast; omega
          have eb2 : ((4 * (2 * k' + 1) + 2 + 3 * (j - 3) : ℕ) : ℤ) = (b : ℤ) - 6 := by push_cast; omega
          rw [ea, eb1] at h1w
          rw [ea, eb2] at h2w
          unfold scnt
          rw [ind_eq_one.2 h1w, ind_eq_one.2 h2w]; omega
    · have hj1 : 1 ≤ j := by omega
      set d := b - 3 * j
      have hbd : b = 3 * j + d := by omega
      by_cases hd0 : d = 0
      · refine ⟨M * W - 1 + (j - 1), by omega, Or.inl ?_⟩
        have h := wave0b (m := m) (M := M) (a0 := 1) (r := j - 1) hM (by omega)
        have ea : ((1 + 2 * (j - 1) : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) - 2 := by push_cast; omega
        have eb : ((3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) - 3 := by push_cast; omega
        rwa [ea, eb] at h
      · by_cases hd1 : d = 1
        · refine ⟨M * W - 1 + (j - 1), by omega, Or.inr ?_⟩
          have h1w := wave0b (m := m) (M := M) (a0 := 2) (r := j - 1) hM (by omega)
          have h2w := wave0a (m := m) (M := M) (k := 1) (r := j - 1) hM (by omega)
          have ea1 : ((2 + 2 * (j - 1) : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
          have eb1 : ((3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) - 4 := by push_cast; omega
          have ea2 : ((2 * (j - 1) : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) - 3 := by push_cast; omega
          have eb2 : ((2 * 1 + 3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) - 2 := by push_cast; omega
          rw [ea1, eb1] at h1w
          rw [ea2, eb2] at h2w
          unfold scnt
          rw [ind_eq_one.2 h1w, ind_eq_one.2 h2w]; omega
        · by_cases hd2 : d = 2
          · refine ⟨M * W - 1 + j, by omega, Or.inr ?_⟩
            have h1w := wave0a (m := m) (M := M) (k := 1) (r := j) hM (by omega)
            have h2w := wave0b (m := m) (M := M) (a0 := 1) (r := j) hM (by omega)
            have ea1 : ((2 * j : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
            have eb1 : ((2 * 1 + 3 * j : ℕ) : ℤ) = (b : ℤ) := by push_cast; omega
            have ea2 : ((1 + 2 * j : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) := by push_cast; omega
            have eb2 : ((3 * j : ℕ) : ℤ) = (b : ℤ) - 2 := by push_cast; omega
            rw [ea1, eb1] at h1w
            rw [ea2, eb2] at h2w
            unfold scnt
            rw [ind_eq_one.2 h1w, ind_eq_one.2 h2w]; omega
          · rcases Nat.even_or_odd' d with ⟨k, hd | hd⟩
            · refine ⟨M * W - 1 + j, by omega, Or.inr ?_⟩
              have h1w := wave0a (m := m) (M := M) (k := k) (r := j) hM (by omega)
              have h2w := wave0a (m := m) (M := M) (k := k - 2) (r := j) hM (by omega)
              have ea : ((2 * j : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
              have eb1 : ((2 * k + 3 * j : ℕ) : ℤ) = (b : ℤ) := by push_cast; omega
              have eb2 : ((2 * (k - 2) + 3 * j : ℕ) : ℤ) = (b : ℤ) - 4 := by push_cast; omega
              rw [ea, eb1] at h1w
              rw [ea, eb2] at h2w
              unfold scnt
              rw [ind_eq_one.2 h1w, ind_eq_one.2 h2w]; omega
            · refine ⟨M * W - 1 + (j - 1), by omega, Or.inr ?_⟩
              have h1w := wave0a (m := m) (M := M) (k := k + 1) (r := j - 1) hM (by omega)
              have h2w := wave0a (m := m) (M := M) (k := k - 1) (r := j - 1) hM (by omega)
              have ea : ((2 * (j - 1) : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) - 3 := by push_cast; omega
              have eb1 : ((2 * (k + 1) + 3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) - 2 := by push_cast; omega
              have eb2 : ((2 * (k - 1) + 3 * (j - 1) : ℕ) : ℤ) = (b : ℤ) - 6 := by push_cast; omega
              rw [ea, eb1] at h1w
              rw [ea, eb2] at h2w
              unfold scnt
              rw [ind_eq_one.2 h1w, ind_eq_one.2 h2w]; omega

/-! ### Reset-to-periodicity lemma and strong induction -/

private def InputsPer (W T0 : ℕ) (a b : ℤ) : Prop :=
  ∀ t : ℕ, T0 ≤ t →
    (P (t + W) (a - 2) (b - 3) ↔ P t (a - 2) (b - 3)) ∧
    (P (t + W) (a - 1) b ↔ P t (a - 1) b) ∧
    (P (t + W) a (b - 2) ↔ P t a (b - 2)) ∧
    (P (t + W) (a - 3) (b - 2) ↔ P t (a - 3) (b - 2)) ∧
    (P (t + W) (a - 1) (b - 4) ↔ P t (a - 1) (b - 4)) ∧
    (P (t + W) (a - 4) (b - 4) ↔ P t (a - 4) (b - 4)) ∧
    (P (t + W) (a - 3) (b - 6) ↔ P t (a - 3) (b - 6)) ∧
    (P (t + W) (a - 4) (b - 6) ↔ P t (a - 4) (b - 6))

private lemma scnt_per {W T0 t : ℕ} {a b : ℤ} (h : InputsPer W T0 a b) (ht : T0 ≤ t) :
    scnt (t + W) a b = scnt t a b := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := h t ht
  unfold scnt
  rw [ind_congr h1, ind_congr h2, ind_congr h3, ind_congr h4,
      ind_congr h5, ind_congr h6, ind_congr h7]

private lemma reset_periodic {W T0 t0 : ℕ} {a b : ℤ}
    (hin : InputsPer W T0 a b) (ht0 : T0 ≤ t0)
    (hres : P t0 (a - 2) (b - 3) ∨ 2 ≤ scnt t0 a b) :
    ∀ t : ℕ, t0 + 1 ≤ t → (P (t + W) a b ↔ P t a b) := by
  have hbase : P (t0 + 1 + W) a b ↔ P (t0 + 1) a b := by
    rw [show t0 + 1 + W = (t0 + W) + 1 by omega]
    have hp_eq := (hin t0 ht0).1
    have hs_eq := scnt_per hin ht0
    rcases hres with hp | hs
    · exact ⟨fun _ => P_succ_of_p hp, fun _ => P_succ_of_p (hp_eq.2 hp)⟩
    · by_cases hp : P t0 (a - 2) (b - 3)
      · exact ⟨fun _ => P_succ_of_p hp, fun _ => P_succ_of_p (hp_eq.2 hp)⟩
      · have hpW : ¬ P (t0 + W) (a - 2) (b - 3) := fun h => hp (hp_eq.1 h)
        have hf1 : ¬ P (t0 + 1) a b := P_succ_eq_false_of_scnt_ge_two hp hs
        have hf2 : ¬ P ((t0 + W) + 1) a b := P_succ_eq_false_of_scnt_ge_two hpW (by omega)
        exact ⟨fun h => absurd h hf2, fun h => absurd h hf1⟩
  have hshift : ∀ k : ℕ, P (t0 + 1 + k + W) a b ↔ P (t0 + 1 + k) a b := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hstep_t : T0 ≤ t0 + 1 + k := by omega
      rw [show t0 + 1 + (k + 1) + W = (t0 + 1 + k + W) + 1 by omega,
          show t0 + 1 + (k + 1) = (t0 + 1 + k) + 1 by omega,
          P_succ, P_succ, (hin _ hstep_t).1, scnt_per hin hstep_t, ind_congr ih]
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = t0 + 1 + k := ⟨t - (t0 + 1), by omega⟩
  exact hshift k

private lemma cell_periodic {m : ℕ} (hm : 3 ≤ m) :
    ∀ s : ℕ, ∀ a b : ℕ, a + b = s → a < 2 ^ m → b < 2 ^ (m + 1) →
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (P (t + 2 ^ m) (a : ℤ) (b : ℤ) ↔ P t (a : ℤ) (b : ℤ)) := by
  have hW8 : 8 ≤ 2 ^ m := two_pow_ge_eight hm
  have h2W : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpow2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hab ha hb
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨0, fun t _ => ?_⟩
      simp only [Nat.cast_zero]
      rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
      · rw [P_row0_even, P_row0_even]; exact B2_add_pow_two m t k (by omega)
      · exact ⟨fun h => absurd h (P_row0_odd _ _), fun h => absurd h (P_row0_odd _ _)⟩
    · by_cases ha1 : a = 1
      · subst ha1
        refine ⟨0, fun t _ => ?_⟩
        simp only [Nat.cast_one]
        by_cases h4 : b % 4 = 0
        · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k := ⟨b / 4, by omega⟩
          rw [P_row1_4k, P_row1_4k]
          have hm2 : (t + 2 ^ m) % 2 = t % 2 := by omega
          have hd2 : (t + 2 ^ m + 1) / 2 = (t + 1) / 2 + 2 ^ (m - 1) := by omega
          rw [hm2, hd2, B2_add_pow_two (m - 1) _ k (by omega)]
        · exact ⟨fun h => absurd h (P_row1_not_4 _ _ h4), fun h => absurd h (P_row1_not_4 _ _ h4)⟩
      · by_cases ha2 : a = 2
        · subst ha2
          by_cases hb0 : b = 0
          · subst hb0
            refine ⟨0, fun t _ => ?_⟩
            simp only [Nat.cast_zero]
            rw [P_col0, P_col0]; exact B2_add_pow_two m t 2 (by omega)
          · by_cases hb1 : b = 1
            · subst hb1
              refine ⟨0, fun t _ => ?_⟩
              simp only [Nat.cast_one]
              exact ⟨fun h => absurd h (P_col1 _ _), fun h => absurd h (P_col1 _ _)⟩
            · rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
              · refine ⟨0, fun t _ => ?_⟩
                simp only [Nat.cast_ofNat]
                have hmod : (2 * j) % 8 = 0 ∨ (2 * j) % 8 = 2 ∨ (2 * j) % 8 = 4 ∨ (2 * j) % 8 = 6 := by omega
                rcases hmod with h0 | h2 | h4 | h6
                · obtain ⟨k, hk⟩ : ∃ k, 2 * j = 8 * k := ⟨j / 4, by omega⟩
                  rw [hk, P_row2_8k, P_row2_8k]
                  have hm4 : (t + 2 ^ m) % 4 = t % 4 := by omega
                  have hd4 : (t + 2 ^ m) / 4 + 1 = (t / 4 + 1) + 2 ^ (m - 2) := by omega
                  rw [hm4, hd4, B2_add_pow_two (m - 2) _ k (by omega)]
                · obtain ⟨k, hk⟩ : ∃ k, 2 * j = 8 * k + 2 := ⟨j / 4, by omega⟩
                  rw [hk, P_row2_8k2, P_row2_8k2]
                  have hm4 : (t + 2 ^ m) % 4 = t % 4 := by omega
                  have hd4 : (t + 2 ^ m + 1) / 4 = (t + 1) / 4 + 2 ^ (m - 2) := by omega
                  rw [hm4, hd4, B2_add_pow_two (m - 2) _ k (by omega)]
                · obtain ⟨k, hk⟩ : ∃ k, 2 * j = 8 * k + 4 := ⟨j / 4, by omega⟩
                  rw [hk]
                  exact ⟨fun h => absurd h (P_row2_8k4 _ _), fun h => absurd h (P_row2_8k4 _ _)⟩
                · obtain ⟨k, hk⟩ : ∃ k, 2 * j = 8 * k + 6 := ⟨j / 4, by omega⟩
                  rw [hk]
                  exact ⟨fun h => absurd h (P_row2_8k6 _ _), fun h => absurd h (P_row2_8k6 _ _)⟩
              · refine ⟨1, fun t ht => ?_⟩
                simp only [Nat.cast_ofNat]
                have hj1 : 1 ≤ j := by omega
                rw [P_row2_odd _ j hj1, P_row2_odd _ j hj1]
                have hsub : t + 2 ^ m - 1 = (t - 1) + 2 ^ m := by omega
                have hge1 : 1 ≤ t + 2 ^ m := by omega
                simp only [hge1, ht, true_and, hsub]
                exact B2_add_pow_two m (t - 1) (j - 1) (by omega)
        · by_cases hb0 : b = 0
          · subst hb0
            refine ⟨0, fun t _ => ?_⟩
            simp only [Nat.cast_zero]
            rw [P_col0, P_col0]; exact B2_add_pow_two m t a ha
          · by_cases hb1 : b = 1
            · subst hb1
              refine ⟨0, fun t _ => ?_⟩
              simp only [Nat.cast_one]
              exact ⟨fun h => absurd h (P_col1 _ _), fun h => absurd h (P_col1 _ _)⟩
            · by_cases hdead : a = 4 ∧ b % 8 = 1
              · obtain ⟨rfl, hb8⟩ := hdead
                obtain ⟨k, rfl⟩ : ∃ k, b = 8 * k + 1 := ⟨b / 8, by omega⟩
                refine ⟨0, fun t _ => ?_⟩
                simp only [Nat.cast_ofNat]
                exact ⟨fun h => absurd h (P_row4_8k1 _ _), fun h => absurd h (P_row4_8k1 _ _)⟩
              · have sub_per : ∀ a' b' : ℤ, a' ≤ (a : ℤ) → b' ≤ (b : ℤ) → a' + b' < (a : ℤ) + (b : ℤ) →
                    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (P (t + 2 ^ m) a' b' ↔ P t a' b') := by
                  intro a' b' ha' hb' hlt
                  by_cases hnn : 0 ≤ a' ∧ 0 ≤ b'
                  · obtain ⟨ha0', hb0'⟩ := hnn
                    lift a' to ℕ using ha0'
                    lift b' to ℕ using hb0'
                    exact ih (a' + b') (by omega) a' b' rfl (by omega) (by omega)
                  · refine ⟨0, fun t _ => ?_⟩
                    have hneg : a' < 0 ∨ b' < 0 := by omega
                    exact ⟨fun h => absurd h (P_neg hneg), fun h => absurd h (P_neg hneg)⟩
                obtain ⟨T1, hT1⟩ := sub_per ((a : ℤ) - 2) ((b : ℤ) - 3) (by omega) (by omega) (by omega)
                obtain ⟨T2, hT2⟩ := sub_per ((a : ℤ) - 1) (b : ℤ) (by omega) (by omega) (by omega)
                obtain ⟨T3, hT3⟩ := sub_per (a : ℤ) ((b : ℤ) - 2) (by omega) (by omega) (by omega)
                obtain ⟨T4, hT4⟩ := sub_per ((a : ℤ) - 3) ((b : ℤ) - 2) (by omega) (by omega) (by omega)
                obtain ⟨T5, hT5⟩ := sub_per ((a : ℤ) - 1) ((b : ℤ) - 4) (by omega) (by omega) (by omega)
                obtain ⟨T6, hT6⟩ := sub_per ((a : ℤ) - 4) ((b : ℤ) - 4) (by omega) (by omega) (by omega)
                obtain ⟨T7, hT7⟩ := sub_per ((a : ℤ) - 3) ((b : ℤ) - 6) (by omega) (by omega) (by omega)
                obtain ⟨T8, hT8⟩ := sub_per ((a : ℤ) - 4) ((b : ℤ) - 6) (by omega) (by omega) (by omega)
                set T0 := max T1 (max T2 (max T3 (max T4 (max T5 (max T6 (max T7 T8))))))
                have hin : InputsPer (2 ^ m) T0 (a : ℤ) (b : ℤ) := fun t ht =>
                  ⟨hT1 t (by omega), hT2 t (by omega), hT3 t (by omega), hT4 t (by omega),
                   hT5 t (by omega), hT6 t (by omega), hT7 t (by omega), hT8 t (by omega)⟩
                obtain ⟨t0, ht0, hres⟩ := universal_reset hm (by omega) ha (by omega) hb hdead
                exact ⟨t0 + 1, reset_periodic hin ht0 hres⟩

private lemma box_periodic {m : ℕ} (hm : 3 ≤ m) :
    ∀ A : ℕ, A ≤ 2 ^ m →
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ a b : ℕ, a < A → b < 2 ^ (m + 1) →
        (P (t + 2 ^ m) (a : ℤ) (b : ℤ) ↔ P t (a : ℤ) (b : ℤ)) := by
  have row_periodic : ∀ a : ℕ, a < 2 ^ m → ∀ B : ℕ, B ≤ 2 ^ (m + 1) →
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ b : ℕ, b < B →
        (P (t + 2 ^ m) (a : ℤ) (b : ℤ) ↔ P t (a : ℤ) (b : ℤ)) := by
    intro a ha B
    induction B with
    | zero => intro _; exact ⟨0, fun _ _ _ hb => by omega⟩
    | succ B ih =>
      intro hB
      obtain ⟨T1, hT1⟩ := ih (by omega)
      obtain ⟨T2, hT2⟩ := cell_periodic hm (a + B) a B rfl ha (by omega)
      refine ⟨max T1 T2, fun t ht b hb => ?_⟩
      by_cases hlt : b < B
      · exact hT1 t (by omega) b hlt
      · have hbe : b = B := by omega
        subst hbe; exact hT2 t (by omega)
  intro A
  induction A with
  | zero => intro _; exact ⟨0, fun _ _ _ _ ha => by omega⟩
  | succ A ih =>
    intro hA
    obtain ⟨T1, hT1⟩ := ih (by omega)
    obtain ⟨T2, hT2⟩ := row_periodic A (by omega) (2 ^ (m + 1)) le_rfl
    refine ⟨max T1 T2, fun t ht a b ha hb => ?_⟩
    by_cases hlt : a < A
    · exact hT1 t (by omega) a b hlt hb
    · have hae : a = A := by omega
      subst hae; exact hT2 t (by omega) b hb

end A322051H1Proof

theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R2_H2_R1.H1 := by
  intro m hm
  exact A322051H1Proof.box_periodic hm (2 ^ m) le_rfl

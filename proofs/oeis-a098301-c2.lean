import OMAStatements.S_oeis_a098301_c2

namespace OMA.P_oeis_a098301_c2

open OMA.S_oeis_a098301_c2

/-- x + y√3 = (2 + √3)^n. -/
private def u : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => (2 * (u n).1 + 3 * (u n).2, (u n).1 + 2 * (u n).2)

private abbrev x (n : ℕ) : ℕ := (u n).1
private abbrev y (n : ℕ) : ℕ := (u n).2

private lemma xs (n : ℕ) : x (n + 1) = 2 * x n + 3 * y n := rfl
private lemma ys (n : ℕ) : y (n + 1) = x n + 2 * y n := rfl

private lemma pell (n : ℕ) : x n * x n = 3 * (y n * y n) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xs, ys]; nlinarith

private lemma x_pos (n : ℕ) : 0 < x n := by
  have := pell n
  by_contra h
  have h0 : x n = 0 := by omega
  rw [h0] at this
  omega

private lemma y_mono : StrictMono y := strictMono_nat_of_lt_succ fun n => by
  rw [ys]; have := x_pos n; omega

private lemma x_mono : StrictMono x := strictMono_nat_of_lt_succ fun n => by
  rw [xs]; have := x_pos n; omega

/-- Every solution of x² = 3y² + 1 is one of these. -/
private lemma solve : ∀ b a : ℕ, a * a = 3 * (b * b) + 1 → ∃ n, a = x n ∧ b = y n := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a h
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine ⟨0, ?_, rfl⟩
      change a = 1
      nlinarith
    · have h1 : b < a := by nlinarith
      have h2 : a ≤ 2 * b := by nlinarith
      have h3 : 3 * b ≤ 2 * a := by nlinarith
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
      have e : d * d = 3 * (c * c) + 1 := by
        zify at h hc hd ⊢
        have hc' : (c : ℤ) = 2 * b - a := by linarith
        have hd' : (d : ℤ) = 2 * a - 3 * b := by linarith
        rw [hc', hd']
        linear_combination h
      obtain ⟨n, hn1, hn2⟩ := ih c (by omega) d e
      refine ⟨n + 1, ?_, ?_⟩
      · rw [xs, ← hn1, ← hn2]; omega
      · rw [ys, ← hn1, ← hn2]; omega

private lemma double (n : ℕ) :
    x (2 * n) = x n * x n + 3 * (y n * y n) ∧ y (2 * n) = 2 * (x n * y n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    constructor
    · rw [xs (2 * n + 1), xs (2 * n), ys (2 * n), ih.1, ih.2, xs n, ys n]; ring
    · rw [ys (2 * n + 1), xs (2 * n), ys (2 * n), ih.1, ih.2, xs n, ys n]; ring

private lemma parity (n : ℕ) : y n % 2 = n % 2 ∧ x n % 2 = (n + 1) % 2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => rw [xs, ys]; omega

private lemma xy_even (n : ℕ) : 2 ∣ x n * y n := by
  have := parity n
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  · exact Dvd.dvd.mul_left (by omega) _
  · exact Dvd.dvd.mul_right (by omega) _

private lemma x_mod (n : ℕ) : x n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xs]
    split_ifs at ih ⊢ <;> omega

/-- A strictly increasing enumeration of a set is the one given by `Nat.nth`. -/
private lemma nth_eq {P : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (h : ∀ k, P k ↔ ∃ n, f n = k) (n : ℕ) : Nat.nth P n = f n := by
  have hs : {k | P k} = Set.range f := by ext k; exact h k
  have hi : ({k | P k}).Infinite := by
    rw [hs]; exact Set.infinite_range_of_injective hf.injective
  have := (StrictMono.range_inj (Nat.nth_strictMono hi) hf).mp
    ((Nat.range_nth_of_infinite hi).trans hs)
  rw [this]

private lemma termA (k : ℕ) : IsA007654 k ↔ ∃ n, 3 * (y n * y n) = k := by
  constructor
  · rintro ⟨⟨c, hc⟩, s, hs⟩
    rw [hc, Nat.mul_div_cancel_left _ (by norm_num)] at hs
    subst hs
    obtain ⟨j, h1, h2⟩ := solve (4 * s) (2 * k + 1) (by nlinarith)
    have hp := (parity j).1
    obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
    refine ⟨i, ?_⟩
    have := (double i).1
    have := pell i
    omega
  · rintro ⟨n, rfl⟩
    obtain ⟨c, hc⟩ := xy_even n
    have e : 3 * (y n * y n) * (3 * (y n * y n) + 1) = 12 * (c * c) := by
      rw [← pell n]
      calc 3 * (y n * y n) * (x n * x n) = 3 * ((x n * y n) * (x n * y n)) := by ring
        _ = 12 * (c * c) := by rw [hc]; ring
    refine ⟨⟨_, e⟩, c, ?_⟩
    rw [e, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma valA (n : ℕ) : 2 * A007655 (n + 1) = x n * y n := by
  have h : A007654 (n + 1) = 3 * (y n * y n) := by
    refine nth_eq (f := fun n => 3 * (y n * y n)) ?_ termA n
    intro i j hij
    have := y_mono hij
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_self_lt_mul_self this) (by norm_num)
  obtain ⟨c, hc⟩ := xy_even n
  have e : 3 * (y n * y n) * (3 * (y n * y n) + 1) = 12 * (c * c) := by
    rw [← pell n]
    calc 3 * (y n * y n) * (x n * x n) = 3 * ((x n * y n) * (x n * y n)) := by ring
      _ = 12 * (c * c) := by rw [hc]; ring
  rw [A007655, h, e, Nat.mul_div_cancel_left _ (by norm_num), Nat.sqrt_eq, hc]

private lemma odd_index (i : ℕ) :
    x (2 * i + 1) + 1 = 3 * ((x i + y i) * (x i + y i)) := by
  rw [xs, (double i).1, (double i).2]
  have := pell i
  nlinarith

private lemma termB (m : ℕ) : IsA046184 m ↔ ∃ n, (x n + y n) * (x n + y n) = m := by
  constructor
  · rintro ⟨h1, s, hs⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [show 3 * (t + 1) - 2 = 3 * t + 1 by omega] at hs
    obtain ⟨j, h2, _⟩ := solve s (3 * t + 2) (by nlinarith)
    have hm := x_mod j
    have hj : j % 2 = 1 := by
      by_contra hc
      rw [if_pos (by omega)] at hm
      omega
    obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
    have := odd_index i
    exact ⟨i, by omega⟩
  · rintro ⟨n, rfl⟩
    have hx := x_pos n
    have h1 : 1 ≤ (x n + y n) * (x n + y n) := Nat.mul_pos (by omega) (by omega)
    refine ⟨h1, y (2 * n + 1), ?_⟩
    have ho := odd_index n
    have hp := pell (2 * n + 1)
    generalize (x n + y n) * (x n + y n) = m at *
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have hx2 : x (2 * n + 1) = 3 * t + 2 := by omega
    rw [hx2] at hp
    rw [show 3 * (t + 1) - 2 = 3 * t + 1 by omega]
    nlinarith

private lemma valB (n : ℕ) : A046184 (n + 1) = (x n + y n) * (x n + y n) := by
  refine nth_eq (f := fun n => (x n + y n) * (x n + y n)) ?_ termB n
  intro i j hij
  have h1 := y_mono hij
  have h2 := x_mono hij
  exact Nat.mul_self_lt_mul_self (by omega)

/-- There is no nonzero solution of s² = 3t². -/
private lemma no_root : ∀ t s : ℕ, s * s = 3 * (t * t) → t = 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro s h
    have h1 : 3 ∣ s := (Nat.prime_three.dvd_mul.mp ⟨_, h⟩).elim id id
    obtain ⟨p, rfl⟩ := h1
    have h2 : t * t = 3 * (p * p) := by nlinarith
    have h3 : 3 ∣ t := (Nat.prime_three.dvd_mul.mp ⟨_, h2⟩).elim id id
    obtain ⟨q, rfl⟩ := h3
    by_contra hc
    have := ih q (by omega) p (by nlinarith)
    omega

private def f : ℕ → ℕ
  | 0 => 0
  | n + 1 => x n * x n

private lemma termC (k : ℕ) : IsA055793 k ↔ ∃ n, f n = k := by
  constructor
  · rintro ⟨⟨s, rfl⟩, t, ht⟩
    have hd := Nat.div_add_mod (s * s) 3
    rw [ht] at hd
    have hm : s * s % 3 = 0 ∨ s * s % 3 = 1 := by
      rw [Nat.mul_mod]
      rcases (by omega : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2) with h | h | h <;> simp [h]
    rcases hm with h | h
    · rw [h, add_zero] at hd
      have := no_root t s hd.symm
      subst this
      have h0 : s = 0 := by simpa using hd
      subst h0
      exact ⟨0, rfl⟩
    · rw [h] at hd
      obtain ⟨n, h1, _⟩ := solve t s hd.symm
      exact ⟨n + 1, by rw [f, h1]⟩
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact ⟨⟨0, rfl⟩, 0, rfl⟩
    | succ n =>
      refine ⟨⟨x n, rfl⟩, y n, ?_⟩
      rw [f, pell n]
      omega

private lemma valC (n : ℕ) : A055793 (n + 2) = x n * x n := by
  refine nth_eq (f := f) ?_ termC (n + 1)
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero => exact Nat.mul_pos (x_pos 0) (x_pos 0)
  | succ n => exact Nat.mul_self_lt_mul_self (x_mono (Nat.lt_succ_self n))

private lemma cheb (n : ℕ) : (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 7 = 6 * (y n * y n : ℤ) + 1 ∧
    (Polynomial.Chebyshev.T ℤ ((n + 1 : ℕ) : ℤ)).eval 7 = 6 * (y (n + 1) * y (n + 1) : ℤ) + 1 := by
  induction n with
  | zero =>
    have h0 : y 0 = 0 := rfl
    have h1 : y (0 + 1) = 1 := rfl
    constructor
    · rw [h0]; simp
    · rw [h1]; norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h : ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have i2 := ih.2
    rw [h1] at i2
    rw [h, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [ih.1, i2]
    have hp : (x n * x n : ℤ) = 3 * (y n * y n) + 1 := by exact_mod_cast pell n
    have e1 : (y (n + 1) : ℤ) = x n + 2 * y n := by exact_mod_cast ys n
    have e2 : (y (n + 1 + 1) : ℤ) = 2 * x n + 3 * y n + 2 * (x n + 2 * y n) := by
      rw [ys, xs, ys]; push_cast; ring
    rw [e1, e2]
    linear_combination (-12 : ℤ) * hp

private lemma valD (n : ℕ) : a n = y n * y n := by
  rw [a, (cheb n).1, add_sub_cancel_right, Int.mul_ediv_cancel_left _ (by norm_num)]

end OMA.P_oeis_a098301_c2

open OMA.P_oeis_a098301_c2 OMA.S_oeis_a098301_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a098301_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := valA (k + 1)
  rw [valB, valC, valD]
  zify at h1
  rw [xs, ys] at *
  push_cast at h1 ⊢
  linear_combination 2 * h1

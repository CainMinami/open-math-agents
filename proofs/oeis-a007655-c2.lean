import OMAStatements.S_oeis_a007655_c2


namespace OMA007655
open OMA.S_oeis_a007655_c2 Pell

/-- The solutions of `X ^ 2 = 3 * Y ^ 2 + 1` are Mathlib's Pell sequences for `a = 2`. -/
lemma pel (n : ℕ) : xn one_lt_two n ^ 2 = 3 * yn one_lt_two n ^ 2 + 1 := by
  have h : _ - 3 * _ * _ = 1 := pell_eq one_lt_two n
  rw [mul_assoc, ← sq, ← sq] at h
  omega

lemma sol {X Y : ℕ} (h : X ^ 2 = 3 * Y ^ 2 + 1) :
    ∃ n, X = xn one_lt_two n ∧ Y = yn one_lt_two n :=
  eq_pell _ (show _ - 3 * _ * _ = 1 by rw [mul_assoc, ← sq, ← sq]; omega)

lemma dbl (n : ℕ) : xn one_lt_two (n + n) = 6 * yn one_lt_two n ^ 2 + 1 := by
  have h : _ = _ + 3 * _ * _ := xn_add one_lt_two n n
  linarith [pel n]

lemma nth_eq {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f) (h : ∀ n, p n ↔ ∃ m, f m = n) :
    Nat.nth p = f := by
  have e : {n | p n} = Set.range f := Set.ext h
  have hi : {n | p n}.Infinite := e ▸ Set.infinite_range_of_injective hf.injective
  exact ((Nat.nth_strictMono hi).range_inj hf).1 ((Nat.range_nth_of_infinite hi).trans e)

/-- `x * y` is even, and half of it squares to `k * (k + 1) / 12` for `k = 3 * y ^ 2`. -/
lemma key (j : ℕ) : ∃ z, xn one_lt_two j * yn one_lt_two j = 2 * z ∧
    3 * yn one_lt_two j ^ 2 * (3 * yn one_lt_two j ^ 2 + 1) = 12 * (z * z) := by
  have h : Even (3 * yn one_lt_two j ^ 2 * xn one_lt_two j ^ 2) := by
    rw [pel]; exact Nat.even_mul_succ_self _
  simp [Nat.even_mul, Nat.even_pow, show ¬Even 3 by decide] at h
  obtain ⟨z, hz⟩ := even_iff_two_dvd.1 (Nat.even_mul.2 h.symm)
  exact ⟨z, hz, by rw [← pel, mul_assoc, ← mul_pow, mul_comm (yn _ _), hz]; ring⟩

lemma is54 (k : ℕ) : IsA007654 k ↔ ∃ j, 3 * yn one_lt_two j ^ 2 = k := by
  constructor
  · rintro ⟨h1, m, hm⟩
    have h2 := Nat.mul_div_cancel' h1
    rw [hm] at h2
    obtain ⟨i, h3, h4⟩ := sol (X := 2 * k + 1) (Y := 4 * m) (by nlinarith)
    obtain ⟨j, rfl⟩ : Even i := Nat.even_iff.2 (by
      have : _ % 2 = i % 2 := yn_modEq_two one_lt_two i
      omega)
    rw [dbl] at h3
    exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨z, -, h⟩ := key j
    exact ⟨⟨_, h⟩, z, by omega⟩

lemma val55 (n : ℕ) : 4 * A007655 (n + 1) = 2 * (xn one_lt_two n * yn one_lt_two n) := by
  have h1 : A007654 (n + 1) = 3 * yn one_lt_two n ^ 2 :=
    congrFun (nth_eq (f := fun j => 3 * yn one_lt_two j ^ 2) (fun _ _ h =>
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (strictMono_y _ h) two_ne_zero) three_pos)
      is54) n
  obtain ⟨z, hz, h⟩ := key n
  rw [A007655, h1, h, Nat.mul_div_cancel_left _ (by norm_num), Nat.sqrt_eq, hz]
  ring

lemma is84 (m : ℕ) : IsA046184 m ↔ ∃ j, (xn one_lt_two j + yn one_lt_two j) ^ 2 = m := by
  constructor
  · rintro ⟨h1, q, hq⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [show 3 * (r + 1) - 2 = 3 * r + 1 by omega] at hq
    obtain ⟨i, h3, -⟩ := sol (X := 3 * r + 2) (Y := q) (by nlinarith)
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i <;> rw [two_mul] at h3
    · rw [dbl] at h3
      omega
    · have h : _ = _ * 2 + 3 * _ := xn_succ one_lt_two (j + j)
      rw [h, dbl, yn_add] at h3
      exact ⟨j, by nlinarith [pel j]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨Nat.one_le_pow _ _ (Nat.add_pos_left (x_pos _ j) _),
      (xn one_lt_two j + yn one_lt_two j) * (xn one_lt_two j + 3 * yn one_lt_two j), ?_⟩
    rw [Nat.sub_eq_of_eq_add (show _ = (xn one_lt_two j + 3 * yn one_lt_two j) ^ 2 + 2 by
      nlinarith [pel j])]
    ring

lemma val84 (n : ℕ) : A046184 (n + 1) = (xn one_lt_two n + yn one_lt_two n) ^ 2 :=
  congrFun (nth_eq (f := fun j => (xn one_lt_two j + yn one_lt_two j) ^ 2) (fun _ _ h =>
    Nat.pow_lt_pow_left (add_lt_add (strictMono_x _ h) (strictMono_y _ h)) two_ne_zero) is84) n

def g : ℕ → ℕ
  | 0 => 0
  | n + 1 => xn one_lt_two n ^ 2

lemma is93 (k : ℕ) : IsA055793 k ↔ ∃ j, g j = k := by
  constructor
  · rintro ⟨⟨s, rfl⟩, t, ht⟩
    have h1 : s * s % 3 < 2 := Nat.mul_mod s s 3 ▸
      (by decide : ∀ r < 3, r * r % 3 < 2) _ (Nat.mod_lt _ three_pos)
    obtain h1 | h1 : s * s % 3 = 0 ∨ s * s % 3 = 1 := by omega
    · have h2 : s * s = 3 * (t * t) := by omega
      obtain rfl : t = 0 := by
        by_contra h
        obtain ⟨c, rfl⟩ : t ∣ s :=
          (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨3, by rw [sq, sq, h2, mul_comm]⟩
        exact Nat.prime_three.prime.not_isSquare ⟨c,
          Nat.eq_of_mul_eq_mul_left (show 0 < t * t by positivity) (by linarith)⟩
      exact ⟨0, h2.symm⟩
    · obtain ⟨n, h3, -⟩ := sol (X := s) (Y := t) (by rw [sq, sq]; omega)
      exact ⟨n + 1, by rw [h3, g, sq]⟩
  · rintro ⟨_ | n, rfl⟩
    · exact ⟨⟨0, rfl⟩, 0, rfl⟩
    · exact ⟨⟨_, sq _⟩, yn one_lt_two n, by rw [g, pel, ← sq]; omega⟩

lemma val93 (n : ℕ) : A055793 (n + 2) = xn one_lt_two n ^ 2 :=
  congrFun (nth_eq (f := g) (strictMono_nat_of_lt_succ fun
    | 0 => Nat.one_pos
    | m + 1 => Nat.pow_lt_pow_left (strictMono_x _ m.lt_succ_self) two_ne_zero) is93) (n + 1)

/-- `T_n(2)` is the `x` sequence. -/
lemma cheb (n : ℕ) : (Polynomial.Chebyshev.T ℤ n).eval 2 = xn one_lt_two n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h1 h2 =>
    have h : (xn one_lt_two (n + 2) : ℤ) + xn one_lt_two n = 4 * xn one_lt_two (n + 1) := by
      exact_mod_cast xn_succ_succ one_lt_two n
    push_cast at h2
    simp [Polynomial.Chebyshev.T_add_two, h1, h2, -xn_succ]
    omega

/-- `T_n(7) = T_n(T_2(2)) = T_{2n}(2)`. -/
lemma val_a (n : ℕ) : A098301 n = (yn one_lt_two n : ℤ) ^ 2 := by
  have h : (Polynomial.Chebyshev.T ℤ n).eval 7 = xn one_lt_two (n + n) := by
    rw [← cheb, Nat.cast_add, ← mul_two, Polynomial.Chebyshev.T_mul, Polynomial.eval_comp]
    norm_num [Polynomial.Chebyshev.T_two]
  rw [A098301, h, dbl]
  push_cast
  omega

end OMA007655

open OMA.S_oeis_a007655_c2 OMA007655 Pell in
theorem OMA.solution : type_of% @OMA.S_oeis_a007655_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 4 * (A007655 (k + 1 + 1) : ℤ) =
      2 * (xn one_lt_two (k + 1) * yn one_lt_two (k + 1)) := by
    exact_mod_cast val55 (k + 1)
  have e : xn one_lt_two (k + 1) = _ * 2 + 3 * _ := xn_succ one_lt_two k
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, val84, val93, val_a, e, yn_succ]
    push_cast
    ring
  · rw [h1, val84, val93, val_a]
    push_cast
    ring
  · rw [h1, val_a, two_mul (k + 1), yn_add _ (k + 1)]
    push_cast
    ring

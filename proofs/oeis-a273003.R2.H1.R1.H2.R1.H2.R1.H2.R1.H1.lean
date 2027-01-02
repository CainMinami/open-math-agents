import OMAReductions.R_oeis_a273003_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
For every even `n` with `2620 < n ≤ 5240` the last eight decimal digits of `Nat.fib n`
contain an ascent: there is a digit position `j ≤ 7` (counted from the right) whose digit is
strictly larger than the digit to its left. A kernel check below verifies this for all 1310
even `n` (an eight-way disjunction per `n`), using a binary-recursive `fibGo` whose value is
proved equal to `Nat.fib`. Since `Nat.digits 10 (Nat.fib n)` is the list of digits from the
right, `IsDescendingDigits` would force those two digits to be non-decreasing from right to
left, so it fails.
-/

open OMA.S_oeis_a273003

namespace Aux

private def fibGo : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 1)
  | f + 1, n =>
    if n ≤ 1 then (n, 1)
    else
      let p := fibGo f (n / 2)
      if n % 2 = 0 then (p.1 * (2 * p.2 - p.1), p.1 ^ 2 + p.2 ^ 2)
      else (p.1 ^ 2 + p.2 ^ 2, p.2 * (2 * p.1 + p.2))

private lemma fibGo_step_even (m : ℕ) :
    (Nat.fib m * (2 * Nat.fib (m + 1) - Nat.fib m),
      Nat.fib m ^ 2 + Nat.fib (m + 1) ^ 2) = (Nat.fib (2 * m), Nat.fib (2 * m + 1)) := by
  rw [Nat.fib_two_mul, Nat.fib_two_mul_add_one, add_comm (Nat.fib m ^ 2)]

private lemma fibGo_step_odd (m : ℕ) :
    (Nat.fib m ^ 2 + Nat.fib (m + 1) ^ 2,
      Nat.fib (m + 1) * (2 * Nat.fib m + Nat.fib (m + 1))) =
    (Nat.fib (2 * m + 1), Nat.fib (2 * m + 2)) := by
  have h3 : Nat.fib (2 * m + 2) = Nat.fib (m + 1) * (2 * Nat.fib m + Nat.fib (m + 1)) := by
    have h := Nat.fib_two_mul (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 from by ring] at h
    have hf : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    rw [h, hf]
    have hsub : 2 * (Nat.fib m + Nat.fib (m + 1)) - Nat.fib (m + 1) =
        2 * Nat.fib m + Nat.fib (m + 1) := by omega
    rw [hsub]
  rw [Nat.fib_two_mul_add_one, h3, add_comm (Nat.fib (m + 1) ^ 2)]

private lemma fibGo_eq : ∀ (f n : ℕ), n < 2 ^ (f + 1) → fibGo f n = (Nat.fib n, Nat.fib (n + 1)) := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have hn2 : n < 2 := by simpa using hn
    interval_cases n
    · simp [fibGo]
    · simp [fibGo]
  | succ f ih =>
    intro n hn
    have hpow : 2 ^ (f + 2) = 2 ^ (f + 1) * 2 := by rw [pow_succ]
    rw [hpow] at hn
    by_cases hle : n ≤ 1
    · have h1 : fibGo (f + 1) n = (n, 1) := by simp [fibGo, hle]
      rw [h1]
      interval_cases n <;> simp
    · have h2 : fibGo (f + 1) n =
        (let p := fibGo f (n / 2)
         if n % 2 = 0 then (p.1 * (2 * p.2 - p.1), p.1 ^ 2 + p.2 ^ 2)
         else (p.1 ^ 2 + p.2 ^ 2, p.2 * (2 * p.1 + p.2))) := by
        simp [fibGo, hle]
      have hb : n / 2 < 2 ^ (f + 1) := by omega
      rw [h2, ih (n / 2) hb]
      dsimp only
      have hpar := Nat.mod_two_eq_zero_or_one n
      rcases hpar with h0 | h1
      · rw [if_pos h0]
        rw [fibGo_step_even (n / 2)]
        have hm : 2 * (n / 2) = n := by omega
        rw [hm]
      · rw [if_neg (by omega)]
        rw [fibGo_step_odd (n / 2)]
        have hm : 2 * (n / 2) + 1 = n := by omega
        have hm2 : 2 * (n / 2) + 2 = n + 1 := by omega
        rw [hm, hm2]

private def okRow (n : ℕ) : Bool :=
  let F := (fibGo 13 n).1
  decide (F / 10 ^ 0 % 10 > F / 10 ^ 1 % 10) || decide (F / 10 ^ 1 % 10 > F / 10 ^ 2 % 10) ||
    decide (F / 10 ^ 2 % 10 > F / 10 ^ 3 % 10) || decide (F / 10 ^ 3 % 10 > F / 10 ^ 4 % 10) ||
    decide (F / 10 ^ 4 % 10 > F / 10 ^ 5 % 10) || decide (F / 10 ^ 5 % 10 > F / 10 ^ 6 % 10) ||
    decide (F / 10 ^ 6 % 10 > F / 10 ^ 7 % 10) || decide (F / 10 ^ 7 % 10 > F / 10 ^ 8 % 10)

set_option maxRecDepth 4000 in
private lemma chk : ∀ i : Fin 1310, okRow (2622 + 2 * i.val) = true := by
  decide +kernel

private lemma digits_head_mem {K : ℕ} (hK : 0 < K) : K % 10 ∈ Nat.digits 10 K := by
  rw [Nat.digits_def' (by decide) hK]
  simp

private lemma unfold_digits {M : ℕ} (h : 10 ≤ M) :
    Nat.digits 10 M = M % 10 :: Nat.digits 10 (M / 10) :=
  Nat.digits_def' (by decide) (by omega)

private lemma peel {N : ℕ} (h : (Nat.digits 10 N).Pairwise (fun a b : ℕ => a ≤ b)) :
    ∀ k, 10 ≤ N / 10 ^ k → (Nat.digits 10 (N / 10 ^ k)).Pairwise (fun a b : ℕ => a ≤ b) := by
  intro k
  induction k with
  | zero => intro _; simpa using h
  | succ k ih =>
    intro hk
    have hdiv : N / 10 ^ (k + 1) = N / 10 ^ k / 10 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hdiv] at hk
    have hdm := Nat.div_add_mod (N / 10 ^ k) 10
    have hk' : 10 ≤ N / 10 ^ k := by omega
    have hP := ih hk'
    have hu := unfold_digits hk'
    rw [hu] at hP
    have h2 := (List.pairwise_cons.mp hP).2
    rw [hdiv]
    exact h2

private lemma not_desc {N j : ℕ} (hbig : 10 ≤ N / 10 ^ j)
    (h : N / 10 ^ j % 10 > N / 10 ^ (j + 1) % 10) : ¬ IsDescendingDigits N := by
  intro hdesc
  have h1 : (Nat.digits 10 N).Pairwise (fun a b : ℕ => a ≤ b) := by
    rw [IsDescendingDigits] at hdesc
    have h2 := (List.pairwise_reverse (l := Nat.digits 10 N)
      (R := fun a b : ℕ => b ≤ a)).mp hdesc
    simpa using h2
  have hP := peel h1 j hbig
  set M := N / 10 ^ j with hM
  have hMd : Nat.digits 10 M = M % 10 :: Nat.digits 10 (M / 10) := unfold_digits hbig
  have hcons : (M % 10 :: Nat.digits 10 (M / 10)).Pairwise (fun a b : ℕ => a ≤ b) := by
    rw [← hMd]; exact hP
  have hle : M % 10 ≤ (M / 10) % 10 := by
    have hmem : (M / 10) % 10 ∈ Nat.digits 10 (M / 10) :=
      digits_head_mem (K := M / 10) (by omega)
    exact (List.pairwise_cons.mp hcons).1 _ hmem
  have hMeq : M / 10 = N / 10 ^ (j + 1) := by
    rw [hM, pow_succ, Nat.div_div_eq_div_mul]
  omega

end Aux

theorem OMA.solution :
    OMA.R_oeis_a273003_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hev
  obtain ⟨k, rfl⟩ := hev
  have hfb : (Aux.fibGo 13 (k + k)).1 = Nat.fib (k + k) := by
    rw [Aux.fibGo_eq 13 (k + k) (by norm_num; omega)]
  have hrow := Aux.chk ⟨k - 1311, by omega⟩
  rw [show 2622 + 2 * (k - 1311) = k + k from by omega] at hrow
  unfold Aux.okRow at hrow
  dsimp only at hrow
  rw [hfb] at hrow
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hrow
  have hbig : (10 ^ 9 : ℕ) ≤ Nat.fib (k + k) := by
    have h1 : (10 ^ 9 : ℕ) ≤ Nat.fib 50 := by decide
    exact le_trans h1 (Nat.fib_mono (by omega))
  rcases hrow with h | h | h | h | h | h | h | h
  · refine Aux.not_desc (j := 0) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 0)]
      exact le_trans (by norm_num) hbig
    · simpa using h
  · refine Aux.not_desc (j := 1) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 1)]
      exact le_trans (by norm_num) hbig
    · simpa using h
  · refine Aux.not_desc (j := 2) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 2)]
      exact le_trans (by norm_num) hbig
    · simpa using h
  · refine Aux.not_desc (j := 3) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 3)]
      exact le_trans (by norm_num) hbig
    · simpa using h
  · refine Aux.not_desc (j := 4) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 4)]
      exact le_trans (by norm_num) hbig
    · simpa using h
  · refine Aux.not_desc (j := 5) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 5)]
      exact le_trans (by norm_num) hbig
    · simpa using h
  · refine Aux.not_desc (j := 6) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 6)]
      exact le_trans (by norm_num) hbig
    · simpa using h
  · refine Aux.not_desc (j := 7) ?_ ?_
    · rw [Nat.le_div_iff_mul_le (by decide : 0 < 10 ^ 7)]
      exact le_trans (by norm_num) hbig
    · simpa using h

import OMAStatements.S_oeis_a217738
-- Credit: @LordMike. Shortened from the proof by @julianibarz.
-- Further shortening by @sashaMSU. Keep the original family 5 F_n² / 2.
-- The two congruences use F_(n-1) as the common multiplier.

open Nat OMA.S_oeis_a217738

private lemma reflectFib {a b : ℕ} (ha : 3 ≤ a)
    (h : fib a ∣ fib b) : a ∣ b := by
  have he : fib (a.gcd b) = fib a := by rw [fib_gcd, gcd_eq_left h]
  by_cases e : a.gcd b = a
  · exact e ▸ Nat.gcd_dvd_right a b
  have hl := gcd_le_left b (by omega : 0 < a)
  have ht := fib_lt_fib_succ (n := a-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at ht
  exact False.elim ((fib_mono (show a.gcd b ≤ a-1 by omega)).not_gt (he.symm ▸ ht))

-- In the addition formula the second coordinate is needed only modulo F_n.
private lemma liftFib (t m : ℕ) (h : fib (t+1) ∣ m) :
    fib (t+1)^2 ∣ fib (m*(t+1)) := by
  let n := t+1
  have hm (r : ℕ) : fib (r*n+1) ≡ fib t^r [MOD fib n] ∧
      fib (r*n) ≡ r * fib t^(r-1) * fib n [MOD fib n^2] := by
    induction r with
    | zero => simp [ModEq]
    | succ r ih =>
      rw [succ_mul]
      constructor
      · rw [fib_add, pow_succ]
        have e : fib (n+1) ≡ fib t [MOD fib n] := by
          change fib (t+2) ≡ fib t [MOD fib (t+1)]
          rw [fib_add_two]
          simp [ModEq]
        simpa using (modEq_zero_iff_dvd.mpr (dvd_mul_left (fib n) (fib (r*n)))).add
          (ih.1.mul e)
      · rw [show r*n+n = r*n+t+1 by unfold n; omega, fib_add, sq]
        have e := (ih.2.mul_right (fib t)).add (by
          rw [sq]; exact ih.1.mul_right' (fib n) :
          fib (r*n+1)*fib n ≡ fib t^r*fib n [MOD fib n^2])
        rw [sq] at e
        convert e using 1
        cases r with
        | zero => simp
        | succ r => simp only [Nat.succ_sub_one]; ring
  exact modEq_zero_iff_dvd.mp ((hm m).2.trans (modEq_zero_iff_dvd.mpr (by
    rw [sq]; exact mul_dvd_mul_right (h.trans (dvd_mul_right _ _)) _)))

private lemma lucas (n : ℕ) (hn : Even n) :
    2 * fib (2*n+1) - fib (2*n) = 5 * fib n^2 + 2 := by
  have cas (r : ℕ) : (fib (r+1) : ℤ)^2 - fib (r+1) * (fib r : ℤ) - (fib r : ℤ)^2 =
      (-1 : ℤ)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [fib_add_two, pow_succ (-1 : ℤ)]
      push_cast
      linear_combination -ih
  have e := cas n
  rw [hn.neg_one_pow] at e
  have h := fib_le_fib_succ (n := n)
  rw [fib_two_mul_add_one, fib_two_mul]
  have h' : fib n * (2 * fib (n+1) - fib n) + (5 * fib n^2 + 2) =
      2 * (fib (n+1)^2 + fib n^2) := by
    zify [show fib n ≤ 2*fib (n+1) by omega]
    linarith
  omega

private lemma scaleFib (t : ℕ) : 2 * (12 * 2^t) ∣ fib (12 * 2^t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 12 * 2^(t+1) = 2 * (12 * 2^t) by ring, fib_two_mul,
      ← mul_assoc, mul_right_comm]
    have : 2 ∣ fib (12 * 2^t) := (dvd_mul_right _ _).trans ih
    exact mul_dvd_mul ih (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a217738.main := by
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro t
    let n := 12 * 2^t
    have hn : t < n := by unfold n; have := Nat.lt_two_pow_self (n := t); omega
    obtain ⟨q, hq⟩ : 2*n ∣ fib n := scaleFib t
    let k := 5 * q * fib n * n
    have hk : 2*k = 5 * fib n^2 := by unfold k; rw [hq]; ring
    have hf : n ≤ fib n := le_of_dvd (fib_pos.mpr (by omega))
      ((dvd_mul_left n 2).trans ⟨q, hq⟩)
    have hkt : t < k := by nlinarith
    have hd : 4 ∣ fib n := by
      have e : 4 ∣ n := ⟨3*2^t, by unfold n; ring⟩
      exact e.trans ((dvd_mul_left _ _).trans ⟨q,hq⟩)
    have h4 : 4*n ∣ k := mul_dvd_mul_right (hd.trans (dvd_mul_left _ _)) _
    have h5 : 5 ∣ k := ⟨q * fib n * n, by unfold k; ring⟩
    refine ⟨k, ⟨by omega, (coprime_self_add_right.mpr (coprime_one_right k)).mul_dvd_of_dvd_of_dvd ?_ ?_⟩, hkt⟩
    -- First prove k | F_k by lifting F_n and treating the factor 5 separately.
    · have hsq : fib n^2 ∣ fib k := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        unfold k
        rw [hu]
        exact liftFib _ _ (dvd_mul_left _ _)
      have hc : Coprime 5 (fib n^2) := by
        apply Coprime.pow_right
        apply prime_five.coprime_iff_not_dvd.mpr
        intro h
        have hn5 := reflectFib (a := 5) (b := n) (by decide)
          (by rwa [show fib 5 = 5 by decide])
        rcases prime_five.dvd_mul.mp hn5 with e | e
        · norm_num at e
        · have := prime_five.dvd_of_dvd_pow e; omega
      have hh := isDvdSequence_fib 5 k h5
      rw [show fib 5 = 5 by decide] at hh
      exact (dvd_mul_left k 2).trans (hk.symm ▸ hc.mul_dvd_of_dvd_of_dvd hh hsq)
    -- The Lucas factor at 2n equals 2(k+1), and 4n divides k.
    · apply dvd_trans _ (isDvdSequence_fib _ _ h4)
      rw [show 4*n = 2*(2*n) by ring, fib_two_mul, lucas n (by unfold n; exact ⟨6*2^t,by ring⟩),
        ← hk, show 2*k+2 = 2*(k+1) by ring]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · rintro k ⟨_, h⟩
    have he : 2 ∣ k * (k+1) := by
      rcases (show 2 ∣ k ∨ 2 ∣ k+1 by omega) with e | e
      · exact dvd_mul_of_dvd_left e _
      · exact dvd_mul_of_dvd_right e _
    have h3 := reflectFib (b := k) (a := 3) (by decide) (by rw [show fib 3 = 2 by decide]; exact he.trans h)
    have h4 := reflectFib (b := k) (a := 4) (by decide) (by
      rw [show fib 4 = 3 by decide]; exact h3.trans ((dvd_mul_right _ _).trans h))
    omega

import OMAReductions.R_oeis_a343973_R1_H1_R1
-- Step oeis-a343973.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a343973.R1.H1.R1
-- Credit: @absane

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

def qs (m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | _ + 1, 0 => 0
  | k + 1, a + 1 => qs m k (a.succ * a.succ % m)

theorem qs_t (m k a : ℕ) : qs m k a % m = a ^ 2 ^ k % m := by
  induction k generalizing a with
  | zero => simp [qs]
  | succ k ih =>
    cases a with
    | zero => simp [qs]
    | succ a => rw [qs, ih, ← Nat.pow_mod, ← pow_two, ← pow_mul, ← pow_succ']

def fq (r j : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 => qs m.succ j 8 % m.succ != r % m.succ

theorem fq_t (r j m : ℕ) (h : fq r j m = true) : qs m j 8 % m ≠ r % m := by
  cases m with
  | zero => simp [fq] at h
  | succ m => simpa [fq] using h

theorem cp (m : ℕ) (hp : m.Prime) (h : 6000 < m) : Nat.gcd m (Nat.factorial 6000) = 1 :=
  hp.coprime_iff_not_dvd.2 fun h' => by
    have := hp.dvd_factorial.1 h'
    omega

theorem fm (m : ℕ) (hp : m.Prime) (h : 2 < m) : 2 ^ (m - 1) % m = 1 % m := by
  have := Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
  rw [Nat.totient_prime hp] at this
  exact this

theorem ff (j : ℕ) (hp : (3 * 2 ^ j + 1).Prime) :
    qs (3 * 2 ^ j + 1) j 8 % (3 * 2 ^ j + 1) = 1 % (3 * 2 ^ j + 1) := by
  have := fm _ hp (by have := Nat.two_pow_pos j; omega)
  rw [Nat.add_sub_cancel] at this
  rw [qs_t, (by norm_num : 8 = 2 ^ 3), ← pow_mul]
  exact this

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a343973_R1_H1_R1.H1 := fun j h1 h2 hp hq => by
  have T : ∀ b < 50, fo (fun F => (List.range' (6 + 100 * b) 100).all (fo fun j =>
      Nat.blt 6000 (3 * 2 ^ j + 1) && Nat.blt 1 (Nat.gcd (3 * 2 ^ j + 1) F) ||
      Nat.blt 6000 (3 * 2 ^ (j + 1) + 1) && Nat.blt 1 (Nat.gcd (3 * 2 ^ (j + 1) + 1) F) ||
      fq 1 j (3 * 2 ^ j + 1) || fq 1 (j + 1) (3 * 2 ^ (j + 1) + 1))) (Nat.factorial 6000) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((j - 6) / 100) (by omega))) j
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at T
  rcases T with ((⟨a, T⟩ | ⟨a, T⟩) | T) | T
  · exact (lt_irrefl _ (T.trans_eq (cp _ hp a))).elim
  · exact (lt_irrefl _ (T.trans_eq (cp _ hq a))).elim
  · exact fq_t _ _ _ T (ff j hp)
  · exact fq_t _ _ _ T (ff (j + 1) hq)

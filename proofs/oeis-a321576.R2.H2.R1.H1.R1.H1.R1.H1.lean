import OMAReductions.R_oeis_a321576_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Parts of this file are adapted from the merged proof of oeis-a321576.R2.H2.R1.H1.R1.H2
-- by @ordinarybob: https://github.com/lefttosolve2/open-math-agents/pull/408221
-- That proof itself names:
--   Credit: @ordinarybob

/-!
Step `oeis-a321576.R2.H2.R1.H1.R1.H1.R1.H1` (band `p <= 75`).

Adapted from the proof of `oeis-a321576.R2.H2.R1.H1.R1.H2` (Credit: @ordinarybob):
`powMod`, its correctness, `nat_sub_one_dvd_pow_sub_one` and the gcd argument below
are his.

For a prime `p <= 75` and a prime `q != p` with `p*q | 2^p - 2` and `p*q | 2^q - 2`
(equivalently `q | 2^(p-1) - 1` and `p | 2^(q-1) - 1`) one needs a divisor `d` of
`2^(p*q) - 1` with `d` not `1` mod `p*q`.

* For the sixteen primes `p` of `witnesses` there is a divisor `a > 1` of `2^p - 1`
  with `gcd (a - 1) (2^(p-1) - 1) | 315 * p`.  Then `q | 315` (as `q != p`), so
  `q <= 7`, and `p*q | 2^q - 2` with `q in {3,5,7}` is killed by an explicit check.
* `p = 2` and `q = 2` are impossible outright.
* The remaining four primes `17, 19, 31, 61` have `2^p - 1` prime; the possible `q`
  (prime factors of `2^(p-1) - 1` with `p | 2^(q-1) - 1`) are read off from the
  complete factorisations of `2^16 - 1`, `2^18 - 1`, `2^30 - 1`, `2^60 - 1`, and for
  each such `(p, q)` an explicit divisor of `2^(p*q) - 1` is exhibited.
-/

private def powMod (b e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 =>
    let half := powMod b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * b) % m
termination_by e

private lemma powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e =>
      unfold powMod
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [ih _ hlt]
      set k := (e + 1) / 2
      have hsq : b ^ k % m * (b ^ k % m) % m = b ^ (2 * k) % m := by
        rw [← Nat.mul_mod, ← pow_add, ← two_mul]
      split_ifs with heven
      · dsimp only
        rw [hsq, show 2 * k = e + 1 by omega]
      · dsimp only
        rw [hsq, Nat.mod_mul_mod, ← pow_succ, show 2 * k + 1 = e + 1 by omega]

private lemma nat_sub_one_dvd_pow_sub_one (x n : ℕ) : x - 1 ∣ x ^ n - 1 := by
  cases x with
  | zero => cases n <;> simp
  | succ x =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨(x + 1) ^ n + k, ?_⟩
      have h1 : 1 ≤ (x + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos x)
      have h2 : (x + 1) ^ (n + 1) = (x + 1) ^ n * x + (x + 1) ^ n := by
        rw [pow_succ]
        ring
      have h3 : (x + 1) ^ (n + 1) - 1 = (x + 1) ^ n * x + ((x + 1) ^ n - 1) := by
        omega
      rw [h3, hk]
      ring

/-! ### the witness tables -/

/-- `(p, a)`: `a > 1` divides `2^p - 1` and `gcd (a-1) (2^(p-1)-1)` divides `315*p`. -/
private def witnesses : List (ℕ × ℕ) :=
  [(3, 7), (5, 31), (7, 127), (11, 23), (13, 8191), (23, 47), (29, 233), (37, 223),
   (41, 13367), (43, 431), (47, 2351), (53, 6361), (59, 179951), (67, 193707721),
   (71, 228479), (73, 439)]

private def checkWitnesses : Bool :=
  witnesses.all fun e =>
    1 < e.2 &&
    powMod 2 e.1 e.2 == 1 &&
    (315 * e.1) % Nat.gcd (e.2 - 1) (2 ^ (e.1 - 1) - 1) == 0

private lemma witnesses_ok : checkWitnesses = true := by decide +kernel

private def checkCover : Bool :=
  (List.range 76).all fun p =>
    p ≤ 2 || p == 17 || p == 19 || p == 31 || p == 61 ||
      witnesses.any (fun e => e.1 == p) ||
      (List.range p).any (fun d => 1 < d && p % d == 0)

private lemma cover_ok : checkCover = true := by decide +kernel

/-! ### small lemmas -/

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, q ∣ l.prod → ∃ r ∈ l, q ∣ r := by
  intro l
  induction l with
  | nil => intro h; simp at h; exact absurd h hq.ne_one
  | cons x xs ih =>
      intro h
      rw [List.prod_cons] at h
      rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h2
      · exact ⟨x, List.mem_cons_self, h1⟩
      · obtain ⟨r, hr, hd⟩ := ih h2
        exact ⟨r, List.mem_cons_of_mem x hr, hd⟩

private lemma prime_dvd_315_le_seven {q : ℕ} (hq : q.Prime) (hdvd : q ∣ 315) : q ≤ 7 := by
  have h1 : q ∣ 3 * (3 * (5 * 7)) := by simpa using hdvd
  rcases hq.dvd_mul.mp h1 with h | h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · rcases hq.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    · rcases hq.dvd_mul.mp h with h | h
      · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
      · exact Nat.le_of_dvd (by decide) h

/-- `d ∣ 2^(p*q) - 1` from a modular exponentiation in the kernel. -/
private lemma dvd_of_powMod {d p q : ℕ} (hd1 : 1 < d)
    (h : powMod 2 (p * q) d = 1) : d ∣ 2 ^ (p * q) - 1 := by
  rw [powMod_eq] at h
  have h1 : 2 ^ (p * q) % d = 1 := h
  have hX : 2 ^ (p * q) = d * (2 ^ (p * q) / d) + 1 := by
    conv_lhs => rw [← Nat.div_add_mod (2 ^ (p * q)) d]
    rw [h1]
  exact ⟨2 ^ (p * q) / d, by conv_lhs => rw [hX]; rw [Nat.add_sub_cancel]⟩

private lemma not_modEq_of_mod {d p q : ℕ} (hpq : 1 < p * q) (hd : 1 < d)
    (h : (d - 1) % (p * q) ≠ 0) : ¬ (d ≡ 1 [MOD p * q]) := by
  intro hc
  have h1 : d % (p * q) = 1 % (p * q) := hc
  rw [Nat.mod_eq_of_lt hpq] at h1
  have hdvd : p * q ∣ d - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mp (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hpq]; exact h1.symm)
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### the four Mersenne primes -/

private lemma mers17 {q : ℕ} (hq : q.Prime) (hne : q ≠ 17) (hd : q ∣ 2 ^ 16 - 1)
    (hp : 17 ∣ 2 ^ (q - 1) - 1) :
    ∃ d : ℕ, d ∣ 2 ^ (17 * q) - 1 ∧ ¬ (d ≡ 1 [MOD 17 * q]) := by
  have h65535 : (2:ℕ) ^ 16 - 1 = 3 * (5 * (17 * 257)) := by norm_num
  have hd' : q ∣ 3 * (5 * (17 * 257)) := by rwa [h65535] at hd
  rcases hq.dvd_mul.mp hd' with h | h
  · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
    exact absurd hp (by decide +kernel)
  · rcases hq.dvd_mul.mp h with h | h
    · rw [show q = 5 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
      exact absurd hp (by decide +kernel)
    · rcases hq.dvd_mul.mp h with h | h
      · rw [show q = 17 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hne
        exact absurd rfl hne
      · rw [show q = 257 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
        exact ⟨535006138814359,
          dvd_of_powMod (by decide) (by decide +kernel),
          not_modEq_of_mod (by decide) (by decide) (by decide)⟩

private lemma mers19 {q : ℕ} (hq : q.Prime) (hne : q ≠ 19) (hd : q ∣ 2 ^ 18 - 1)
    (hp : 19 ∣ 2 ^ (q - 1) - 1) :
    ∃ d : ℕ, d ∣ 2 ^ (19 * q) - 1 ∧ ¬ (d ≡ 1 [MOD 19 * q]) := by
  have h262143 : (2:ℕ) ^ 18 - 1 = 3 * (3 * (3 * (7 * (19 * 73)))) := by norm_num
  have hd' : q ∣ 3 * (3 * (3 * (7 * (19 * 73)))) := by rwa [h262143] at hd
  rcases hq.dvd_mul.mp hd' with h | h
  · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
    exact absurd hp (by decide +kernel)
  · rcases hq.dvd_mul.mp h with h | h
    · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
      exact absurd hp (by decide +kernel)
    · rcases hq.dvd_mul.mp h with h | h
      · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
        exact absurd hp (by decide +kernel)
      · rcases hq.dvd_mul.mp h with h | h
        · rw [show q = 7 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
          exact absurd hp (by decide +kernel)
        · rcases hq.dvd_mul.mp h with h | h
          · rw [show q = 19 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hne
            exact absurd rfl hne
          · rw [show q = 73 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
            exact ⟨439, dvd_of_powMod (by decide) (by decide +kernel),
              not_modEq_of_mod (by decide) (by decide) (by decide)⟩

private lemma mers31 {q : ℕ} (hq : q.Prime) (hne : q ≠ 31) (hd : q ∣ 2 ^ 30 - 1)
    (hp : 31 ∣ 2 ^ (q - 1) - 1) :
    ∃ d : ℕ, d ∣ 2 ^ (31 * q) - 1 ∧ ¬ (d ≡ 1 [MOD 31 * q]) := by
  have h30 : (2:ℕ) ^ 30 - 1 = 3 * (3 * (7 * (11 * (31 * (151 * 331))))) := by norm_num
  have hd' : q ∣ 3 * (3 * (7 * (11 * (31 * (151 * 331))))) := by rwa [h30] at hd
  rcases hq.dvd_mul.mp hd' with h | h
  · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
    exact absurd hp (by decide +kernel)
  · rcases hq.dvd_mul.mp h with h | h
    · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
      exact absurd hp (by decide +kernel)
    · rcases hq.dvd_mul.mp h with h | h
      · rw [show q = 7 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
        exact absurd hp (by decide +kernel)
      · rcases hq.dvd_mul.mp h with h | h
        · rw [show q = 11 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
          exact ⟨23, dvd_of_powMod (by decide) (by decide +kernel),
            not_modEq_of_mod (by decide) (by decide) (by decide)⟩
        · rcases hq.dvd_mul.mp h with h | h
          · rw [show q = 31 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hne
            exact absurd rfl hne
          · rcases hq.dvd_mul.mp h with h | h
            · rw [show q = 151 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
              exact ⟨18121, dvd_of_powMod (by decide) (by decide +kernel),
                not_modEq_of_mod (by decide) (by decide) (by decide)⟩
            · rw [show q = 331 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
              exact ⟨16937389168607, dvd_of_powMod (by decide) (by decide +kernel),
                not_modEq_of_mod (by decide) (by decide) (by decide)⟩

private lemma mers61 {q : ℕ} (hq : q.Prime) (hne : q ≠ 61) (hd : q ∣ 2 ^ 60 - 1)
    (hp : 61 ∣ 2 ^ (q - 1) - 1) :
    ∃ d : ℕ, d ∣ 2 ^ (61 * q) - 1 ∧ ¬ (d ≡ 1 [MOD 61 * q]) := by
  have h60 : (2:ℕ) ^ 60 - 1 = 3 * (3 * (5 * (5 * (7 * (11 * (13 * (31 * (41 * (61 * (151 * (331 * 1321))))))))))) := by
    norm_num
  have hd' : q ∣ 3 * (3 * (5 * (5 * (7 * (11 * (13 * (31 * (41 * (61 * (151 * (331 * 1321))))))))))) := by
    rwa [h60] at hd
  rcases hq.dvd_mul.mp hd' with h | h
  · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
    exact absurd hp (by decide +kernel)
  · rcases hq.dvd_mul.mp h with h | h
    · rw [show q = 3 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
      exact absurd hp (by decide +kernel)
    · rcases hq.dvd_mul.mp h with h | h
      · rw [show q = 5 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
        exact absurd hp (by decide +kernel)
      · rcases hq.dvd_mul.mp h with h | h
        · rw [show q = 5 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
          exact absurd hp (by decide +kernel)
        · rcases hq.dvd_mul.mp h with h | h
          · rw [show q = 7 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
            exact absurd hp (by decide +kernel)
          · rcases hq.dvd_mul.mp h with h | h
            · rw [show q = 11 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
              exact absurd hp (by decide +kernel)
            · rcases hq.dvd_mul.mp h with h | h
              · rw [show q = 13 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
                exact absurd hp (by decide +kernel)
              · rcases hq.dvd_mul.mp h with h | h
                · rw [show q = 31 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
                  exact absurd hp (by decide +kernel)
                · rcases hq.dvd_mul.mp h with h | h
                  · rw [show q = 41 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
                    exact absurd hp (by decide +kernel)
                  · rcases hq.dvd_mul.mp h with h | h
                    · rw [show q = 61 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hne
                      exact absurd rfl hne
                    · rcases hq.dvd_mul.mp h with h | h
                      · rw [show q = 151 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
                        exact absurd hp (by decide +kernel)
                      · rcases hq.dvd_mul.mp h with h | h
                        · rw [show q = 331 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h] at hp
                          exact absurd hp (by decide +kernel)
                        · rw [show q = 1321 from (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h]
                          exact ⟨7927, dvd_of_powMod (by decide) (by decide +kernel),
                            not_modEq_of_mod (by decide) (by decide) (by decide)⟩

/-! ### the main theorem -/

theorem OMA.solution : OMA.R_oeis_a321576_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro p q hp75 hp hq hpq hmp hmq
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h := hmp
    have hq2 := hq.two_le
    rw [Nat.ModEq, show (2:ℕ) ^ 2 - 1 = 3 by norm_num,
      Nat.mod_eq_of_lt (by omega : 3 < 2 * q), Nat.mod_eq_of_lt (by omega : 1 < 2 * q)] at h
    omega
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have h := hmq
    have hp2' := hp.two_le
    rw [Nat.ModEq, show (2:ℕ) ^ 2 - 1 = 3 by norm_num,
      Nat.mod_eq_of_lt (by omega : 3 < p * 2), Nat.mod_eq_of_lt (by omega : 1 < p * 2)] at h
    omega
  have hpq_dvd_2p : p * q ∣ 2 * (2 ^ (p - 1) - 1) := by
    have h2p_ge : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by have := hp.two_le; omega)
    have hdvd0 : p * q ∣ (2 ^ p - 1) - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmp.symm
    have heq : (2 ^ p - 1) - 1 = 2 * (2 ^ (p - 1) - 1) := by
      have hpowp : 2 ^ p = 2 * 2 ^ (p - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by have := hp.two_le; omega)]
      have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rwa [heq] at hdvd0
  have hq_dvd_2p1 : q ∣ 2 ^ (p - 1) - 1 := by
    have hq_dvd_mul : q ∣ 2 * (2 ^ (p - 1) - 1) := (dvd_mul_left q p).trans hpq_dvd_2p
    have hcop : Nat.Coprime q 2 :=
      hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hq.two_le; omega))
    exact hcop.dvd_of_dvd_mul_left hq_dvd_mul
  have hp_dvd_2q1 : p ∣ 2 ^ (q - 1) - 1 := by
    have h2q_ge : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq.pos
    have hdvd0 : p * q ∣ (2 ^ q - 1) - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmq.symm
    have heq : (2 ^ q - 1) - 1 = 2 * (2 ^ (q - 1) - 1) := by
      have hpowq : 2 ^ q = 2 * 2 ^ (q - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hq.pos]
      have hge1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [heq] at hdvd0
    have hp_dvd_mul : p ∣ 2 * (2 ^ (q - 1) - 1) := (dvd_mul_right p q).trans hdvd0
    have hp_gt2 : 2 < p := by have := hp.two_le; omega
    have hcop : Nat.Coprime p 2 :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp_gt2)
    exact hcop.dvd_of_dvd_mul_left hp_dvd_mul
  have hcov := List.all_eq_true.mp cover_ok p (List.mem_range.mpr (by omega : p < 76))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq,
    Bool.and_eq_true] at hcov
  rcases hcov with ((((((h2 | h17) | h19) | h31) | h61) | ⟨⟨p', a⟩, hm, hp'⟩) | ⟨d0, hdr, hd1, hdv⟩)
  · exact absurd (le_antisymm h2 hp.two_le) hp2
  · subst h17
    exact mers17 hq (by omega) (by simpa using hq_dvd_2p1) hp_dvd_2q1
  · subst h19
    exact mers19 hq (by omega) (by simpa using hq_dvd_2p1) hp_dvd_2q1
  · subst h31
    exact mers31 hq (by omega) (by simpa using hq_dvd_2p1) hp_dvd_2q1
  · subst h61
    exact mers61 hq (by omega) (by simpa using hq_dvd_2p1) hp_dvd_2q1
  · obtain ⟨a2, hm2⟩ : ∃ a2, (p, a2) ∈ witnesses := ⟨a, by rw [← hp']; exact hm⟩
    have hw := List.all_eq_true.mp witnesses_ok (p, a2) hm2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨ha1, hpow⟩, hgcd_dvd⟩ := hw
    rw [powMod_eq] at hpow
    have ha_dvd_mp : a2 ∣ 2 ^ p - 1 := by
      have hge : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
      exact (Nat.modEq_iff_dvd' hge).mp (show 1 ≡ 2 ^ p [MOD a2] by
        rw [Nat.ModEq, Nat.mod_eq_of_lt ha1, hpow])
    have ha_dvd_mpq : a2 ∣ 2 ^ (p * q) - 1 := by
      have hmul : 2 ^ p - 1 ∣ 2 ^ (p * q) - 1 := by
        rw [pow_mul]
        exact nat_sub_one_dvd_pow_sub_one (2 ^ p) q
      exact ha_dvd_mp.trans hmul
    refine ⟨a2, ha_dvd_mpq, ?_⟩
    intro hcong
    have hpq_dvd_a : p * q ∣ a2 - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp hcong.symm
    have hq_dvd_a : q ∣ a2 - 1 := (dvd_mul_left q p).trans hpq_dvd_a
    have hq_dvd_gcd : q ∣ Nat.gcd (a2 - 1) (2 ^ (p - 1) - 1) := Nat.dvd_gcd hq_dvd_a hq_dvd_2p1
    have hq_dvd_315p : q ∣ 315 * p := hq_dvd_gcd.trans (Nat.dvd_of_mod_eq_zero hgcd_dvd)
    have hq_dvd_315 : q ∣ 315 := by
      rcases hq.dvd_mul.mp hq_dvd_315p with h | h
      · exact h
      · exfalso
        rcases hp.eq_one_or_self_of_dvd q h with h1 | h2
        · exact hq.ne_one h1
        · exact hpq h2.symm
    have hq_le7 : q ≤ 7 := prime_dvd_315_le_seven hq hq_dvd_315
    have hqodd : Odd q := hq.odd_of_ne_two hq_ne2
    have hq3 : q = 3 ∨ q = 5 ∨ q = 7 := by
      have h1 := hq.two_le; obtain ⟨t, ht⟩ := hqodd; omega
    rcases hq3 with rfl | rfl | rfl
    · -- q = 3: 3*p | 2^3 - 2 = 6, so p <= 2
      exfalso
      have hd : p * 3 ∣ 2 ^ 3 - 2 := by
        have h0 : p * 3 ∣ (2 ^ 3 - 1) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmq.symm
        norm_num at h0 ⊢
        exact h0
      have hle : p * 3 ≤ 6 := Nat.le_of_dvd (by decide : 0 < 6) hd
      have hp3 := hp.two_le
      omega
    · -- q = 5: 5*p | 2^5 - 2 = 30, so p <= 6
      exfalso
      have hd : p * 5 ∣ 2 ^ 5 - 2 := by
        have h0 : p * 5 ∣ (2 ^ 5 - 1) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmq.symm
        norm_num at h0 ⊢
        exact h0
      have hle : p ≤ 6 := by
        have hle6 : p * 5 ≤ 30 := Nat.le_of_dvd (by decide : 0 < 30) hd
        omega
      have hp3 : 2 ≤ p := hp.two_le
      interval_cases p
      · exact hp2 rfl
      · exact absurd hmp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact hpq rfl
      · exact absurd hp (by decide +kernel)
    · -- q = 7: 7*p | 2^7 - 2 = 126, so p <= 18
      exfalso
      have hd : p * 7 ∣ 2 ^ 7 - 2 := by
        have h0 : p * 7 ∣ (2 ^ 7 - 1) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmq.symm
        norm_num at h0 ⊢
        exact h0
      have hle : p ≤ 18 := by
        have hle6 : p * 7 ≤ 126 := Nat.le_of_dvd (by decide : 0 < 126) hd
        omega
      have hp3 : 2 ≤ p := hp.two_le
      interval_cases p <;>
        first | exact hp2 rfl | exact absurd hp (by decide +kernel) | exact absurd hmp (by decide +kernel)
              | exact absurd hmq (by decide +kernel) | exact hpq rfl
  · -- composite p
    exfalso
    have hdlt : d0 < p := List.mem_range.mp hdr
    have hdv' : d0 ∣ p := Nat.dvd_of_mod_eq_zero hdv
    rcases hp.eq_one_or_self_of_dvd d0 hdv' with hh | hh <;> omega

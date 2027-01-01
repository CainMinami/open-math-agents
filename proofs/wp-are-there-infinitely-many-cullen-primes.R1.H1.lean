import OMAReductions.R_wp_are_there_infinitely_many_cullen_primes_R1
import Mathlib

private def strictNat (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private lemma strictNat_eq (n : ℕ) (f : ℕ → ℕ) : strictNat n f = f n := by
  cases n <;> rfl

private def sqMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % m
  | k + 1, x => strictNat ((x * x) % m) (sqMod m k)

private lemma sqMod_spec (m : ℕ) :
    ∀ k x : ℕ, ((sqMod m k x : ℕ) : ZMod m) = (x : ZMod m) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro x
    simp [sqMod, ZMod.natCast_mod]
  | succ k ih =>
    intro x
    simp only [sqMod, strictNat_eq]
    rw [ih, ZMod.natCast_mod]
    push_cast
    rw [pow_succ', pow_mul, sq]

private def sqMod140 (m x : ℕ) : ℕ :=
  strictNat (sqMod m 20 x) fun x1 =>
    strictNat (sqMod m 20 x1) fun x2 =>
      strictNat (sqMod m 20 x2) fun x3 =>
        strictNat (sqMod m 20 x3) fun x4 =>
          strictNat (sqMod m 20 x4) fun x5 =>
            strictNat (sqMod m 20 x5) fun x6 =>
              sqMod m 20 x6

private lemma sqMod140_spec (m x : ℕ) :
    ((sqMod140 m x : ℕ) : ZMod m) = (x : ZMod m) ^ (2 ^ 140) := by
  simp only [sqMod140, strictNat_eq, sqMod_spec, ← pow_mul]
  norm_num

private def sqMod141 (m x : ℕ) : ℕ :=
  strictNat (sqMod140 m x) fun y => (y * y) % m

private lemma sqMod141_spec (m x : ℕ) :
    ((sqMod141 m x : ℕ) : ZMod m) = (x : ZMod m) ^ (2 ^ 141) := by
  simp only [sqMod141, strictNat_eq, ZMod.natCast_mod]
  push_cast
  rw [sqMod140_spec, ← sq, ← pow_mul]
  norm_num

private def powModAcc (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | k + 1, base, exp, acc =>
    strictNat ((base * base) % m) fun b' =>
      strictNat (exp / 2) fun e' =>
        strictNat (if exp % 2 = 1 then (acc * base) % m else acc % m) fun a' =>
          powModAcc m k b' e' a'

private lemma powModAcc_spec (m : ℕ) :
    ∀ k base exp acc : ℕ, exp < 2 ^ k →
      ((powModAcc m k base exp acc : ℕ) : ZMod m) = (acc : ZMod m) * (base : ZMod m) ^ exp := by
  intro k
  induction k with
  | zero =>
    intro base exp acc hexp
    have h0 : exp = 0 := by omega
    subst h0
    simp [powModAcc, ZMod.natCast_mod]
  | succ k ih =>
    intro base exp acc hexp
    have hdiv : exp / 2 < 2 ^ k := by omega
    simp only [powModAcc, strictNat_eq]
    rw [ih _ _ _ hdiv]
    split_ifs with hmod
    · rw [ZMod.natCast_mod, ZMod.natCast_mod]
      push_cast
      have he : exp = 2 * (exp / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_mul, sq]
      ring
    · rw [ZMod.natCast_mod, ZMod.natCast_mod]
      push_cast
      have he : exp = 2 * (exp / 2) := by omega
      conv_rhs => rw [he, pow_mul, sq]

private def powMod (m k base exp : ℕ) : ℕ :=
  strictNat base fun b => powModAcc m k b exp 1

private lemma powMod_spec (m k base exp : ℕ) (he : exp < 2 ^ k) :
    ((powMod m k base exp : ℕ) : ZMod m) = (base : ZMod m) ^ exp := by
  simp only [powMod, strictNat_eq]
  simpa using powModAcc_spec m k base exp 1 he

private lemma prime_dvd_p_sub_one {q : ℕ} (hq : q.Prime) (hd : q ∣ 141 * 2 ^ 141) :
    q = 2 ∨ q = 3 ∨ q = 47 := by
  rcases hq.dvd_mul.mp hd with h141 | hpow
  · have h347 : q ∣ 3 * 47 := h141
    rcases hq.dvd_mul.mp h347 with h3 | h47
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h47))
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hpow))

private lemma zmod_ne_one_of_mod_ne {p r : ℕ} (hne : r % p ≠ 1 % p) : (r : ZMod p) ≠ 1 := by
  intro heq
  have h1 : (r : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  exact hne ((ZMod.natCast_eq_natCast_iff' r 1 p).mp h1)

private def p141 : ℕ := 393050634124102232869567034555427371542904833

private lemma cullen141_eq :
    OMA.S_wp_are_there_infinitely_many_cullen_primes.cullenNumber 141 = p141 := by
  unfold OMA.S_wp_are_there_infinitely_many_cullen_primes.cullenNumber p141
  norm_num

private lemma p141_sub_one : p141 - 1 = 141 * 2 ^ 141 := by
  unfold p141
  norm_num

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_cullen_primes_R1.H1 := by
  refine ⟨141, by decide, by decide, by decide, ?_⟩
  rw [cullen141_eq]
  have hpow2 :
      ((powMod p141 8 (sqMod140 p141 15) 141 : ℕ) : ZMod p141) =
        (15 : ZMod p141) ^ (141 * 2 ^ 140) := by
    rw [powMod_spec p141 8 _ 141 (by decide), sqMod140_spec, ← pow_mul, mul_comm, Nat.cast_ofNat]
  have hpow3 :
      ((powMod p141 6 (sqMod141 p141 15) 47 : ℕ) : ZMod p141) =
        (15 : ZMod p141) ^ (47 * 2 ^ 141) := by
    rw [powMod_spec p141 6 _ 47 (by decide), sqMod141_spec, ← pow_mul, mul_comm, Nat.cast_ofNat]
  have hpow47 :
      ((powMod p141 2 (sqMod141 p141 15) 3 : ℕ) : ZMod p141) =
        (15 : ZMod p141) ^ (3 * 2 ^ 141) := by
    rw [powMod_spec p141 2 _ 3 (by decide), sqMod141_spec, ← pow_mul, mul_comm, Nat.cast_ofNat]
  have hpow_full :
      ((powMod p141 2 (powMod p141 8 (sqMod140 p141 15) 141) 2 : ℕ) : ZMod p141) =
        (15 : ZMod p141) ^ (p141 - 1) := by
    rw [powMod_spec p141 2 _ 2 (by decide), hpow2, ← pow_mul, p141_sub_one]
    congr 1
  have ha : (15 : ZMod p141) ^ (p141 - 1) = 1 := by
    have hval : powMod p141 2 (powMod p141 8 (sqMod140 p141 15) 141) 2 = 1 := by decide
    rw [← hpow_full, hval, Nat.cast_one]
  refine lucas_primality p141 (15 : ZMod p141) ha ?_
  intro q hq hd
  rw [p141_sub_one] at hd ⊢
  rcases prime_dvd_p_sub_one hq hd with rfl | rfl | rfl
  · have hdiv : 141 * 2 ^ 141 / 2 = 141 * 2 ^ 140 := by norm_num
    rw [hdiv, ← hpow2]
    exact zmod_ne_one_of_mod_ne (by decide)
  · have hdiv : 141 * 2 ^ 141 / 3 = 47 * 2 ^ 141 := by norm_num
    rw [hdiv, ← hpow3]
    exact zmod_ne_one_of_mod_ne (by decide)
  · have hdiv : 141 * 2 ^ 141 / 47 = 3 * 2 ^ 141 := by norm_num
    rw [hdiv, ← hpow47]
    exact zmod_ne_one_of_mod_ne (by decide)

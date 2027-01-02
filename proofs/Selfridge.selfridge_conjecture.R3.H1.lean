import OMAReductions.R_Selfridge_selfridge_conjecture_R3

/-
Proof of H1 of Selfridge.selfridge_conjecture.R3:
Prime-power Wieferich and Wall-Sun-Sun obstruction for Selfridge's PSW conjecture.
For any prime `p` and `k ≥ 2`, if `IsSelfridge (p ^ k)` holds:
1. `k` must be odd (since even `k` makes `p ^ k` a square, contradicting `p ^ k ≡ ±2 (mod 5)`),
   `p` is odd, and `p % 5 = 2 ∨ p % 5 = 3`.
2. Wieferich lifting mod `p ^ 2`: writing `2 ^ (p - 1) = 1 + p * c` in `ZMod (p ^ 2)` and
   `p ^ k - 1 = (p - 1) * Q₁` with `Q₁ ≡ 1 (mod p)`, `(1 + p * c) ^ Q₁ = 1 + Q₁ * p * c = 1 + p * c`,
   forcing `p ^ 2 ∣ 2 ^ (p - 1) - 1`.
3. Fibonacci law of apparition via `QuadraticAlgebra (ZMod p) 5 0`: Freshman's Dream + Quadratic
   Reciprocity gives `F_p ≡ -1 (mod p)` and `F_{p + 1} ≡ 0 (mod p)`.
4. Wall-Sun-Sun lifting via `2 × 2` Fibonacci matrix `F_mat` over `ZMod (p ^ 2)`:
   `F_mat ^ (p + 1) = -1 + p • A`; for odd `k = 2m + 1`, `p ^ k + 1 = (p + 1) * Q₂` with
   `Odd Q₂` and `Q₂ ≡ 1 (mod p)`, giving `F_mat ^ (p ^ k + 1) = (-1 + p • A) ^ Q₂ = -1 + p • A`,
   whose `(0, 1)` entry forces `p ^ 2 ∣ (p + 1).fib`.
-/

open Selfridge

private def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

private lemma lucas_add_fib (n : ℕ) : lucas n + n.fib = 2 * (n + 1).fib := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 : lucas (m + 1) + (m + 1).fib = 2 * (m + 2).fib := ih (m + 1) (by omega)
      have h0 : lucas m + m.fib = 2 * (m + 1).fib := ih m (by omega)
      have hL : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
      have hF1 : (m + 2).fib = m.fib + (m + 1).fib := Nat.fib_add_two
      have hF2 : (m + 2 + 1).fib = (m + 1).fib + (m + 2).fib := Nat.fib_add_two
      omega

private lemma lucas_add_five_fib (n : ℕ) : lucas n + 5 * n.fib = 2 * lucas (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 : lucas (m + 1) + 5 * (m + 1).fib = 2 * lucas (m + 2) := ih (m + 1) (by omega)
      have h0 : lucas m + 5 * m.fib = 2 * lucas (m + 1) := ih m (by omega)
      have hL1 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
      have hL2 : lucas (m + 2 + 1) = lucas (m + 2) + lucas (m + 1) := rfl
      have hF1 : (m + 2).fib = m.fib + (m + 1).fib := Nat.fib_add_two
      omega

private lemma quad_one_add_omega_pow (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    (⟨1, 1⟩ : QuadraticAlgebra R 5 0) ^ n =
      ⟨(2 ^ (n - 1) * lucas n : ℕ), (2 ^ (n - 1) * n.fib : ℕ)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    simp [lucas, Nat.fib_one]
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ih]
    have hmul : (⟨(2 ^ m * lucas (m + 1) : ℕ), (2 ^ m * (m + 1).fib : ℕ)⟩ :
        QuadraticAlgebra R 5 0) * ⟨1, 1⟩ =
        ⟨((2 ^ m * lucas (m + 1) : ℕ) : R) + 5 * ((2 ^ m * (m + 1).fib : ℕ) : R),
         ((2 ^ m * lucas (m + 1) : ℕ) : R) + ((2 ^ m * (m + 1).fib : ℕ) : R)⟩ := by
      ext <;> simp
    rw [hmul]
    ext
    · dsimp only
      have hL := lucas_add_five_fib (m + 1)
      have heq : 2 ^ (m + 1) * lucas (m + 2) = 2 ^ m * lucas (m + 1) + 5 * (2 ^ m * (m + 1).fib) := by
        calc 2 ^ (m + 1) * lucas (m + 2)
            = 2 ^ m * (2 * lucas (m + 2)) := by rw [pow_succ]; ring
          _ = 2 ^ m * (lucas (m + 1) + 5 * (m + 1).fib) := by rw [← hL]
          _ = 2 ^ m * lucas (m + 1) + 5 * (2 ^ m * (m + 1).fib) := by ring
      rw [heq]
      push_cast
      ring
    · dsimp only
      have hF := lucas_add_fib (m + 1)
      have heq : 2 ^ (m + 1) * (m + 2).fib = 2 ^ m * lucas (m + 1) + 2 ^ m * (m + 1).fib := by
        calc 2 ^ (m + 1) * (m + 2).fib
            = 2 ^ m * (2 * (m + 2).fib) := by rw [pow_succ]; ring
          _ = 2 ^ m * (lucas (m + 1) + (m + 1).fib) := by rw [← hF]
          _ = 2 ^ m * lucas (m + 1) + 2 ^ m * (m + 1).fib := by ring
      rw [heq]
      push_cast
      ring

private lemma not_sq_two_mod5 : ∀ x : ZMod 5, (2 : ZMod 5) ≠ x * x := by decide
private lemma not_sq_three_mod5 : ∀ x : ZMod 5, (3 : ZMod 5) ≠ x * x := by decide

private lemma fib_mod_prime_of_mod_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp5 : p % 5 = 2 ∨ p % 5 = 3) :
    ((p.fib : ZMod p) = -1) ∧ (((p + 1).fib : ZMod p) = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd_p : p % 2 = 1 := by
    have := hp.odd_of_ne_two hp2
    obtain ⟨t, ht⟩ := this
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) h2dvd
    have := hp.two_le
    omega
  have : CharP (QuadraticAlgebra (ZMod p) 5 0) p := by
    constructor
    intro n
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro hdvd
      have h0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      ext
      · simpa using h0
      · simp
  have hpow_char : (⟨1, 1⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ p =
      ⟨1, (5 : ZMod p) ^ (p / 2)⟩ := by
    have hsplit : (⟨1, 1⟩ : QuadraticAlgebra (ZMod p) 5 0) =
        (⟨1, 0⟩ : QuadraticAlgebra (ZMod p) 5 0) + ⟨0, 1⟩ := by
      ext <;> simp
    rw [hsplit, add_pow_char]
    have h1p : (⟨1, 0⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ p = ⟨1, 0⟩ := by
      change (1 : QuadraticAlgebra (ZMod p) 5 0) ^ p = 1
      exact one_pow p
    have hsq : (⟨0, 1⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ 2 = ⟨5, 0⟩ := by
      rw [sq]
      ext <;> simp
    have h5pow : ∀ k : ℕ, (⟨5, 0⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ k = ⟨(5 : ZMod p) ^ k, 0⟩ := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        ext <;> simp
    have hwp : (⟨0, 1⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ p = ⟨0, (5 : ZMod p) ^ (p / 2)⟩ := by
      have hp_eq : p = 2 * (p / 2) + 1 := by omega
      calc (⟨0, 1⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ p
          = (⟨0, 1⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ (2 * (p / 2) + 1) := congrArg _ hp_eq
        _ = ((⟨0, 1⟩ : QuadraticAlgebra (ZMod p) 5 0) ^ 2) ^ (p / 2) * ⟨0, 1⟩ := by
            rw [pow_succ, pow_mul]
        _ = ⟨(5 : ZMod p) ^ (p / 2), 0⟩ * ⟨0, 1⟩ := by rw [hsq, h5pow]
        _ = ⟨0, (5 : ZMod p) ^ (p / 2)⟩ := by ext <;> simp
    rw [h1p, hwp]
    ext <;> simp
  have hpow_fib := quad_one_add_omega_pow (ZMod p) p (by have := hp.two_le; omega)
  have hre : ((2 ^ (p - 1) * lucas p : ℕ) : ZMod p) = 1 := by
    have h := congrArg QuadraticAlgebra.re (hpow_fib.symm.trans hpow_char)
    simpa using h
  have him : ((2 ^ (p - 1) * p.fib : ℕ) : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
    have h := congrArg QuadraticAlgebra.im (hpow_fib.symm.trans hpow_char)
    simpa using h
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hLp : (lucas p : ZMod p) = 1 := by
    push_cast at hre
    rwa [hflt, one_mul] at hre
  have hFp_pow : (p.fib : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
    push_cast at him
    rwa [hflt, one_mul] at him
  have hleg : (5 : ZMod p) ^ (p / 2) = -1 := by
    have h1 : (legendreSym p 5 : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
      simpa using legendreSym.eq_pow (p := p) 5
    have h2 : legendreSym 5 p = legendreSym p 5 :=
      (legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2).symm
    have h3 : legendreSym 5 p = -1 := by
      rw [legendreSym.eq_neg_one_iff']
      rcases hp5 with h | h
      · have hcast : (p : ZMod 5) = 2 := by rw [← ZMod.natCast_mod p 5, h]; norm_num
        rw [hcast]
        rintro ⟨x, hx⟩
        exact not_sq_two_mod5 x hx
      · have hcast : (p : ZMod 5) = 3 := by rw [← ZMod.natCast_mod p 5, h]; norm_num
        rw [hcast]
        rintro ⟨x, hx⟩
        exact not_sq_three_mod5 x hx
    rw [← h1, ← h2, h3]
    simp
  have hFp : (p.fib : ZMod p) = -1 := hFp_pow.trans hleg
  have hLrel : lucas p + p.fib = 2 * (p + 1).fib := lucas_add_fib p
  have h2F : (2 : ZMod p) * ((p + 1).fib : ZMod p) = 0 := by
    have hcast : ((lucas p + p.fib : ℕ) : ZMod p) = ((2 * (p + 1).fib : ℕ) : ZMod p) := by
      rw [hLrel]
    push_cast at hcast
    rw [hLp, hFp] at hcast
    linear_combination -hcast
  have hFp1 : ((p + 1).fib : ZMod p) = 0 := by
    rcases mul_eq_zero.mp h2F with h2z | hfz
    · exact absurd h2z h2ne
    · exact hfz
  exact ⟨hFp, hFp1⟩

private def fibMat (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 1, 0]

private lemma fibMat_pow (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    (fibMat R) ^ n = !![((n + 1).fib : R), (n.fib : R); (n.fib : R), ((n - 1).fib : R)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    simp [fibMat, Nat.fib_one, Nat.fib_two]
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibMat, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

private def oddQuot (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => p ^ (2 * m + 1) * (p - 1) + oddQuot p m

private lemma oddQuot_mul (p m : ℕ) (hp : 1 ≤ p) :
    (p + 1) * oddQuot p m = p ^ (2 * m + 1) + 1 := by
  induction m with
  | zero => simp [oddQuot]
  | succ m ih =>
    simp only [oddQuot, mul_add, ih]
    have h1 : (p + 1) * (p ^ (2 * m + 1) * (p - 1)) = p ^ (2 * m + 1) * (p ^ 2 - 1) := by
      have hp2 : 1 ≤ p ^ 2 := by nlinarith only [hp]
      have hdiff : (p + 1) * (p - 1) = p ^ 2 - 1 := by
        zify [hp, hp2]
        ring
      calc (p + 1) * (p ^ (2 * m + 1) * (p - 1))
          = p ^ (2 * m + 1) * ((p + 1) * (p - 1)) := by ring
        _ = p ^ (2 * m + 1) * (p ^ 2 - 1) := by rw [hdiff]
    rw [h1]
    have hp2 : 1 ≤ p ^ 2 := by nlinarith only [hp]
    have hexp : p ^ (2 * m + 2 * 1 + 1) = p ^ (2 * m + 1) * p ^ 2 := by
      rw [show 2 * m + 2 * 1 + 1 = (2 * m + 1) + 2 by omega, pow_add]
    rw [hexp]
    have hsub : p ^ (2 * m + 1) * (p ^ 2 - 1) + p ^ (2 * m + 1) = p ^ (2 * m + 1) * p ^ 2 := by
      zify [hp2]
      ring
    omega

private lemma oddQuot_odd (p m : ℕ) (hodd : p % 2 = 1) : oddQuot p m % 2 = 1 := by
  induction m with
  | zero => simp [oddQuot]
  | succ m ih =>
    simp only [oddQuot]
    have hev : (p - 1) % 2 = 0 := by omega
    have hmul : (p ^ (2 * m + 1) * (p - 1)) % 2 = 0 := by
      rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
    omega

private lemma oddQuot_mod_p (p m : ℕ) (hp : 2 ≤ p) : oddQuot p m % p = 1 := by
  induction m with
  | zero =>
    simp only [oddQuot]
    exact Nat.mod_eq_of_lt (by omega)
  | succ m ih =>
    change (p ^ (2 * m + 1) * (p - 1) + oddQuot p m) % p = 1
    have hdvd : p ∣ p ^ (2 * m + 1) * (p - 1) :=
      dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hm0 : (p ^ (2 * m + 1) * (p - 1)) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rw [Nat.add_mod, hm0, ih, zero_add, Nat.mod_eq_of_lt (by omega)]

private lemma pow_one_add_nilp {R : Type*} [CommRing R] {x : R} (hx : x * x = 0) (q : ℕ) :
    (1 + x) ^ q = 1 + (q : R) * x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih]
    push_cast
    calc (1 + (q : R) * x) * (1 + x)
        = 1 + ((q : R) + 1) * x + (q : R) * (x * x) := by ring
      _ = 1 + ((q : R) + 1) * x := by rw [hx, mul_zero, add_zero]

private lemma pow_neg_one_add_nilp_odd {R : Type*} [Ring R] {A : R} (hA : A * A = 0) (t : ℕ) :
    (-1 + A) ^ (2 * t + 1) = -1 + ((2 * t + 1 : ℕ) : R) * A := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsq : (-1 + A) ^ 2 = 1 - 2 * A := by
      rw [sq]
      calc (-1 + A) * (-1 + A) = 1 - 2 * A + A * A := by noncomm_ring
        _ = 1 - 2 * A := by rw [hA, add_zero]
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, ih, hsq]
    have h1 : (-1 + ((2 * t + 1 : ℕ) : R) * A) * (1 - 2 * A) =
        -1 + (((2 * t + 1 : ℕ) : R) + 2) * A - 2 * ((2 * t + 1 : ℕ) : R) * (A * A) := by
      noncomm_ring
    rw [h1, hA, mul_zero, sub_zero]
    push_cast
    noncomm_ring

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => p ^ k + geomSum p k

private lemma geomSum_mul (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * geomSum p k = p ^ k - 1 := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, mul_add, ih]
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
    have h2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p (by omega)
    zify [hp, h1, h2]
    rw [pow_succ]
    ring

private lemma geomSum_mod_p (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) : geomSum p k % p = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    simp only [geomSum, pow_zero, add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  | succ m ih =>
    change (p ^ (m + 1) + geomSum p (m + 1)) % p = 1
    have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
    have hm0 : p ^ (m + 1) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    rw [Nat.add_mod, hm0, ih (by omega), zero_add, Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R3.H1 := by
  intro p k hp hk hnot hself
  exfalso
  apply hnot
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := hself.is_odd
    omega
  have hodd_p : p % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    omega
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
    · exfalso
      have hsq : IsSquare (p ^ k) := ⟨p ^ m, by rw [hm, pow_add]⟩
      obtain ⟨r, hr⟩ := hsq
      have hmod : (r * r) % 5 = 2 ∨ (r * r) % 5 = 3 := by
        rcases hself.mod_5 with h2 | h3
        · left; rw [← hr]; simpa [Nat.ModEq] using h2
        · right; rw [← hr]; simpa [Nat.ModEq] using h3
      have hm5 : (r * r) % 5 = ((r % 5) * (r % 5)) % 5 := Nat.mul_mod r r 5
      have hlt5 : r % 5 < 5 := Nat.mod_lt r (by decide)
      interval_cases h : r % 5 <;> omega
    · exact hodd
  obtain ⟨m, rfl⟩ := hk_odd
  have hp5 : p % 5 = 2 ∨ p % 5 = 3 := by
    have hmod : (p ^ (2 * m + 1)) % 5 = 2 ∨ (p ^ (2 * m + 1)) % 5 = 3 := by
      rcases hself.mod_5 with h2 | h3
      · left; simpa [Nat.ModEq] using h2
      · right; simpa [Nat.ModEq] using h3
    have hpow_mod : ∀ a : ℕ, (a ^ (2 * m + 1)) % 5 = ((a % 5) ^ (2 * m + 1)) % 5 := by
      intro a; exact Nat.pow_mod a (2 * m + 1) 5
    have hlt5 : p % 5 < 5 := Nat.mod_lt p (by decide)
    have h014 : ∀ r : ℕ, r = 0 ∨ r = 1 ∨ r = 4 → (r ^ (2 * m + 1)) % 5 ≠ 2 ∧ (r ^ (2 * m + 1)) % 5 ≠ 3 := by
      rintro r (rfl | rfl | rfl)
      · rw [zero_pow (by omega)]; decide
      · rw [one_pow]; decide
      · have h4 : ∀ t : ℕ, 4 ^ (2 * t + 1) % 5 = 4 := by
          intro t
          induction t with
          | zero => decide
          | succ t iht =>
            rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]
            omega
        rw [h4 m]; decide
    rw [hpow_mod] at hmod
    interval_cases hr : p % 5
    · exfalso; have := h014 0 (Or.inl rfl); omega
    · exfalso; have := h014 1 (Or.inr (Or.inl rfl)); omega
    · left; rfl
    · right; rfl
    · exfalso; have := h014 4 (Or.inr (Or.inr rfl)); omega
  have hp2_dvd_pk : p ^ 2 ∣ p ^ (2 * m + 1) := Nat.pow_dvd_pow p (by omega)
  constructor
  · -- Part 1: Wieferich prime `p ^ 2 ∣ 2 ^ (p - 1) - 1`
    have hpow2_mod : 2 ^ (p ^ (2 * m + 1) - 1) ≡ 1 [MOD p ^ 2] :=
      hself.pow_2.of_dvd hp2_dvd_pk
    have : Fact p.Prime := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      have := hp.two_le; omega
    have hflt : p ∣ 2 ^ (p - 1) - 1 := by
      have h1 : ((2 ^ (p - 1) : ℕ) : ZMod p) = 1 := by
        push_cast; exact ZMod.pow_card_sub_one_eq_one h2ne
      have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by decide)
      have h0 : ((2 ^ (p - 1) - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hge1, h1, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ p).mp h0
    obtain ⟨c, hc⟩ := hflt
    have h2p1_eq : 2 ^ (p - 1) = 1 + p * c := by
      have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hx_nilp : ((p * c : ℕ) : ZMod (p ^ 2)) * ((p * c : ℕ) : ZMod (p ^ 2)) = 0 := by
      have hdvd : p ^ 2 ∣ (p * c) * (p * c) := ⟨c * c, by ring⟩
      have h0 : (((p * c) * (p * c) : ℕ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simpa using h0
    have hexp_eq : p ^ (2 * m + 1) - 1 = (p - 1) * geomSum p (2 * m + 1) :=
      (geomSum_mul p (2 * m + 1) (by have := hp.two_le; omega)).symm
    have hval1 : ((2 ^ (p ^ (2 * m + 1) - 1) : ℕ) : ZMod (p ^ 2)) = 1 := by
      rw [← ZMod.natCast_eq_natCast_iff] at hpow2_mod
      simpa using hpow2_mod
    have hval2 : ((2 ^ (p ^ (2 * m + 1) - 1) : ℕ) : ZMod (p ^ 2)) =
        1 + ((geomSum p (2 * m + 1) : ℕ) : ZMod (p ^ 2)) * ((p * c : ℕ) : ZMod (p ^ 2)) := by
      have hstep : ((2 ^ (p ^ (2 * m + 1) - 1) : ℕ) : ZMod (p ^ 2)) =
          ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) ^ geomSum p (2 * m + 1) := by
        rw [hexp_eq, pow_mul]
        push_cast
        rfl
      rw [hstep, h2p1_eq]
      push_cast
      have hcast : (1 + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) ^ geomSum p (2 * m + 1) =
          1 + ((geomSum p (2 * m + 1) : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) := by
        simpa [Nat.cast_mul] using pow_one_add_nilp hx_nilp (geomSum p (2 * m + 1))
      simpa [Nat.cast_mul] using hcast
    have hQmod : geomSum p (2 * m + 1) % p = 1 :=
      geomSum_mod_p p (2 * m + 1) hp.two_le (by omega)
    have hQp_eq : ((geomSum p (2 * m + 1) : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      have hdvd : p ^ 2 ∣ (geomSum p (2 * m + 1) - 1) * p := by
        have hp_dvd : p ∣ geomSum p (2 * m + 1) - 1 :=
          ⟨geomSum p (2 * m + 1) / p, by have := Nat.div_add_mod (geomSum p (2 * m + 1)) p; omega⟩
        obtain ⟨t, ht⟩ := hp_dvd
        exact ⟨t, by rw [ht]; ring⟩
      have h0 : (((geomSum p (2 * m + 1) - 1) * p : ℕ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hge1 : 1 ≤ geomSum p (2 * m + 1) := by
        have := Nat.div_add_mod (geomSum p (2 * m + 1)) p; omega
      push_cast [Nat.cast_sub hge1] at h0
      linear_combination h0
    have hpc0 : ((p * c : ℕ) : ZMod (p ^ 2)) = 0 := by
      have heq := hval1.symm.trans hval2
      have hsimp : ((geomSum p (2 * m + 1) : ℕ) : ZMod (p ^ 2)) * ((p * c : ℕ) : ZMod (p ^ 2)) =
          ((p * c : ℕ) : ZMod (p ^ 2)) := by
        push_cast
        rw [← mul_assoc, hQp_eq]
      rw [hsimp] at heq
      linear_combination -heq
    rw [hc]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hpc0
  · -- Part 2: Wall-Sun-Sun prime `p ^ 2 ∣ (p + 1).fib`
    have hfib_p2 : p ^ 2 ∣ (p ^ (2 * m + 1) + 1).fib := by
      have h1 : (p ^ (2 * m + 1) + 1).fib ≡ 0 [MOD p ^ 2] :=
        hself.fib.of_dvd hp2_dvd_pk
      exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using h1)
    have ⟨hFp, hFp1⟩ := fib_mod_prime_of_mod_five hp hp2 hp5
    have hFp1_dvd : p ∣ (p + 1).fib := (ZMod.natCast_eq_zero_iff _ p).mp hFp1
    have hFp_add1 : p ∣ p.fib + 1 := by
      have h0 : ((p.fib + 1 : ℕ) : ZMod p) = 0 := by
        push_cast; rw [hFp]; ring
      exact (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hFp2_add1 : p ∣ (p + 2).fib + 1 := by
      rw [Nat.fib_add_two]
      have heq : (p.fib + (p + 1).fib) + 1 = (p.fib + 1) + (p + 1).fib := by omega
      rw [heq]
      exact dvd_add hFp_add1 hFp1_dvd
    obtain ⟨b0, hb0⟩ := hFp2_add1
    obtain ⟨b1, hb1⟩ := hFp1_dvd
    obtain ⟨b2, hb2⟩ := hFp_add1
    let B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) :=
      !![(b0 : ZMod (p ^ 2)), (b1 : ZMod (p ^ 2));
         (b1 : ZMod (p ^ 2)), (b2 : ZMod (p ^ 2))]
    let A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := (p : ZMod (p ^ 2)) • B
    have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      have h0 : ((p * p : ℕ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [sq])
      simpa using h0
    have hA2 : A * A = 0 := by
      dsimp only [A]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hp2_zero, zero_smul]
    have hmat_p1 : (fibMat (ZMod (p ^ 2))) ^ (p + 1) = -1 + A := by
      rw [fibMat_pow (ZMod (p ^ 2)) (p + 1) (by omega)]
      have hsub : p + 1 - 1 = p := by omega
      rw [hsub]
      have hc0 : (((p + 2).fib : ℕ) : ZMod (p ^ 2)) = -1 + (p : ZMod (p ^ 2)) * (b0 : ZMod (p ^ 2)) := by
        have h : (((p + 2).fib + 1 : ℕ) : ZMod (p ^ 2)) = ((p * b0 : ℕ) : ZMod (p ^ 2)) := by rw [hb0]
        push_cast at h; linear_combination h
      have hc1 : (((p + 1).fib : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (b1 : ZMod (p ^ 2)) := by
        rw [hb1]; push_cast; rfl
      have hc2 : ((p.fib : ℕ) : ZMod (p ^ 2)) = -1 + (p : ZMod (p ^ 2)) * (b2 : ZMod (p ^ 2)) := by
        have h : ((p.fib + 1 : ℕ) : ZMod (p ^ 2)) = ((p * b2 : ℕ) : ZMod (p ^ 2)) := by rw [hb2]
        push_cast at h; linear_combination h
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, hc0, hc1, hc2]
    let Q := oddQuot p m
    have hQmul : (p + 1) * Q = p ^ (2 * m + 1) + 1 := oddQuot_mul p m (by have := hp.two_le; omega)
    have hQodd : Q % 2 = 1 := oddQuot_odd p m hodd_p
    have hQmod : Q % p = 1 := oddQuot_mod_p p m hp.two_le
    have hQp_eq : (Q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      have hdvd : p ^ 2 ∣ (Q - 1) * p := by
        have hp_dvd : p ∣ Q - 1 := ⟨Q / p, by have := Nat.div_add_mod Q p; omega⟩
        obtain ⟨t, ht⟩ := hp_dvd
        exact ⟨t, by rw [ht]; ring⟩
      have h0 : (((Q - 1) * p : ℕ) : ZMod (p ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hge1 : 1 ≤ Q := by have := Nat.div_add_mod Q p; omega
      push_cast [Nat.cast_sub hge1] at h0
      linear_combination h0
    have hpow_Q : (fibMat (ZMod (p ^ 2))) ^ (p ^ (2 * m + 1) + 1) = -1 + (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) * A := by
      rw [← hQmul, pow_mul, hmat_p1]
      have hQeq : Q = 2 * (Q / 2) + 1 := by omega
      conv_lhs => rw [hQeq]
      rw [pow_neg_one_add_nilp_odd hA2 (Q / 2)]
      rw [← hQeq]
    have h01_lhs : ((fibMat (ZMod (p ^ 2))) ^ (p ^ (2 * m + 1) + 1)) 0 1 = 0 := by
      rw [fibMat_pow (ZMod (p ^ 2)) (p ^ (2 * m + 1) + 1) (by omega)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hfib_p2
    have h01_rhs : (-1 + (Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) * A) 0 1 =
        (p : ZMod (p ^ 2)) * (b1 : ZMod (p ^ 2)) := by
      have hQmat : ∀ n : ℕ, (n : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) =
          (n : ZMod (p ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => push_cast; rw [ih, add_smul, one_smul]
      rw [hQmat Q, smul_mul_assoc, one_mul]
      simp only [A, B, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false, neg_zero, zero_add]
      rw [← mul_assoc, hQp_eq]
    have hpb1_zero : (p : ZMod (p ^ 2)) * (b1 : ZMod (p ^ 2)) = 0 := by
      rw [← h01_rhs, ← hpow_Q, h01_lhs]
    have hcast_eq : (((p + 1).fib : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [hb1]; push_cast; exact hpb1_zero
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast_eq

import OMAReductions.R_Selfridge_selfridge_conjecture_R3

/-
Proof of H2 of Selfridge.selfridge_conjecture.R3:
Semiprime joint Fermat-Fibonacci obstruction for Selfridge's PSW conjecture.
For any distinct primes `p < q` such that `IsSelfridge (p * q)` holds:
1. Fermat obstruction: `2 ^ (p * q - 1) ≡ 1 (mod p * q)` combined with `2 ^ (q - 1) ≡ 1 (mod q)`
   and `p * q - 1 = p * (q - 1) + (p - 1)` forces `q ∣ 2 ^ (p - 1) - 1`, and symmetrically
   `p ∣ 2 ^ (q - 1) - 1`.
2. Fibonacci law of apparition via `QuadraticAlgebra (ZMod r) 5 0` + Quadratic Reciprocity:
   for any odd prime `r ≠ 5`:
   - if `r % 5 ∈ {1, 4}`, then `F_mat ^ r = F_mat` over `ZMod r`, so `r ∣ F_{r * s + 1}` forces
     `r ∣ F_{s + 1}`;
   - if `r % 5 ∈ {2, 3}`, then `F_mat ^ (r + 1) = -1` over `ZMod r`, and `r ∣ F_{r * s + 1}`
     makes `F_mat ^ (r * s + 1) = (F_{r * s} : ZMod r) • 1`; multiplying by `F_mat ^ (s - 1)`
     yields `(F_{r * s} : ZMod r) • F_mat ^ (s - 1) = (-1) ^ s = -1`, forcing `r ∣ F_{s - 1}`.
-/

open Selfridge

private def lucas2 : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas2 (n + 1) + lucas2 n

private lemma lucas2_add_fib (n : ℕ) : lucas2 n + n.fib = 2 * (n + 1).fib := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 : lucas2 (m + 1) + (m + 1).fib = 2 * (m + 2).fib := ih (m + 1) (by omega)
      have h0 : lucas2 m + m.fib = 2 * (m + 1).fib := ih m (by omega)
      have hL : lucas2 (m + 2) = lucas2 (m + 1) + lucas2 m := rfl
      have hF1 : (m + 2).fib = m.fib + (m + 1).fib := Nat.fib_add_two
      have hF2 : (m + 2 + 1).fib = (m + 1).fib + (m + 2).fib := Nat.fib_add_two
      omega

private lemma lucas2_add_five_fib (n : ℕ) : lucas2 n + 5 * n.fib = 2 * lucas2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 : lucas2 (m + 1) + 5 * (m + 1).fib = 2 * lucas2 (m + 2) := ih (m + 1) (by omega)
      have h0 : lucas2 m + 5 * m.fib = 2 * lucas2 (m + 1) := ih m (by omega)
      have hL1 : lucas2 (m + 2) = lucas2 (m + 1) + lucas2 m := rfl
      have hL2 : lucas2 (m + 2 + 1) = lucas2 (m + 2) + lucas2 (m + 1) := rfl
      have hF1 : (m + 2).fib = m.fib + (m + 1).fib := Nat.fib_add_two
      omega

private lemma quad_one_add_omega_pow_h2 (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    (⟨1, 1⟩ : QuadraticAlgebra R 5 0) ^ n =
      ⟨(2 ^ (n - 1) * lucas2 n : ℕ), (2 ^ (n - 1) * n.fib : ℕ)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    simp [lucas2, Nat.fib_one]
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ih]
    have hmul : (⟨(2 ^ m * lucas2 (m + 1) : ℕ), (2 ^ m * (m + 1).fib : ℕ)⟩ :
        QuadraticAlgebra R 5 0) * ⟨1, 1⟩ =
        ⟨((2 ^ m * lucas2 (m + 1) : ℕ) : R) + 5 * ((2 ^ m * (m + 1).fib : ℕ) : R),
         ((2 ^ m * lucas2 (m + 1) : ℕ) : R) + ((2 ^ m * (m + 1).fib : ℕ) : R)⟩ := by
      ext <;> simp
    rw [hmul]
    ext
    · dsimp only
      have hL := lucas2_add_five_fib (m + 1)
      have heq : 2 ^ (m + 1) * lucas2 (m + 2) = 2 ^ m * lucas2 (m + 1) + 5 * (2 ^ m * (m + 1).fib) := by
        calc 2 ^ (m + 1) * lucas2 (m + 2)
            = 2 ^ m * (2 * lucas2 (m + 2)) := by rw [pow_succ]; ring
          _ = 2 ^ m * (lucas2 (m + 1) + 5 * (m + 1).fib) := by rw [← hL]
          _ = 2 ^ m * lucas2 (m + 1) + 5 * (2 ^ m * (m + 1).fib) := by ring
      rw [heq]; push_cast; ring
    · dsimp only
      have hF := lucas2_add_fib (m + 1)
      have heq : 2 ^ (m + 1) * (m + 2).fib = 2 ^ m * lucas2 (m + 1) + 2 ^ m * (m + 1).fib := by
        calc 2 ^ (m + 1) * (m + 2).fib
            = 2 ^ m * (2 * (m + 2).fib) := by rw [pow_succ]; ring
          _ = 2 ^ m * (lucas2 (m + 1) + (m + 1).fib) := by rw [← hF]
          _ = 2 ^ m * lucas2 (m + 1) + 2 ^ m * (m + 1).fib := by ring
      rw [heq]; push_cast; ring

private lemma ne_zero_one_mod5_h2 : (1 : ZMod 5) ≠ 0 := by decide
private lemma ne_zero_four_mod5_h2 : (4 : ZMod 5) ≠ 0 := by decide
private lemma sq_one_mod5_h2 : (1 : ZMod 5) = 1 * 1 := by decide
private lemma sq_four_mod5_h2 : (4 : ZMod 5) = 2 * 2 := by decide
private lemma not_sq_two_mod5_h2 : ∀ x : ZMod 5, (2 : ZMod 5) ≠ x * x := by decide
private lemma not_sq_three_mod5_h2 : ∀ x : ZMod 5, (3 : ZMod 5) ≠ x * x := by decide

private lemma fib_law_of_apparition {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5) :
    ((r % 5 = 1 ∨ r % 5 = 4) →
      (r.fib : ZMod r) = 1 ∧ (((r - 1).fib : ZMod r) = 0) ∧ (((r + 1).fib : ZMod r) = 1)) ∧
    ((r % 5 = 2 ∨ r % 5 = 3) →
      (r.fib : ZMod r) = -1 ∧ (((r + 1).fib : ZMod r) = 0)) := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hodd_r : r % 2 = 1 := by
    obtain ⟨t, ht⟩ := hr.odd_of_ne_two hr2; omega
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h0)
    have := hr.two_le; omega
  have : CharP (QuadraticAlgebra (ZMod r) 5 0) r := by
    constructor
    intro n
    constructor
    · intro h
      have hre : (n : ZMod r) = 0 := by simpa using congrArg QuadraticAlgebra.re h
      exact (ZMod.natCast_eq_zero_iff n r).mp hre
    · intro hdvd
      have h0 : (n : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff n r).mpr hdvd
      ext
      · simpa using h0
      · simp
  have hpow_char : (⟨1, 1⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ r =
      ⟨1, (5 : ZMod r) ^ (r / 2)⟩ := by
    have hsplit : (⟨1, 1⟩ : QuadraticAlgebra (ZMod r) 5 0) =
        (⟨1, 0⟩ : QuadraticAlgebra (ZMod r) 5 0) + ⟨0, 1⟩ := by ext <;> simp
    rw [hsplit, add_pow_char]
    have h1p : (⟨1, 0⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ r = ⟨1, 0⟩ := by
      change (1 : QuadraticAlgebra (ZMod r) 5 0) ^ r = 1; exact one_pow r
    have hsq : (⟨0, 1⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ 2 = ⟨5, 0⟩ := by
      rw [sq]; ext <;> simp
    have h5pow : ∀ k : ℕ, (⟨5, 0⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ k = ⟨(5 : ZMod r) ^ k, 0⟩ := by
      intro k; induction k with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ k ih => rw [pow_succ, ih, pow_succ]; ext <;> simp
    have hwp : (⟨0, 1⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ r = ⟨0, (5 : ZMod r) ^ (r / 2)⟩ := by
      have hr_eq : r = 2 * (r / 2) + 1 := by omega
      calc (⟨0, 1⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ r
          = (⟨0, 1⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ (2 * (r / 2) + 1) := congrArg _ hr_eq
        _ = ((⟨0, 1⟩ : QuadraticAlgebra (ZMod r) 5 0) ^ 2) ^ (r / 2) * ⟨0, 1⟩ := by
            rw [pow_succ, pow_mul]
        _ = ⟨(5 : ZMod r) ^ (r / 2), 0⟩ * ⟨0, 1⟩ := by rw [hsq, h5pow]
        _ = ⟨0, (5 : ZMod r) ^ (r / 2)⟩ := by ext <;> simp
    rw [h1p, hwp]; ext <;> simp
  have hpow_fib := quad_one_add_omega_pow_h2 (ZMod r) r (by have := hr.two_le; omega)
  have hre : ((2 ^ (r - 1) * lucas2 r : ℕ) : ZMod r) = 1 := by
    simpa using congrArg QuadraticAlgebra.re (hpow_fib.symm.trans hpow_char)
  have him : ((2 ^ (r - 1) * r.fib : ℕ) : ZMod r) = (5 : ZMod r) ^ (r / 2) := by
    simpa using congrArg QuadraticAlgebra.im (hpow_fib.symm.trans hpow_char)
  have hflt : (2 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hLr : (lucas2 r : ZMod r) = 1 := by
    push_cast at hre; rwa [hflt, one_mul] at hre
  have hFr_pow : (r.fib : ZMod r) = (5 : ZMod r) ^ (r / 2) := by
    push_cast at him; rwa [hflt, one_mul] at him
  have h1 : (legendreSym r 5 : ZMod r) = (5 : ZMod r) ^ (r / 2) := by
    simpa using legendreSym.eq_pow (p := r) 5
  have h2 : legendreSym 5 r = legendreSym r 5 :=
    (legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := r) (by decide) hr2).symm
  have hLrel : lucas2 r + r.fib = 2 * (r + 1).fib := lucas2_add_fib r
  have hFrec : (r + 1).fib = r.fib + (r - 1).fib := by
    have h : r + 1 = (r - 1) + 2 := by have := hr.two_le; omega
    conv_lhs => rw [h, Nat.fib_add_two]
    have h' : r - 1 + 1 = r := by have := hr.two_le; omega
    rw [h', add_comm]
  constructor
  · intro h14
    have hleg : legendreSym 5 r = 1 := by
      rcases h14 with h | h
      · have hcast : (r : ZMod 5) = 1 := by rw [← ZMod.natCast_mod r 5, h]; norm_num
        rw [legendreSym.eq_one_iff' (p := 5) (by rw [hcast]; exact ne_zero_one_mod5_h2), hcast]
        exact ⟨1, sq_one_mod5_h2⟩
      · have hcast : (r : ZMod 5) = 4 := by rw [← ZMod.natCast_mod r 5, h]; norm_num
        rw [legendreSym.eq_one_iff' (p := 5) (by rw [hcast]; exact ne_zero_four_mod5_h2), hcast]
        exact ⟨2, sq_four_mod5_h2⟩
    have hFr : (r.fib : ZMod r) = 1 := by rw [hFr_pow, ← h1, ← h2, hleg]; simp
    have h2F : (2 : ZMod r) * ((r + 1).fib : ZMod r) = 2 := by
      have hcast : ((lucas2 r + r.fib : ℕ) : ZMod r) = ((2 * (r + 1).fib : ℕ) : ZMod r) := by rw [hLrel]
      push_cast at hcast; rw [hLr, hFr] at hcast; linear_combination -hcast
    have hFr1 : ((r + 1).fib : ZMod r) = 1 := by
      have h0 : (2 : ZMod r) * (((r + 1).fib : ZMod r) - 1) = 0 := by linear_combination h2F
      rcases mul_eq_zero.mp h0 with h2z | hfz
      · exact absurd h2z h2ne
      · linear_combination hfz
    have hFrm1 : ((r - 1).fib : ZMod r) = 0 := by
      have hcast : (((r + 1).fib : ℕ) : ZMod r) = ((r.fib + (r - 1).fib : ℕ) : ZMod r) := by rw [hFrec]
      push_cast at hcast; rw [hFr1, hFr] at hcast; linear_combination -hcast
    exact ⟨hFr, hFrm1, hFr1⟩
  · intro h23
    have hleg : legendreSym 5 r = -1 := by
      rw [legendreSym.eq_neg_one_iff']
      rcases h23 with h | h
      · have hcast : (r : ZMod 5) = 2 := by rw [← ZMod.natCast_mod r 5, h]; norm_num
        rw [hcast]
        rintro ⟨x, hx⟩
        exact not_sq_two_mod5_h2 x hx
      · have hcast : (r : ZMod 5) = 3 := by rw [← ZMod.natCast_mod r 5, h]; norm_num
        rw [hcast]
        rintro ⟨x, hx⟩
        exact not_sq_three_mod5_h2 x hx
    have hFr : (r.fib : ZMod r) = -1 := by rw [hFr_pow, ← h1, ← h2, hleg]; simp
    have h2F : (2 : ZMod r) * ((r + 1).fib : ZMod r) = 0 := by
      have hcast : ((lucas2 r + r.fib : ℕ) : ZMod r) = ((2 * (r + 1).fib : ℕ) : ZMod r) := by rw [hLrel]
      push_cast at hcast; rw [hLr, hFr] at hcast; linear_combination -hcast
    have hFr1 : ((r + 1).fib : ZMod r) = 0 := by
      rcases mul_eq_zero.mp h2F with h2z | hfz
      · exact absurd h2z h2ne
      · exact hfz
    exact ⟨hFr, hFr1⟩

private def fibMat2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 1, 0]

private lemma fibMat2_pow (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    (fibMat2 R) ^ n = !![((n + 1).fib : R), (n.fib : R); (n.fib : R), ((n - 1).fib : R)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => simp [fibMat2, Nat.fib_one, Nat.fib_two]
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibMat2, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

private lemma fermat_cross_dvd {r s : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hs : 1 ≤ s)
    (hpow : 2 ^ (r * s - 1) ≡ 1 [MOD r]) : r ∣ 2 ^ (s - 1) - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h0)
    have := hr.two_le; omega
  have hflt : (2 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hexp : r * s - 1 = (r - 1) * s + (s - 1) := by
    have := hr.two_le
    zify [show 1 ≤ r * s by nlinarith, show 1 ≤ r by omega, hs]
    ring
  have h1 : ((2 ^ (r * s - 1) : ℕ) : ZMod r) = 1 := by
    rw [← ZMod.natCast_eq_natCast_iff] at hpow
    simpa using hpow
  rw [hexp, pow_add, pow_mul] at h1
  push_cast at h1
  rw [hflt, one_pow, one_mul] at h1
  have hge1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ 2 (by decide)
  have h0 : ((2 ^ (s - 1) - 1 : ℕ) : ZMod r) = 0 := by
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, h1, Nat.cast_one, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ r).mp h0

private lemma fib_cross_of_mod14 {r s : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hs : 1 ≤ s) (h14 : r % 5 = 1 ∨ r % 5 = 4) (hfib : r ∣ (r * s + 1).fib) :
    r ∣ (s + 1).fib := by
  have ⟨hFr, hFrm1, hFr1⟩ := (fib_law_of_apparition hr hr2 hr5).1 h14
  have hmat_r : (fibMat2 (ZMod r)) ^ r = fibMat2 (ZMod r) := by
    rw [fibMat2_pow (ZMod r) r (by have := hr.two_le; omega)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibMat2, hFr, hFrm1, hFr1]
  have hmat_eq : (fibMat2 (ZMod r)) ^ (r * s + 1) = (fibMat2 (ZMod r)) ^ (s + 1) := by
    rw [pow_succ, pow_mul, hmat_r, ← pow_succ]
  have h01 : ((fibMat2 (ZMod r)) ^ (r * s + 1)) 0 1 = ((fibMat2 (ZMod r)) ^ (s + 1)) 0 1 :=
    congrArg (fun M => M 0 1) hmat_eq
  rw [fibMat2_pow (ZMod r) (r * s + 1) (by omega), fibMat2_pow (ZMod r) (s + 1) (by omega)] at h01
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  have hlhs : (((r * s + 1).fib : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hfib
  rw [hlhs] at h01
  exact (ZMod.natCast_eq_zero_iff _ r).mp h01.symm

private lemma fib_cross_of_mod23 {r s : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hs2 : 2 ≤ s) (hs_odd : Odd s) (h23 : r % 5 = 2 ∨ r % 5 = 3) (hfib : r ∣ (r * s + 1).fib) :
    r ∣ (s - 1).fib := by
  have : Fact r.Prime := ⟨hr⟩
  have ⟨hFr, hFr1⟩ := (fib_law_of_apparition hr hr2 hr5).2 h23
  have hFr2 : (((r + 2).fib : ℕ) : ZMod r) = -1 := by
    rw [Nat.fib_add_two]; push_cast; rw [hFr, hFr1]; ring
  have hmat_r1 : (fibMat2 (ZMod r)) ^ (r + 1) = -1 := by
    rw [fibMat2_pow (ZMod r) (r + 1) (by omega)]
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hFr, hFr1, hFr2]
  have hmat_prod : (fibMat2 (ZMod r)) ^ (r * s + 1) * (fibMat2 (ZMod r)) ^ (s - 1) = -1 := by
    have hexp : (r * s + 1) + (s - 1) = (r + 1) * s := by rw [add_mul, one_mul]; omega
    rw [← pow_add, hexp, pow_mul, hmat_r1]
    exact Odd.neg_one_pow hs_odd
  have hzero : (((r * s + 1).fib : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hfib
  have hdiag : (fibMat2 (ZMod r)) ^ (r * s + 1) =
      (((r * s).fib : ℕ) : ZMod r) • (1 : Matrix (Fin 2) (Fin 2) (ZMod r)) := by
    rw [fibMat2_pow (ZMod r) (r * s + 1) (by omega)]
    have hsub : r * s + 1 - 1 = r * s := by omega
    have hrec : (((r * s + 2).fib : ℕ) : ZMod r) = (((r * s).fib : ℕ) : ZMod r) := by
      rw [Nat.fib_add_two]; push_cast; rw [hzero]; ring
    rw [hsub]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hzero, hrec]
  rw [hdiag, smul_mul_assoc, one_mul, fibMat2_pow (ZMod r) (s - 1) (by omega)] at hmat_prod
  have h00 := congrArg (fun M => M 0 0) hmat_prod
  have h01 := congrArg (fun M => M 0 1) hmat_prod
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.neg_apply, Matrix.one_apply] at h00 h01
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true, neg_zero] at h00 h01
  have hne : (((r * s).fib : ℕ) : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h00
    have h10 : (1 : ZMod r) = 0 := by linear_combination h00
    exact one_ne_zero h10
  rcases mul_eq_zero.mp h01 with hfz | hsm1
  · exact absurd hfz hne
  · exact (ZMod.natCast_eq_zero_iff _ r).mp hsm1

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R3.H2 := by
  intro p q hp hq hpq hnot hself
  exfalso
  apply hnot
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    obtain ⟨t, ht⟩ := hself.is_odd; omega
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    obtain ⟨t, ht⟩ := hself.is_odd; omega
  have hp5 : p ≠ 5 := by
    intro h5; subst h5
    rcases hself.mod_5 with h | h
    · have : (5 * q) % 5 = 2 := by simp [Nat.ModEq] at h
      omega
    · have : (5 * q) % 5 = 3 := by simp [Nat.ModEq] at h
      omega
  have hq5 : q ≠ 5 := by
    intro h5; subst h5
    rcases hself.mod_5 with h2 | h3
    · have : (p * 5) % 5 = 2 := by simp [Nat.ModEq] at h2
      omega
    · have : (p * 5) % 5 = 3 := by simp [Nat.ModEq] at h3
      omega
  have hpq_mod5 : (p * q) % 5 = 2 ∨ (p * q) % 5 = 3 := by
    rcases hself.mod_5 with h2 | h3
    · left; simpa [Nat.ModEq] using h2
    · right; simpa [Nat.ModEq] using h3
  have hp_not0 : p % 5 ≠ 0 := by
    intro h0
    have h5p : 5 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p).symm
  have hq_not0 : q % 5 ≠ 0 := by
    intro h0
    have h5q : 5 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr h0
    exact hq5 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h5q).symm
  have hpow_q : 2 ^ (q * p - 1) ≡ 1 [MOD q] := by
    rw [mul_comm]; exact hself.pow_2.of_dvd (dvd_mul_left q p)
  have hpow_p : 2 ^ (p * q - 1) ≡ 1 [MOD p] := hself.pow_2.of_dvd (dvd_mul_right p q)
  have hfib_q : q ∣ (q * p + 1).fib := by
    rw [mul_comm]
    have h1 := hself.fib.of_dvd (dvd_mul_left q p)
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using h1)
  have hfib_p : p ∣ (p * q + 1).fib := by
    have h1 := hself.fib.of_dvd (dvd_mul_right p q)
    exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using h1)
  refine ⟨fermat_cross_dvd hq hq2 (by have := hp.two_le; omega) hpow_q,
    fermat_cross_dvd hp hp2 (by have := hq.two_le; omega) hpow_p, ?_, ?_⟩
  · intro hq14
    have hp23 : p % 5 = 2 ∨ p % 5 = 3 := by
      have hm : (p * q) % 5 = ((p % 5) * (q % 5)) % 5 := Nat.mul_mod p q 5
      have hltp : p % 5 < 5 := Nat.mod_lt p (by decide)
      rcases hq14 with hq1 | hq4 <;> interval_cases h : p % 5 <;> omega
    exact ⟨fib_cross_of_mod14 hq hq2 hq5 (by have := hp.two_le; omega) hq14 hfib_q,
      fib_cross_of_mod23 hp hp2 hp5 hq.two_le (hq.odd_of_ne_two hq2) hp23 hfib_p⟩
  · intro hq23
    have hp14 : p % 5 = 1 ∨ p % 5 = 4 := by
      have hm : (p * q) % 5 = ((p % 5) * (q % 5)) % 5 := Nat.mul_mod p q 5
      have hltp : p % 5 < 5 := Nat.mod_lt p (by decide)
      rcases hq23 with hq2' | hq3' <;> interval_cases h : p % 5 <;> omega
    exact ⟨fib_cross_of_mod23 hq hq2 hq5 hp.two_le (hp.odd_of_ne_two hp2) hq23 hfib_q,
      fib_cross_of_mod14 hp hp2 hp5 (by have := hq.two_le; omega) hp14 hfib_p⟩

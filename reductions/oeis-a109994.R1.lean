import OMAStatements.S_oeis_a109994
import Mathlib

/-!
First reduction `oeis-a109994.R1` of OEIS A109994 (infinitely many Chen primes `p` whose `p + 2`
is a Sarrus number, i.e. a composite base-2 Fermat pseudoprime).

`H1` is Schinzel's Hypothesis H (Schinzel and Sierpiński, 1958) for finite families of integer
polynomials: if every `f i` has positive leading coefficient, is irreducible in `ℤ[X]`, and the
family is admissible (for every prime `ℓ` some `n` makes no `f i (n)` divisible by `ℓ`), then
infinitely many `n` make all `f i (n)` prime.

`H2` supplies those side conditions for the triple `4X+1`, `8X+1`, `32X^2+12X-1` (the three
polynomials of the family `q = 4t+1`, `r = 8t+1 = 2q-1`, `p = qr-2 = 32t^2+12t-1`): positive
leading coefficients; irreducibility (two linear, and the quadratic has discriminant
`272 = 16*17`, not a square, so it is irreducible over `ℚ` and primitive, hence in `ℤ[X]`);
admissibility (for `ℓ ≥ 5` at most `1 + 1 + 2 = 4 < ℓ` residues are killed; `ℓ = 2, 3` are checked
by hand).

`main` (proved in the file): `H1` and `H2` give infinitely many `t ≥ 1` with `q = 4t+1`,
`r = 8t+1`, `p = qr-2` all prime.  For such `t`, `p ∈ S`: `p` is prime; `p+2 = qr` is a
semiprime; and `2^(p+1) ≡ 1 (mod qr)` — modulo `q` by Fermat since `q-1 = 4t` divides
`p+1 = 4t(8t+3)`, modulo `r` because `r ≡ 1 (mod 8)` makes `2` a square mod `r`, so
`2^(4t) = 2^((r-1)/2) ≡ 1 (mod r)`, and `4t` again divides `p+1`; Chinese remainder since
`gcd(q, r) = 1`.  Finally `t ↦ 32t^2+12t-1` is strictly increasing, so `S` is infinite.
-/

namespace OMA.R_oeis_a109994_R1

open OMA.S_oeis_a109994
open Polynomial

private lemma evalP1 (t : ℕ) :
    (C 4 * X + 1 : Polynomial ℤ).eval (t : ℤ) = 4 * (t : ℤ) + 1 := by
  simp

private lemma evalP2 (t : ℕ) :
    (C 8 * X + 1 : Polynomial ℤ).eval (t : ℤ) = 8 * (t : ℤ) + 1 := by
  simp

private lemma evalP3 (t : ℕ) :
    (C 32 * X ^ 2 + C 12 * X - 1 : Polynomial ℤ).eval (t : ℤ)
      = 32 * (t : ℤ) ^ 2 + 12 * (t : ℤ) - 1 := by
  simp

private lemma toNat1 (t : ℕ) : (4 * (t : ℤ) + 1).toNat = 4 * t + 1 := by omega

private lemma toNat2 (t : ℕ) : (8 * (t : ℤ) + 1).toNat = 8 * t + 1 := by omega

private lemma toNat3 (t : ℕ) :
    (32 * (t : ℤ) ^ 2 + 12 * (t : ℤ) - 1).toNat = 32 * t ^ 2 + 12 * t - 1 := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; norm_num
  · have hge : 1 ≤ 32 * t ^ 2 + 12 * t := by nlinarith [h]
    have hcast : ((32 * t ^ 2 + 12 * t - 1 : ℕ) : ℤ) = 32 * (t : ℤ) ^ 2 + 12 * (t : ℤ) - 1 := by
      push_cast [Nat.cast_sub hge]; ring
    rw [← hcast, Int.toNat_natCast]

private lemma P_form (t : ℕ) : (4 * t + 1) * (8 * t + 1) - 2 = 32 * t ^ 2 + 12 * t - 1 := by
  have h : (4 * t + 1) * (8 * t + 1) = 32 * t ^ 2 + 12 * t + 1 := by ring
  omega

/-- For `t ≥ 1` with `q = 4t+1`, `r = 8t+1`, `p = qr-2` all prime, `p` lies in `S`. -/
private lemma mem_S_of (t : ℕ) (ht : 1 ≤ t)
    (hpq : Nat.Prime (4 * t + 1)) (hpr : Nat.Prime (8 * t + 1))
    (hpp : Nat.Prime ((4 * t + 1) * (8 * t + 1) - 2)) :
    (4 * t + 1) * (8 * t + 1) - 2 ∈ S := by
  set q := 4 * t + 1 with hq
  set r := 8 * t + 1 with hr
  set p := q * r - 2 with hpdef
  have hqrt : q * r = 32 * t ^ 2 + 12 * t + 1 := by rw [hq, hr]; ring
  have hpval : p = 32 * t ^ 2 + 12 * t - 1 := by rw [hpdef, P_form]
  have hp1 : p + 1 = 32 * t ^ 2 + 12 * t := by omega
  have hp2 : p + 2 = q * r := by omega
  have hqp : 5 ≤ q := by omega
  have hrp : 9 ≤ r := by omega
  have hqr2 : 2 ≤ q * r := by nlinarith
  have hqne : q ≠ 2 := by omega
  have hrne : r ≠ 2 := by omega
  refine ⟨hpp, ⟨q, r, hpq, hpr, hp2⟩, ?_, ?_, ?_⟩
  · omega
  · intro hprime
    have hdvd : q ∣ p + 2 := by rw [hp2]; exact dvd_mul_right q r
    rcases hprime.eq_one_or_self_of_dvd q hdvd with h | h
    · omega
    · rw [h] at hp2; nlinarith
  · have hle : 1 ≤ 2 ^ (p + 1) := Nat.one_le_two_pow
    have hpq1 : (2 : ZMod q) ^ (p + 1) = 1 := by
      haveI : Fact q.Prime := ⟨hpq⟩
      have hq0 : (2 : ZMod q) ≠ 0 := by
        intro h0
        have hd : q ∣ 2 := by
          rw [← ZMod.natCast_eq_zero_iff 2 q]
          simpa using h0
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h <;> omega
      have hFq : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
      have hqe : p + 1 = (q - 1) * (8 * t + 3) := by
        have h1 : q - 1 = 4 * t := by omega
        rw [h1, hp1]; ring
      rw [hqe, pow_mul, hFq, one_pow]
    have hpr1 : (2 : ZMod r) ^ (p + 1) = 1 := by
      haveI : Fact r.Prime := ⟨hpr⟩
      have hsq : IsSquare (2 : ZMod r) := by
        rw [ZMod.exists_sq_eq_two_iff hrne]
        left
        show (8 * t + 1) % 8 = 1
        omega
      obtain ⟨a, ha⟩ := hsq
      have ha0 : a ≠ 0 := by
        intro h0
        have h2 : (2 : ZMod r) = 0 := by rw [ha, h0]; simp
        have hd : r ∣ 2 := by
          rw [← ZMod.natCast_eq_zero_iff 2 r]
          simpa using h2
        rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h <;> omega
      have hFr : a ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
      have h2sq : (2 : ZMod r) = a ^ 2 := by rw [pow_two, ha]
      have h4 : (2 : ZMod r) ^ (4 * t) = 1 := by
        rw [h2sq, ← pow_mul, show 2 * (4 * t) = r - 1 by omega, hFr]
      have hqe : p + 1 = 4 * t * (8 * t + 3) := by rw [hp1]; ring
      rw [hqe, pow_mul, h4, one_pow]
    have hdq : q ∣ 2 ^ (p + 1) - 1 := by
      have h0 : ((2 ^ (p + 1) - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hle, Nat.cast_one]
        have hcast : ((2 ^ (p + 1) : ℕ) : ZMod q) = 1 := by
          push_cast
          exact hpq1
        rw [hcast, sub_self]
      exact (ZMod.natCast_eq_zero_iff (2 ^ (p + 1) - 1) q).mp h0
    have hdr : r ∣ 2 ^ (p + 1) - 1 := by
      have h0 : ((2 ^ (p + 1) - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hle, Nat.cast_one]
        have hcast : ((2 ^ (p + 1) : ℕ) : ZMod r) = 1 := by
          push_cast
          exact hpr1
        rw [hcast, sub_self]
      exact (ZMod.natCast_eq_zero_iff (2 ^ (p + 1) - 1) r).mp h0
    have hcop : Nat.Coprime q r := (Nat.coprime_primes hpq hpr).mpr (by omega)
    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hdq hdr
    have hfinal : 2 ^ (p + 1) % (q * r) = 1 := by
      have h2 : 2 ^ (p + 1) = 1 + k * (q * r) := by
        have h' : 2 ^ (p + 1) = q * r * k + 1 := by omega
        rw [h', add_comm, mul_comm (q * r) k]
      rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [show p + 2 - 1 = p + 1 by omega, hp2]
    exact hfinal

/-- Schinzel's Hypothesis H (Schinzel and Sierpiński, 1958), finite-family form. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial ℤ),
    (∀ i, 0 < (f i).leadingCoeff) →
    (∀ i, Irreducible (f i)) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℕ, ∀ i, ¬ (ℓ : ℤ) ∣ (f i).eval (n : ℤ)) →
    Set.Infinite {n : ℕ | ∀ i, Nat.Prime ((f i).eval (n : ℤ)).toNat}

/-- The side conditions of `H1` for the triple `4X+1`, `8X+1`, `32X^2+12X-1`. -/
def H2 : Prop :=
  let v : Fin 3 → Polynomial ℤ := fun i =>
    if i = 0 then C 4 * X + 1
    else if i = 1 then C 8 * X + 1
    else C 32 * X ^ 2 + C 12 * X - 1
  (∀ i, 0 < (v i).leadingCoeff) ∧ (∀ i, Irreducible (v i)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℕ, ∀ i, ¬ (ℓ : ℤ) ∣ (v i).eval (n : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109994.main := by
  intro h1 h2
  let f : Fin 3 → Polynomial ℤ := fun i =>
    if i = 0 then C 4 * X + 1
    else if i = 1 then C 8 * X + 1
    else C 32 * X ^ 2 + C 12 * X - 1
  obtain ⟨hlead, hirr, hadm⟩ := h2
  have hinf := h1 (Fin 3) f hlead hirr hadm
  set T : Set ℕ := {n : ℕ | ∀ i : Fin 3, Nat.Prime ((f i).eval (n : ℤ)).toNat} with hT
  have hTinf : T.Infinite := hinf
  set P : ℕ → ℕ := fun t => (4 * t + 1) * (8 * t + 1) - 2 with hP
  have hT1 : (T ∩ {n : ℕ | 1 ≤ n}).Infinite := by
    have hsub : T \ {0} ⊆ T ∩ {n : ℕ | 1 ≤ n} := by
      intro n hn
      simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq] at hn ⊢
      exact ⟨hn.1, by omega⟩
    exact Set.Infinite.mono hsub (hTinf.sdiff (Set.finite_singleton 0))
  have hP_inj : Set.InjOn P (T ∩ {n : ℕ | 1 ≤ n}) := by
    intro a ha b hb hab
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at ha hb
    simp only [hP] at hab
    rw [P_form a, P_form b] at hab
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · omega
    rcases Nat.eq_zero_or_pos b with h0' | h0'
    · omega
    have hnat : 32 * a ^ 2 + 12 * a = 32 * b ^ 2 + 12 * b := by omega
    have hZ : 32 * (a : ℤ) ^ 2 + 12 * (a : ℤ) = 32 * (b : ℤ) ^ 2 + 12 * (b : ℤ) := by
      exact_mod_cast hnat
    have hfac : ((a : ℤ) - b) * (32 * ((a : ℤ) + (b : ℤ)) + 12) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · omega
    · omega
  have himg : (P '' (T ∩ {n : ℕ | 1 ≤ n})).Infinite :=
    (Set.infinite_image_iff hP_inj).mpr hT1
  refine Set.Infinite.mono ?_ himg
  rintro x ⟨t, ht, rfl⟩
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at ht
  have ht1 : 1 ≤ t := ht.2
  have hq : Nat.Prime (4 * t + 1) := by
    have h := ht.1 0
    have hf0 : f 0 = (C 4 * X + 1 : Polynomial ℤ) := by simp [f]
    rw [hf0, evalP1, toNat1] at h
    exact h
  have hr : Nat.Prime (8 * t + 1) := by
    have h := ht.1 1
    have hf1 : f 1 = (C 8 * X + 1 : Polynomial ℤ) := by simp [f]
    rw [hf1, evalP2, toNat2] at h
    exact h
  have hp : Nat.Prime ((4 * t + 1) * (8 * t + 1) - 2) := by
    have h := ht.1 2
    have hf2 : f 2 = (C 32 * X ^ 2 + C 12 * X - 1 : Polynomial ℤ) := by simp [f]
    rw [hf2, evalP3, toNat3] at h
    rw [P_form]
    exact h
  exact mem_S_of t ht1 hq hr hp

end OMA.R_oeis_a109994_R1

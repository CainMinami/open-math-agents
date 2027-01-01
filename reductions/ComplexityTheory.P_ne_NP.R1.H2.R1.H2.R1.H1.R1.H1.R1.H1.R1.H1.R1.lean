import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reuses the 20-line LSB-first bit-decoding lemma `val_ofFn_testBit` from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R1.lean
-- Credit: @Zauberio

/-!
# Rivest-Shamir-Adleman (1978) RSA e=3 Message Decryption to Private-Key Recovery Reduction

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1` (worst-case hardness
of RSA `e = 3` private-key recovery on balanced distinct-prime semiprimes `p * q` with
`p % 3 = 2` and `q % 3 = 2`) to two obligations:
- `H1`: worst-case hardness of RSA `e = 3` message decryption (cube-root extraction modulo `p * q`)
  on balanced distinct-prime semiprimes `p * q` with `p % 3 = 2` and `q % 3 = 2` (`p, q < 2^n`,
  `m < p * q`).
- `H2`: polynomial-time closure for composing any polynomial-time private-key solver `D` with
  LSB-first binary modular exponentiation
  `(yN, yC) ↦ toBits yN.length ((val yC) ^ (val (D yN)) % max 1 (val yN))`.

Inline inside `theorem main`, for any distinct primes `p, q < 2^n`, any plaintext `m < p * q`, and
any private exponent `0 < d < φ(p * q)` satisfying `(3 * d) % φ(p * q) = 1`, we prove by Fermat's
little theorem and the Chinese Remainder Theorem (handling both coprime and non-coprime `m` without
any `Coprime m (p * q)` restriction) that `(m ^ 3 % (p * q)) ^ d % (p * q) = m`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

private lemma val_ofFn_testBit (k m : ℕ) (hm : m < 2 ^ k) :
    (List.ofFn (fun i : Fin k => m.testBit i.val)).foldr
      (fun b (v : ℕ) => b.toNat + 2 * v) 0 = m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    simp [show m = 0 by omega]
  | succ k ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    have hshift : (fun i : Fin k => m.testBit i.succ.val) =
        (fun i : Fin k => (m / 2).testBit i.val) := by
      funext i
      exact Nat.testBit_succ m i.val
    rw [hshift, ih (m / 2) (by rw [pow_succ'] at hm; omega)]
    have hbit0 : (m.testBit 0).toNat = m % 2 := by
      rw [Nat.testBit_zero]
      by_cases h : m % 2 = 1
      · simp [h]
      · have h0 : m % 2 = 0 := by omega
        simp [h0]
    simp only [Fin.val_zero, hbit0]
    omega

private lemma pow_one_add_mul_prime_sub_one_mod {r m t : ℕ} (hr : r.Prime) :
    m ^ (1 + t * (r - 1)) ≡ m [MOD r] := by
  induction t with
  | zero =>
    simp [Nat.ModEq]
  | succ t ih =>
    by_cases hdiv : r ∣ m
    · rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd (dvd_pow hdiv (by omega)),
        Nat.mod_eq_zero_of_dvd hdiv]
    · have hcop : Nat.Coprime m r := (hr.coprime_iff_not_dvd.mpr hdiv).symm
      have hfermat : m ^ (r - 1) ≡ 1 [MOD r] := by
        simpa [Nat.totient_prime hr] using Nat.ModEq.pow_totient hcop
      have hexp : 1 + (t + 1) * (r - 1) = (1 + t * (r - 1)) + (r - 1) := by ring
      rw [hexp, pow_add]
      simpa [Nat.mul_one] using ih.mul hfermat

private lemma rsa3_decrypt_eq {p q m d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : m < p * q) (hd_inv : (3 * d) % Nat.totient (p * q) = 1) :
    ((m ^ 3 % (p * q)) ^ d) % (p * q) = m := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have htot : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have h3d_mod : (3 * d) % ((p - 1) * (q - 1)) = 1 := htot ▸ hd_inv
  set k := (3 * d) / ((p - 1) * (q - 1))
  have h3d_eq : 3 * d = 1 + k * ((p - 1) * (q - 1)) := by
    have hdm := Nat.div_add_mod (3 * d) ((p - 1) * (q - 1))
    rw [h3d_mod, Nat.mul_comm] at hdm
    change ((3 * d) / ((p - 1) * (q - 1))) * ((p - 1) * (q - 1)) + 1 = 3 * d at hdm
    dsimp only [k]
    omega
  have hmod_p : m ^ (3 * d) ≡ m [MOD p] := by
    have hexp : 3 * d = 1 + (k * (q - 1)) * (p - 1) := by rw [h3d_eq]; ring
    rw [hexp]
    exact pow_one_add_mul_prime_sub_one_mod hp
  have hmod_q : m ^ (3 * d) ≡ m [MOD q] := by
    have hexp : 3 * d = 1 + (k * (p - 1)) * (q - 1) := by rw [h3d_eq]; ring
    rw [hexp]
    exact pow_one_add_mul_prime_sub_one_mod hq
  have hmod_pq : m ^ (3 * d) ≡ m [MOD p * q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_p, hmod_q⟩
  have hc_pow : (m ^ 3 % (p * q)) ^ d ≡ m ^ (3 * d) [MOD p * q] := by
    rw [pow_mul]
    exact (Nat.mod_modEq (m ^ 3) (p * q)).pow d
  have hfinal : (m ^ 3 % (p * q)) ^ d ≡ m [MOD p * q] := hc_pow.trans hmod_pq
  rw [Nat.ModEq, Nat.mod_eq_of_lt hm] at hfinal
  exact hfinal

/-- Worst-case hardness of RSA `e = 3` message decryption (cube-root extraction modulo `p * q`)
on balanced distinct-prime semiprimes `p * q` with `p % 3 = 2` and `q % 3 = 2`: no
polynomial-time algorithm `Dec : (List Bool × List Bool) → List Bool` recovers every `2n`-bit
LSB-first plaintext `m < p * q` from `(toBits (2*n) (p*q), toBits (2*n) (m^3 % (p*q)))`. -/
def H1 : Prop :=
  ∀ Dec : (List Bool × List Bool) → List Bool, IsPolyTime Dec →
    ∃ (n p q m : ℕ), p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 3 = 2 ∧ q % 3 = 2 ∧
      p < 2 ^ n ∧ q < 2 ^ n ∧ m < p * q ∧
      Dec (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val),
           List.ofFn (fun i : Fin (2 * n) => (m ^ 3 % (p * q)).testBit i.val)) ≠
        List.ofFn (fun i : Fin (2 * n) => m.testBit i.val)

/-- Polynomial-time closure: composing any polynomial-time private-key solver
`D : List Bool → List Bool` with LSB-first binary modular exponentiation
`(yN, yC) ↦ toBits yN.length ((val yC) ^ (val (D yN)) % max 1 (val yN))` yields a polynomial-time
algorithm. -/
def H2 : Prop :=
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  ∀ D : List Bool → List Bool, IsPolyTime D →
    IsPolyTime (fun inp : List Bool × List Bool =>
      List.ofFn (fun i : Fin inp.1.length =>
        ((val inp.2) ^ (val (D inp.1)) % max 1 (val inp.1)).testBit i.val))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 D hD
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let Dec : (List Bool × List Bool) → List Bool := fun inp =>
    List.ofFn (fun i : Fin inp.1.length =>
      ((val inp.2) ^ (val (D inp.1)) % max 1 (val inp.1)).testBit i.val)
  obtain ⟨n, p, q, m, hp, hq, hpq, hp3, hq3, hplt, hqlt, hm, hfail⟩ := h1 Dec (h2 D hD)
  refine ⟨n, p, q, hp, hq, hpq, hp3, hq3, hplt, hqlt, ?_⟩
  dsimp only
  rintro ⟨_hDlen, _hd_pos, _hd_lt, hd_inv⟩
  let yN : List Bool := List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val)
  let yC : List Bool := List.ofFn (fun i : Fin (2 * n) => (m ^ 3 % (p * q)).testBit i.val)
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hpq_lt : p * q < 2 ^ (2 * n) := by
    have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    rw [hpow]
    exact Nat.mul_lt_mul'' hplt hqlt
  have hc_lt : m ^ 3 % (p * q) < 2 ^ (2 * n) :=
    lt_trans (Nat.mod_lt _ hpq_pos) hpq_lt
  have hval_N : val yN = p * q := val_ofFn_testBit (2 * n) (p * q) hpq_lt
  have hval_C : val yC = m ^ 3 % (p * q) := val_ofFn_testBit (2 * n) (m ^ 3 % (p * q)) hc_lt
  have hmax : max 1 (p * q) = p * q := Nat.max_eq_right (by omega)
  have hdec_val : (val yC) ^ (val (D yN)) % max 1 (val yN) = m := by
    rw [hval_N, hval_C, hmax]
    exact rsa3_decrypt_eq hp hq hpq hm hd_inv
  have hDec_eq : Dec (yN, yC) = List.ofFn (fun i : Fin (2 * n) => m.testBit i.val) := by
    dsimp only [Dec]
    rw [hdec_val]
    have hlen : yN.length = 2 * n := List.length_ofFn
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
  exact hfail hDec_eq

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

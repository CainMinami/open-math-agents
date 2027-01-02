import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reuses the 20-line LSB-first bit-decoding lemma `val_ofFn_testBit` from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R1.lean
-- Credit: @Zauberio

/-!
# Rivest-Shamir-Adleman (1978) RSA e=3 private-key recovery reduction from Euler totient

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1` (worst-case hardness of
computing Euler's totient `φ(p * q)` in `2n`-bit LSB-first binary on balanced distinct-prime
semiprimes `p * q`) to two obligations:
- `H1`: worst-case hardness of RSA `e = 3` private-key recovery on balanced distinct-prime
  semiprimes `p * q` with `p % 3 = 2` and `q % 3 = 2` (`p, q < 2^n`).
- `H2`: polynomial-time closure for composing any polynomial-time totient solver `T` with the
  LSB-first binary post-processor `w ↦ toBits w.length ((2 * val w + 1) / 3)`.

Inline inside `theorem main`, for any distinct primes `p, q < 2^n` with `p % 3 = 2` and
`q % 3 = 2`, we prove `φ := Nat.totient (p * q) = (p - 1) * (q - 1) ≥ 4`, `φ % 3 = 1`, and
`φ < 2 ^ (2 * n)`, so `d := (2 * φ + 1) / 3` satisfies `3 * d = 2 * φ + 1`, `0 < d < φ`,
`(3 * d) % φ = 1`, and `d < 2 ^ (2 * n)`, making the `2n`-bit LSB-first encoding of `d` a valid
RSA-3 private exponent. (Conversely, any `0 < d < φ` with `(3 * d) % φ = 1` satisfies
`3 * d - 1 = 2 * φ` when `φ % 3 = 1`, so RSA-3 key recovery is equivalent to computing `φ(p * q)`.)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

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

private lemma rsa3_private_exp_props {n p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp3 : p % 3 = 2) (hq3 : q % 3 = 2) (hplt : p < 2 ^ n) (hqlt : q < 2 ^ n) :
    let φ := Nat.totient (p * q)
    let d := (2 * φ + 1) / 3
    φ < 2 ^ (2 * n) ∧ 0 < d ∧ d < φ ∧ (3 * d) % φ = 1 := by
  intro φ d
  have htot : φ = (p - 1) * (q - 1) := by
    change Nat.totient (p * q) = (p - 1) * (q - 1)
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
        Nat.totient_prime hp, Nat.totient_prime hq]
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp_cases : p = 2 ∨ 5 ≤ p := by
    have h4 : ¬ Nat.Prime 4 := by decide
    by_cases hle : p ≤ 4
    · have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · omega
      · exact absurd hp h4
    · exact Or.inr (by omega)
  have hq_cases : q = 2 ∨ 5 ≤ q := by
    have h4 : ¬ Nat.Prime 4 := by decide
    by_cases hle : q ≤ 4
    · have : q = 2 ∨ q = 3 ∨ q = 4 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · omega
      · exact absurd hq h4
    · exact Or.inr (by omega)
  have hphi_ge4 : 4 ≤ φ := by
    rw [htot]
    rcases hp_cases with rfl | hp5
    · rcases hq_cases with rfl | hq5
      · exact absurd rfl hpq
      · omega
    · have h1 : 1 ≤ q - 1 := by omega
      calc
        4 = 4 * 1 := by norm_num
        _ ≤ (p - 1) * (q - 1) := Nat.mul_le_mul (by omega) h1
  have hphi_mod3 : φ % 3 = 1 := by
    rw [htot, Nat.mul_mod]
    have hp1 : (p - 1) % 3 = 1 := by omega
    have hq1 : (q - 1) % 3 = 1 := by omega
    rw [hp1, hq1]
  have hphi_lt : φ < 2 ^ (2 * n) := by
    have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    have hle : (p - 1) * (q - 1) ≤ p * q :=
      Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1)
    have hmul : p * q < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hplt hqlt
    omega
  have h3d : 3 * d = 2 * φ + 1 := by
    change 3 * ((2 * φ + 1) / 3) = 2 * φ + 1
    omega
  have hd_pos : 0 < d := by omega
  have hd_lt : d < φ := by omega
  have hd_inv : (3 * d) % φ = 1 := by
    rw [h3d, show 2 * φ + 1 = 1 + φ * 2 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
  exact ⟨hphi_lt, hd_pos, hd_lt, hd_inv⟩

/-- Worst-case hardness of RSA `e = 3` private-key recovery on balanced distinct-prime semiprimes
`p * q` with `p % 3 = 2` and `q % 3 = 2`: no polynomial-time algorithm outputs a `2n`-bit
LSB-first private exponent `0 < d < φ(p * q)` satisfying `(3 * d) % φ(p * q) = 1` on every such
semiprime. -/
def H1 : Prop :=
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  ∀ D : List Bool → List Bool, IsPolyTime D →
    ∃ (n p q : ℕ), p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 3 = 2 ∧ q % 3 = 2 ∧
      p < 2 ^ n ∧ q < 2 ^ n ∧
      let y := List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val)
      let d := val (D y)
      ¬ ((D y).length = 2 * n ∧ 0 < d ∧ d < Nat.totient (p * q) ∧
        (3 * d) % Nat.totient (p * q) = 1)

/-- Polynomial-time closure: composing any polynomial-time totient solver `T` with the LSB-first
binary post-processor `w ↦ toBits w.length ((2 * val w + 1) / 3)` yields a polynomial-time
algorithm. -/
def H2 : Prop :=
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  ∀ T : List Bool → List Bool, IsPolyTime T →
    IsPolyTime (fun y : List Bool =>
      let w := T y
      List.ofFn (fun i : Fin w.length => ((2 * val w + 1) / 3).testBit i.val))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 T hT
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let D : List Bool → List Bool := fun y =>
    let w := T y
    List.ofFn (fun i : Fin w.length => ((2 * val w + 1) / 3).testBit i.val)
  obtain ⟨n, p, q, hp, hq, hpq, hp3, hq3, hplt, hqlt, hfail⟩ := h1 D (h2 T hT)
  refine ⟨n, p, q, hp, hq, hpq, hplt, hqlt, ?_⟩
  dsimp only
  intro hTeq
  dsimp only at hfail
  obtain ⟨hphi_lt, hd_pos, hd_lt, hd_inv⟩ :=
    rsa3_private_exp_props hp hq hpq hp3 hq3 hplt hqlt
  let y := List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val)
  have hTlen : (T y).length = 2 * n := by
    rw [hTeq, List.length_ofFn]
  have hval_T : val (T y) = Nat.totient (p * q) := by
    dsimp only [val]
    rw [hTeq]
    exact val_ofFn_testBit (2 * n) (Nat.totient (p * q)) hphi_lt
  have hDlen : (D y).length = 2 * n := by
    dsimp only [D]
    rw [List.length_ofFn, hTlen]
  have hd_lt_pow : (2 * val (T y) + 1) / 3 < 2 ^ (T y).length := by
    rw [hTlen, hval_T]
    omega
  have hval_D : val (D y) = (2 * Nat.totient (p * q) + 1) / 3 := by
    dsimp only [D, val]
    rw [val_ofFn_testBit (T y).length ((2 * val (T y) + 1) / 3) hd_lt_pow, hval_T]
  change ¬ ((D y).length = 2 * n ∧ 0 < val (D y) ∧ val (D y) < Nat.totient (p * q) ∧
    (3 * val (D y)) % Nat.totient (p * q) = 1) at hfail
  exact hfail ⟨hDlen, by rw [hval_D]; exact hd_pos, by rw [hval_D]; exact hd_lt,
    by rw [hval_D]; exact hd_inv⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

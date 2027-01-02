import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# RSA (1978) Euler-totient reduction from balanced integer factoring

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1.H1` (worst-case hardness of
factoring balanced `2n`-bit products `p * q` with `2 ≤ p, q < 2^n`) to two obligations:
- `H1`: worst-case hardness of computing Euler's totient `φ(p * q)` in `2n`-bit LSB-first
  binary on balanced distinct-prime semiprimes `p * q` (`p.Prime ∧ q.Prime ∧ p ≠ q ∧ p, q < 2^n`).
- `H2`: polynomial-time closure for composing any poly-time factoring solver `S` with the
  binary Euler-totient post-processor `w ↦ toBits (2 * n) ((val (w.take n) - 1) * (val (w.drop n) - 1))`.

Inline inside `theorem main`, unique prime factorization on distinct-prime semiprimes
establishes that any nontrivial balanced factorization `a * b = p * q` (`2 ≤ a, b`)
satisfies `{a, b} = {p, q}` and hence `(a - 1) * (b - 1) = (p - 1) * (q - 1) = Nat.totient (p * q)`.
(Conversely, `p + q = p * q - φ(p * q) + 1`, so computing `φ(p * q)` is equivalent to factoring
balanced semiprimes.)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ComplexityTheory

private lemma semiprime_totient_eq {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hmul : a * b = p * q) :
    (a - 1) * (b - 1) = Nat.totient (p * q) := by
  have htot : Nat.totient (p * q) = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq),
        Nat.totient_prime hp, Nat.totient_prime hq]
  rw [htot]
  have hdvd : p ∣ a * b := ⟨q, hmul⟩
  rcases hp.dvd_mul.mp hdvd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hkb : k * b = q := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    rcases hq.eq_one_or_self_of_dvd k ⟨b, hkb.symm⟩ with rfl | rfl
    · rw [one_mul] at hkb
      rw [mul_one, hkb]
    · exfalso
      have : b = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by linarith)
      omega
  · have hka : a * k = q := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    rcases hq.eq_one_or_self_of_dvd k ⟨a, by linarith⟩ with rfl | rfl
    · rw [mul_one] at hka
      rw [mul_one, hka, mul_comm]
    · exfalso
      have : a = 1 := Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)
      omega

private lemma ofFn_testBit_congr {k₁ k₂ : ℕ} (hk : k₁ = k₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    List.ofFn (fun i : Fin k₁ => m₁.testBit i.val) =
    List.ofFn (fun i : Fin k₂ => m₂.testBit i.val) := by
  subst hk
  subst hm
  rfl

/-- Worst-case hardness of computing Euler's totient `φ(p * q)` in `2n`-bit LSB-first binary
on balanced distinct-prime semiprimes `p * q` (`p, q < 2^n`). -/
def H1 : Prop :=
  ∀ T : List Bool → List Bool, IsPolyTime T →
    ∃ (n p q : ℕ), p.Prime ∧ q.Prime ∧ p ≠ q ∧ p < 2 ^ n ∧ q < 2 ^ n ∧
      let y := List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val)
      T y ≠ List.ofFn (fun i : Fin (2 * n) => (Nat.totient (p * q)).testBit i.val)

/-- Polynomial-time closure: composing any polynomial-time factoring solver `S` with the
balanced binary post-processor `w ↦ toBits (2 * (w.length / 2)) ((a - 1) * (b - 1))`
yields a polynomial-time algorithm. -/
def H2 : Prop :=
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  ∀ S : List Bool → List Bool, IsPolyTime S →
    IsPolyTime (fun y : List Bool =>
      let w := S y
      let n := w.length / 2
      let a := val (w.take n)
      let b := val (w.drop n)
      List.ofFn (fun i : Fin (2 * n) => ((a - 1) * (b - 1)).testBit i.val))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 S hS
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let T : List Bool → List Bool := fun y =>
    let w := S y
    let n := w.length / 2
    let a := val (w.take n)
    let b := val (w.drop n)
    List.ofFn (fun i : Fin (2 * n) => ((a - 1) * (b - 1)).testBit i.val)
  obtain ⟨n, p, q, hp, hq, hpq, hplt, hqlt, hTne⟩ := h1 T (h2 S hS)
  refine ⟨n, p, q, hp.two_le, hplt, hq.two_le, hqlt, ?_⟩
  dsimp only
  rintro ⟨hSlen, ha2, hb2, hmul⟩
  dsimp only at hTne
  apply hTne
  have hdiv : (S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2 = n := by
    rw [hSlen]
    omega
  have htot := semiprime_totient_eq hp hq hpq ha2 hb2 hmul
  dsimp only [T]
  have hval_eq :
      (val ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).take
        ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2)) - 1) *
      (val ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).drop
        ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2)) - 1) =
      Nat.totient (p * q) := by
    rw [hdiv]
    exact htot
  exact ofFn_testBit_congr (by rw [hdiv]) hval_eq

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R1

import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R1.H1
-- Worst-case balanced prime-factor difference |p - q| computation hardness to balanced integer factoring hardness.

/-!
# Prime-factor difference (`|p - q|`) reduction to balanced integer factoring

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1.H1` (worst-case hardness of
factoring balanced `2n`-bit products `p * q` with `2 ≤ p, q < 2^n`) to:
- `H1`: worst-case hardness of computing the absolute prime-factor difference
  `(p - q) + (q - p) = |p - q|` in `2n`-bit LSB-first binary on balanced distinct-prime
  semiprimes `p * q` (`p, q < 2^n`).
- `H2`: polynomial-time closure of composing a factoring solver `S` with the symmetric
  binary difference post-processor
  `w ↦ toBits (2 * (w.length / 2)) ((a - b) + (b - a))`.

By unique prime factorization, any nontrivial factorization `a * b = p * q` (`2 ≤ a, b`)
satisfies `{a, b} = {p, q}` and hence `(a - b) + (b - a) = (p - q) + (q - p)`.
(Conversely, `((p - q)^2 + 4 * p * q) = (p + q)^2`, so computing `|p - q|` is equivalent to factoring.)
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R3

open ComplexityTheory

private lemma semiprime_diff_eq {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hmul : a * b = p * q) :
    (a - b) + (b - a) = (p - q) + (q - p) := by
  have hdvd : p ∣ a * b := ⟨q, hmul⟩
  rcases hp.dvd_mul.mp hdvd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hkb : k * b = q := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    rcases hq.eq_one_or_self_of_dvd k ⟨b, hkb.symm⟩ with hk1 | hkq
    · rw [hk1, one_mul] at hkb; rw [hk1, mul_one, hkb]
    · exfalso; rw [hkq] at hkb
      have : b = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (by linarith)
      omega
  · have hka : a * k = q := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    rcases hq.eq_one_or_self_of_dvd k ⟨a, by linarith⟩ with hk1 | hkq
    · rw [hk1, mul_one] at hka; rw [hk1, mul_one, hka, add_comm]
    · exfalso; rw [hkq] at hka
      have : a = 1 := Nat.eq_of_mul_eq_mul_right hq.pos (by linarith)
      omega

private lemma ofFn_testBit_congr {k₁ k₂ : ℕ} (hk : k₁ = k₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    List.ofFn (fun i : Fin k₁ => m₁.testBit i.val) =
    List.ofFn (fun i : Fin k₂ => m₂.testBit i.val) := by
  subst hk; subst hm; rfl

/-- Worst-case hardness of computing the prime-factor difference `(p - q) + (q - p)` in
`2n`-bit LSB-first binary on balanced distinct-prime semiprimes `p * q` (`p, q < 2^n`). -/
def H1 : Prop :=
  ∀ T : List Bool → List Bool, IsPolyTime T →
    ∃ (n p q : ℕ), p.Prime ∧ q.Prime ∧ p ≠ q ∧ p < 2 ^ n ∧ q < 2 ^ n ∧
      let y := List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val)
      T y ≠ List.ofFn (fun i : Fin (2 * n) => ((p - q) + (q - p)).testBit i.val)

/-- Polynomial-time closure for composing any factoring solver `S` with symmetric binary
difference post-processing `w ↦ toBits (2 * (w.length / 2)) ((a - b) + (b - a))`. -/
def H2 : Prop :=
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  ∀ S : List Bool → List Bool, IsPolyTime S →
    IsPolyTime (fun y : List Bool =>
      let w := S y
      let n := w.length / 2
      let a := val (w.take n)
      let b := val (w.drop n)
      List.ofFn (fun i : Fin (2 * n) => ((a - b) + (b - a)).testBit i.val))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 S hS
  let val : List Bool → ℕ := fun l => l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0
  let T : List Bool → List Bool := fun y =>
    let w := S y
    let n := w.length / 2
    let a := val (w.take n)
    let b := val (w.drop n)
    List.ofFn (fun i : Fin (2 * n) => ((a - b) + (b - a)).testBit i.val)
  obtain ⟨n, p, q, hp, hq, _, hplt, hqlt, hTne⟩ := h1 T (h2 S hS)
  refine ⟨n, p, q, hp.two_le, hplt, hq.two_le, hqlt, ?_⟩
  dsimp only
  rintro ⟨hSlen, ha2, hb2, hmul⟩
  dsimp only at hTne
  apply hTne
  have hdiv : (S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2 = n := by
    rw [hSlen]; omega
  have hdiff := semiprime_diff_eq hp hq ha2 hb2 hmul
  dsimp only [T]
  have hval_eq :
      (val ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).take
        ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2)) -
       val ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).drop
        ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2))) +
      (val ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).drop
        ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2)) -
       val ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).take
        ((S (List.ofFn (fun i : Fin (2 * n) => (p * q).testBit i.val))).length / 2))) =
      (p - q) + (q - p) := by
    rw [hdiv]; exact hdiff
  exact ofFn_testBit_congr (by rw [hdiv]) hval_eq

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R1_H1_R3

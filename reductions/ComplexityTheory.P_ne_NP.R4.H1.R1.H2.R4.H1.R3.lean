import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1
-- Credit: @Zauberio

/-!
One-bit IND-CPA semantic-security reduction for a hard-core predicate of an injective
polynomial-time function (Goldreich, Foundations of Cryptography, Vol. 1, Construction 5.3.1):

Given an injective poly-time function `f : List Bool → List Bool` and poly-time predicate
`B : List Bool → Bool`, encrypt a message bit `m : Bool` with randomness `x` as the single
ciphertext bitstring
  `Enc(x, m) = (B(x) ^^ m) :: f(x)`.
If a poly-time predictor `pred(n, f(x), r)` predicts `B(x)` with probability `p = 1/2 + ε`,
then the IND-CPA ciphertext distinguisher
  `A(n, ct, r) = decide (pred(n, ct.drop 1, r) = ct.headD false)`
accepts `Enc(x, false)` with probability `p` and accepts `Enc(x, true)` with probability
`1 - p`, achieving exact IND-CPA distinguishing advantage
  `Pr[A(Enc(x, false)) = true] - Pr[A(Enc(x, true)) = true] = 2 * p - 1 = 2 * ε`.
Thus `p ≥ 1/2 + 1/n^k` yields IND-CPA advantage `≥ 2/n^k > 1/n^k` with zero advice loss.

* `H1`: Hard core — existence of an injective poly-time `f` and poly-time `B` whose 1-bit
  encryption `Enc(x, m) = (B(x) ^^ m) :: f(x)` is IND-CPA secure (`Enc(x, false) ≈ Enc(x, true)`)
  against deterministic polynomial-advice distinguishers.
* `H2`: Polynomial-time (`TM2`) closure of the ciphertext distinguisher `A`.
* `H3`: Exact IND-CPA advantage identity `Pr[A(Enc(x, false))] - Pr[A(Enc(x, true))] = 2 * p - 1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R3

open Turing

/-- Hard core: existence of an injective poly-time `f` and poly-time `B` whose 1-bit encryption
`Enc(x, m) = (B(x) ^^ m) :: f(x)` satisfies IND-CPA indistinguishability between `m = false`
and `m = true` against deterministic polynomial-advice distinguishers. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (B : List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) B) ∧
    Function.Injective f ∧
    ∀ (A : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) A) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        |(((Finset.univ.filter fun x : Fin n → Bool =>
            A (n, (B (List.ofFn x) ^^ false) :: f (List.ofFn x), List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ n) -
         (((Finset.univ.filter fun x : Fin n → Bool =>
            A (n, (B (List.ofFn x) ^^ true) :: f (List.ofFn x), List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ n)| < 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the IND-CPA ciphertext distinguisher
`A(n, ct, r) = decide (pred(n, ct.drop 1, r) = ct.headD false)`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (pred : ℕ × List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) pred) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p : ℕ × List Bool × List Bool =>
        decide (pred (p.1, p.2.1.drop 1, p.2.2) = p.2.1.headD false)))

/-- Exact IND-CPA advantage identity:
`Pr[A(Enc(x, false)) = true] - Pr[A(Enc(x, true)) = true] = 2 * Pr[pred(n, f x, r) = B x] - 1`. -/
def H3 : Prop :=
  ∀ (f : List Bool → List Bool) (B : List Bool → Bool)
    (pred : ℕ × List Bool × List Bool → Bool) (n : ℕ) (r : List Bool),
    let A := fun p : ℕ × List Bool × List Bool =>
      decide (pred (p.1, p.2.1.drop 1, p.2.2) = p.2.1.headD false)
    (((Finset.univ.filter fun x : Fin n → Bool =>
        A (n, (B (List.ofFn x) ^^ false) :: f (List.ofFn x), r) = true).card : ℚ) / (2 : ℚ) ^ n) -
    (((Finset.univ.filter fun x : Fin n → Bool =>
        A (n, (B (List.ofFn x) ^^ true) :: f (List.ofFn x), r) = true).card : ℚ) / (2 : ℚ) ^ n) =
    2 * (((Finset.univ.filter fun x : Fin n → Bool =>
        pred (n, f (List.ofFn x), r) = B (List.ofFn x)).card : ℚ) / (2 : ℚ) ^ n) - 1

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4.H1 := by
  rintro ⟨f, B, hf, hB, hinj, hind⟩ hpoly hadv
  refine ⟨f, B, hf, hB, hinj, fun pred advice hpred k => ?_⟩
  let A : ℕ × List Bool × List Bool → Bool := fun p =>
    decide (pred (p.1, p.2.1.drop 1, p.2.2) = p.2.1.headD false)
  have hA := hpoly pred hpred
  obtain ⟨N, hN, hlt⟩ := hind A advice hA k
  refine ⟨N, hN, fun n hn r => ?_⟩
  have hlt_nr := hlt n hn r
  have heq := hadv f B pred n (List.ofFn r)
  dsimp only at heq
  have hle : (((Finset.univ.filter fun x : Fin n → Bool =>
        A (n, (B (List.ofFn x) ^^ false) :: f (List.ofFn x), List.ofFn r) = true).card : ℚ) /
        (2 : ℚ) ^ n) -
      (((Finset.univ.filter fun x : Fin n → Bool =>
        A (n, (B (List.ofFn x) ^^ true) :: f (List.ofFn x), List.ofFn r) = true).card : ℚ) /
        (2 : ℚ) ^ n) < 1 / (n : ℚ) ^ k :=
    lt_of_le_of_lt (le_abs_self _) hlt_nr
  rw [heq] at hle
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := lt_of_lt_of_le hN hn
    exact_mod_cast this
  have hinv_pos : (0 : ℚ) < 1 / (n : ℚ) ^ k := by positivity
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R3

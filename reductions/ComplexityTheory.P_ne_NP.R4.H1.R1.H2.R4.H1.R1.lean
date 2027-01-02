import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1
-- Credit: @Zauberio

/-!
Indistinguishability-to-unpredictability reduction for a hard-core predicate of an injective
polynomial-time function (Goldreich, Foundations of Cryptography, Vol. 1, Proposition 3.3.5):

For an injective poly-time function `f : List Bool → List Bool` and poly-time predicate
`B : List Bool → Bool`, computational indistinguishability of `(f(x), B(x))` from
`(f(x), U_1)` (where `U_1` is an independent uniform bit) implies that `B(x)` is hard-core
for `f`: given any poly-time predictor `pred(n, y, r)`, the distinguisher
  `D(n, y, b :: r) = decide (pred(n, y, r) = b)`
accepts `(f(x), B(x))` with probability `Pr[pred(n, f(x), r) = B(x)]` and accepts
`(f(x), U_1)` with probability *exactly* `1/2`, transferring prediction advantage directly to
distinguishing advantage with zero loss in advice length or security exponent `k`.

* `H1`: Hard core — existence of an injective poly-time `f` and poly-time `B` such that
  `(f(x), B(x))` is computationally indistinguishable from `(f(x), U_1)` against
  deterministic polynomial-advice distinguishers.
* `H2`: Polynomial-time (`TM2`) closure of the prediction-checking distinguisher `D`.
* `H3`: Exact `1/2` ideal acceptance identity and advantage transfer.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R1

open Turing

/-- Hard core: existence of an injective poly-time `f` and poly-time `B` such that
`(f(x), B(x))` is computationally indistinguishable from `(f(x), U_1)` against
deterministic polynomial-advice distinguishers (with the challenge bit packed at the head
of the third argument). -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (B : List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) B) ∧
    Function.Injective f ∧
    ∀ (D : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) D) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        |(((Finset.univ.filter fun x : Fin n → Bool =>
            D (n, f (List.ofFn x), B (List.ofFn x) :: List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ n) -
         ((((Finset.univ.filter fun x : Fin n → Bool =>
            D (n, f (List.ofFn x), false :: List.ofFn r) = true).card : ℚ) +
           ((Finset.univ.filter fun x : Fin n → Bool =>
            D (n, f (List.ofFn x), true :: List.ofFn r) = true).card : ℚ)) /
            (2 * (2 : ℚ) ^ n))| < 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the prediction-checking distinguisher
`D(n, y, b :: r) = decide (pred(n, y, r) = b)`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (pred : ℕ × List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) pred) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p : ℕ × List Bool × List Bool =>
        decide (pred (p.1, p.2.1, p.2.2.drop 1) = p.2.2.headD false)))

/-- Exact `1/2` ideal acceptance identity and advantage transfer for the prediction-checking
distinguisher `D`. -/
def H3 : Prop :=
  ∀ (f : List Bool → List Bool) (B : List Bool → Bool)
    (pred : ℕ × List Bool × List Bool → Bool) (n : ℕ) (r : List Bool),
    let D := fun p : ℕ × List Bool × List Bool =>
      decide (pred (p.1, p.2.1, p.2.2.drop 1) = p.2.2.headD false)
    (((Finset.univ.filter fun x : Fin n → Bool =>
        D (n, f (List.ofFn x), B (List.ofFn x) :: r) = true).card : ℚ) / (2 : ℚ) ^ n) -
    ((((Finset.univ.filter fun x : Fin n → Bool =>
        D (n, f (List.ofFn x), false :: r) = true).card : ℚ) +
      ((Finset.univ.filter fun x : Fin n → Bool =>
        D (n, f (List.ofFn x), true :: r) = true).card : ℚ)) / (2 * (2 : ℚ) ^ n)) =
    (((Finset.univ.filter fun x : Fin n → Bool =>
        pred (n, f (List.ofFn x), r) = B (List.ofFn x)).card : ℚ) / (2 : ℚ) ^ n) - 1 / 2

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4.H1 := by
  rintro ⟨f, B, hf, hB, hinj, hind⟩ hpoly hadv
  refine ⟨f, B, hf, hB, hinj, fun pred advice hpred k => ?_⟩
  let D : ℕ × List Bool × List Bool → Bool := fun p =>
    decide (pred (p.1, p.2.1, p.2.2.drop 1) = p.2.2.headD false)
  have hD := hpoly pred hpred
  obtain ⟨N, hN, hlt⟩ := hind D advice hD k
  refine ⟨N, hN, fun n hn r => ?_⟩
  have hlt_nr := hlt n hn r
  have heq := hadv f B pred n (List.ofFn r)
  dsimp only at heq
  have hle : (((Finset.univ.filter fun x : Fin n → Bool =>
        D (n, f (List.ofFn x), B (List.ofFn x) :: List.ofFn r) = true).card : ℚ) /
        (2 : ℚ) ^ n) -
      ((((Finset.univ.filter fun x : Fin n → Bool =>
        D (n, f (List.ofFn x), false :: List.ofFn r) = true).card : ℚ) +
        ((Finset.univ.filter fun x : Fin n → Bool =>
        D (n, f (List.ofFn x), true :: List.ofFn r) = true).card : ℚ)) /
        (2 * (2 : ℚ) ^ n)) < 1 / (n : ℚ) ^ k :=
    lt_of_le_of_lt (le_abs_self _) hlt_nr
  rw [heq] at hle
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R1

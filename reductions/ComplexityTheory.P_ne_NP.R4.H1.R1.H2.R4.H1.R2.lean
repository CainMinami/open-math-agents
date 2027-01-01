import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1
-- Credit: @Zauberio

/-!
Two-fold XOR direct-product reduction for a hard-core predicate of an injective polynomial-time
function (Yao's XOR Lemma / Goldreich Vol. 1, Section 2.5):

Given an injective poly-time function `f : List Bool → List Bool` and a poly-time predicate
`B : List Bool → Bool`, any predictor `pred(n, f(x), r)` predicting `B(x)` with probability
`p = 1/2 + ε` yields a pair predictor
  `pred2(n, delimit (f x₁) ++ f x₂, r) = pred(n, f x₁, r) ^^ pred(n, f x₂, r)`
that predicts the XOR `B(x₁) ^^ B(x₂)` on independent uniform `(x₁, x₂)` with exact probability
  `p^2 + (1 - p)^2 = 1/2 + 2 * (p - 1/2)^2 = 1/2 + 2 * ε^2`.
Thus if `p ≥ 1/2 + 1/n^k`, then `pred2` succeeds with probability `≥ 1/2 + 2/n^(2*k) ≥ 1/2 + 1/n^(2*k)`,
with zero advice blowup.

* `H1`: Hard core — existence of an injective poly-time `f` and poly-time `B` whose 2-fold XOR
  `B(x₁) ^^ B(x₂)` is hard to predict from `delimit (f x₁) ++ f x₂` against deterministic
  polynomial-advice predictors.
* `H2`: Polynomial-time (`TM2`) closure of the split-and-XOR pair predictor `pred2`.
* `H3`: Exact 2-fold XOR product counting identity `p^2 + (1 - p)^2 = 1/2 + 2 * (p - 1/2)^2`
  and prefix-free delimiter round-trip.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R2

open Turing ComplexityTheory

/-- Hard core: existence of an injective poly-time `f` and poly-time `B` such that
`B(x₁) ^^ B(x₂)` is hard to predict from `delimit (f x₁) ++ f x₂` against deterministic
polynomial-advice predictors. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (B : List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) B) ∧
    Function.Injective f ∧
    ∀ (pred2 : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) pred2) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        (((Finset.univ.filter fun q : (Fin n → Bool) × (Fin n → Bool) =>
          pred2 (n, BitstringEncoding.delimit (f (List.ofFn q.1)) ++ f (List.ofFn q.2),
            List.ofFn r) = (B (List.ofFn q.1) ^^ B (List.ofFn q.2))).card : ℚ) /
          (2 : ℚ) ^ (2 * n)) < 1 / 2 + 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the split-and-XOR pair predictor constructed from `pred`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let unpair : List Bool → List Bool × List Bool := fun raw =>
    match BitstringEncoding.undelimit raw with
    | none => ([], [])
    | some (u, v) => (u, v)
  ∀ (pred : ℕ × List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) pred) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p : ℕ × List Bool × List Bool =>
        let uv := unpair p.2.1
        pred (p.1, uv.1, p.2.2) ^^ pred (p.1, uv.2, p.2.2)))

/-- Exact 2-fold XOR product counting identity and delimiter round-trip:
if `p = Pr_x[pred(n, f x, r) = B x]`, then the split-and-XOR predictor succeeds on
`(x₁, x₂)` with exact probability `1/2 + 2 * (p - 1/2)^2`. -/
def H3 : Prop :=
  let unpair : List Bool → List Bool × List Bool := fun raw =>
    match BitstringEncoding.undelimit raw with
    | none => ([], [])
    | some (u, v) => (u, v)
  ∀ (f : List Bool → List Bool) (B : List Bool → Bool)
    (pred : ℕ × List Bool × List Bool → Bool) (n : ℕ) (r : List Bool),
    let pred2 := fun p : ℕ × List Bool × List Bool =>
      let uv := unpair p.2.1
      pred (p.1, uv.1, p.2.2) ^^ pred (p.1, uv.2, p.2.2)
    let pRate : ℚ :=
      ((Finset.univ.filter fun x : Fin n → Bool =>
        pred (n, f (List.ofFn x), r) = B (List.ofFn x)).card : ℚ) / (2 : ℚ) ^ n
    (((Finset.univ.filter fun q : (Fin n → Bool) × (Fin n → Bool) =>
      pred2 (n, BitstringEncoding.delimit (f (List.ofFn q.1)) ++ f (List.ofFn q.2), r) =
        (B (List.ofFn q.1) ^^ B (List.ofFn q.2))).card : ℚ) / (2 : ℚ) ^ (2 * n)) =
    1 / 2 + 2 * (pRate - 1 / 2) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4.H1 := by
  rintro ⟨f, B, hf, hB, hinj, hxor⟩ hpoly hid
  refine ⟨f, B, hf, hB, hinj, fun pred advice hpred k => ?_⟩
  let unpair : List Bool → List Bool × List Bool := fun raw =>
    match BitstringEncoding.undelimit raw with
    | none => ([], [])
    | some (u, v) => (u, v)
  let pred2 : ℕ × List Bool × List Bool → Bool := fun p =>
    let uv := unpair p.2.1
    pred (p.1, uv.1, p.2.2) ^^ pred (p.1, uv.2, p.2.2)
  have hpred2 := hpoly pred hpred
  obtain ⟨N, hN, hlt⟩ := hxor pred2 advice hpred2 (2 * k)
  refine ⟨N, hN, fun n hn r => ?_⟩
  by_contra hge
  push Not at hge
  have hlt_nr := hlt n hn r
  have heq := hid f B pred n (List.ofFn r)
  dsimp only at heq
  rw [heq] at hlt_nr
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 0 < n := lt_of_lt_of_le hN hn
    exact_mod_cast this
  have hinv_pos : (0 : ℚ) < 1 / (n : ℚ) ^ k := by positivity
  set pRate : ℚ :=
    ((Finset.univ.filter fun x : Fin n → Bool =>
      pred (n, f (List.ofFn x), List.ofFn r) = B (List.ofFn x)).card : ℚ) / (2 : ℚ) ^ n
  have hdiff : 1 / (n : ℚ) ^ k ≤ pRate - 1 / 2 := by linarith
  have hsq : (1 / (n : ℚ) ^ k) ^ 2 ≤ (pRate - 1 / 2) ^ 2 := by nlinarith
  have hpow : (1 / (n : ℚ) ^ k) ^ 2 = 1 / (n : ℚ) ^ (2 * k) := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm k 2]
  have hpow_pos : (0 : ℚ) < 1 / (n : ℚ) ^ (2 * k) := by positivity
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R2

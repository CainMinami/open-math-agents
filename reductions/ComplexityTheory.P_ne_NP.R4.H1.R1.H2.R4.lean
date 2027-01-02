import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2
-- Credit: @Zauberio

/-!
An injective polynomial-time function with a hard-core predicate yields a strong one-way
function against deterministic polynomial-advice inverters (Goldreich, Foundations of
Cryptography, Vol. 1, Proposition 2.5.2):
given an injective poly-time function `f : List Bool → List Bool` and a poly-time predicate
`B : List Bool → Bool` that cannot be predicted from `(n, f x, r)` with probability
`≥ 1/2 + 1/n^k` by any poly-time predictor with polynomial advice, any inverter `invert`
succeeding on `f` with probability `≥ 1/n^k` yields a predictor:
  `pred (n, y, b :: r) = let x' := invert (n, y, r); if decide (f x' = y) then B x' else b`.
Whenever `invert` succeeds (`f x' = f x`), injectivity forces `x' = x` so `B x' = B x`.
On the remaining inputs where `invert` fails, averaging over the two fallback bits
`b ∈ {false, true}` (packed as a single extra bit of advice) guarantees success probability
`≥ 1/2 + (1/n^k) / 2 ≥ 1/2 + 1/n^(k+1)` for `n ≥ 2`, contradicting the hard-core property.
* `H1`: Existence of an injective poly-time function `f` with a poly-time hard-core predicate `B`.
* `H2`: Polynomial-time closure of the verification-guided predictor built from `f`, `B`, `invert`.
* `H3`: Counting and 1-bit fallback averaging bound transferring inversion rate `≥ 1/n^k` to
  prediction rate `≥ 1/2 + 1/n^(k+1)` for `n ≥ 2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4

open Turing

private lemma list_ofFn_cons {c : ℕ} (b : Bool) (r : Fin c → Bool) :
    ∃ r' : Fin (1 + c) → Bool, List.ofFn r' = b :: List.ofFn r := by
  let L : List Bool := b :: List.ofFn r
  have hL : L.length = 1 + c := by
    simp [L, List.length_ofFn]
    omega
  refine ⟨fun i => L[i.val]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp [List.length_ofFn, L]
    omega
  · intro i hi1 hi2
    simp [List.getElem_ofFn, L]

/-- Existence of an injective polynomial-time function `f : List Bool → List Bool` with a
polynomial-time hard-core predicate `B : List Bool → Bool` secure against deterministic
polynomial-advice predictors. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (B : List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) B) ∧
    Function.Injective f ∧
    ∀ (pred : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) pred) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ r : Fin (advice.eval n) → Bool,
        (((Finset.univ.filter fun x : Fin n → Bool =>
          pred (n, f (List.ofFn x), List.ofFn r) = B (List.ofFn x)).card : ℚ) /
          (2 : ℚ) ^ n) < 1 / 2 + 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of the verification-guided hard-core predictor constructed from
`f`, `B`, and an inverter `invert` (unpacking a 1-bit fallback `b = r'.headD false` and
remaining advice `r = r'.drop 1`). -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f : List Bool → List Bool) (B : List Bool → Bool)
    (invert : ℕ × List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime id id f) →
    Nonempty (TM2ComputableInPolyTime id (fun b : Bool => [b]) B) →
    Nonempty (TM2ComputableInPolyTime enc id invert) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p : ℕ × List Bool × List Bool =>
        let b := p.2.2.headD false
        let r := p.2.2.drop 1
        let x' := invert (p.1, p.2.1, r)
        if decide (f x' = p.2.1) then B x' else b))

/-- Counting and 1-bit fallback averaging bound: if an inverter succeeds on an injective
function `f` with probability `≥ 1 / n^k` for `n ≥ 2`, then one of the two fallback bits
`b ∈ {false, true}` predicts `B(x)` with probability `≥ 1/2 + 1 / n^(k + 1)`. -/
def H3 : Prop :=
  ∀ (f : List Bool → List Bool) (B : List Bool → Bool)
    (invert : ℕ × List Bool × List Bool → List Bool),
    Function.Injective f →
    ∀ (k n : ℕ), 2 ≤ n → ∀ r : List Bool,
      (((Finset.univ.filter fun x : Fin n → Bool =>
        let y := f (List.ofFn x)
        f (invert (n, y, r)) = y).card : ℚ) / (2 : ℚ) ^ n) ≥ 1 / (n : ℚ) ^ k →
      ∃ b : Bool,
        (((Finset.univ.filter fun x : Fin n → Bool =>
          let y := f (List.ofFn x)
          let x' := invert (n, y, r)
          (if decide (f x' = y) then B x' else b) = B (List.ofFn x)).card : ℚ) /
          (2 : ℚ) ^ n) ≥ 1 / 2 + 1 / (n : ℚ) ^ (k + 1)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1.H2 := by
  rintro ⟨f, B, hf, hB, hinj, hhc⟩ hpoly havg
  refine ⟨f, hf, fun invert coins hi k => ?_⟩
  let pred : ℕ × List Bool × List Bool → Bool := fun p =>
    let b := p.2.2.headD false
    let r := p.2.2.drop 1
    let x' := invert (p.1, p.2.1, r)
    if decide (f x' = p.2.1) then B x' else b
  have hpred : Nonempty (TM2ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
      (fun b : Bool => [b]) pred) := hpoly f B invert hf hB hi
  obtain ⟨N₁, hN₁, hhc_lt⟩ := hhc pred (1 + coins) hpred (k + 1)
  refine ⟨max N₁ 2, lt_of_lt_of_le (by omega : 0 < 2) (le_max_right _ _), fun n hn r => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : 2 ≤ n := le_trans (le_max_right _ _) hn
  by_contra hnot
  push Not at hnot
  obtain ⟨b, hb⟩ := havg f B invert hinj k n hn₂ (List.ofFn r) hnot
  have hsum : 1 + coins.eval n = (1 + coins).eval n := by
    simp [Polynomial.eval_add, Polynomial.eval_one]
  obtain ⟨r'0, hr'0⟩ := list_ofFn_cons b r
  let r' : Fin ((1 + coins).eval n) → Bool := fun i => r'0 (i.cast hsum.symm)
  have hr' : List.ofFn r' = b :: List.ofFn r := by
    have h1 : List.ofFn r' = List.ofFn r'0 := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn, hsum]
      · intro i hi1 hi2
        simp [r', List.getElem_ofFn]
    exact h1.trans hr'0
  have hlt := hhc_lt n hn₁ r'
  have hpred_eq : ∀ x : Fin n → Bool,
      pred (n, f (List.ofFn x), List.ofFn r') =
      let y := f (List.ofFn x)
      let x' := invert (n, y, List.ofFn r)
      if decide (f x' = y) then B x' else b := by
    intro x
    dsimp only [pred]
    rw [hr']
    rfl
  have hfilt_eq :
      (Finset.univ.filter fun x : Fin n → Bool =>
        pred (n, f (List.ofFn x), List.ofFn r') = B (List.ofFn x)) =
      (Finset.univ.filter fun x : Fin n → Bool =>
        let y := f (List.ofFn x)
        let x' := invert (n, y, List.ofFn r)
        (if decide (f x' = y) then B x' else b) = B (List.ofFn x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpred_eq x]
  rw [hfilt_eq] at hlt
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4

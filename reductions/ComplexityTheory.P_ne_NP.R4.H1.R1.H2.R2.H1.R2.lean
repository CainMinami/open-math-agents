import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1
-- Credit: @Zauberio

/-!
Yao's Next-Bit Unpredictability Theorem (1982; Goldreich, Foundations of Cryptography, Vol. 1,
Theorem 3.3.7) for length-doubling pseudorandom generators against deterministic tests with
polynomial advice (`ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1`):

A length-doubling polynomial-time function `f : List Bool → List Bool` (`(f x).length = 2 * x.length`)
is pseudorandom against deterministic polynomial-advice tests if it is next-bit unpredictable:
given any distinguisher `test(n, y, r)` achieving advantage `≥ (1 / n^k) / 2` between `f(U_n)` and
`U_{2n}`, a `2*n`-step hybrid telescoping argument over `(f x).take j ++ y.drop j` yields an index
`i < 2*n`, a fixed suffix `w` of length `2*n - 1 - i`, and a probe bit `b0 : Bool` (all packed into
`2*n + advice.eval n` advice bits) such that the next-bit predictor
  `pred(n, pref, b0 :: w ++ pad ++ r) = if test(n, pref ++ b0 :: w, r) then b0 else !b0`
predicts `(f x)[i]` from `(f x).take i` with probability `≥ 1/2 + 1 / (4 * n^(k + 1)) ≥ 1/2 + 1 / n^(k + 2)`
for all `n ≥ 4`.

* `H1`: Hard core — existence of a length-doubling poly-time `f` that is next-bit unpredictable
  against deterministic polynomial-advice predictors at every position `i < 2 * n`.
* `H2`: Polynomial-time (`TM2`) closure of Yao's next-bit predictor `pred` built from `test`.
* `H3`: Yao's hybrid telescoping and averaging bound transferring distinguishing advantage
  `≥ (1 / n^k) / 2` to next-bit prediction rate `≥ 1/2 + 1 / n^(k + 2)` for `n ≥ 4`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R2

open Turing

private lemma pack_advice {c : ℕ} (n i : ℕ) (hi : i < 2 * n) (b0 : Bool) (w : List Bool)
    (hw : w.length = 2 * n - 1 - i) (r : Fin c → Bool) :
    ∃ r' : Fin (2 * n + c) → Bool,
      List.ofFn r' = b0 :: w ++ List.replicate i false ++ List.ofFn r := by
  let L : List Bool := b0 :: w ++ List.replicate i false ++ List.ofFn r
  have hL : L.length = 2 * n + c := by
    simp [L, List.length_append, List.length_cons, List.length_replicate, List.length_ofFn, hw]
    omega
  refine ⟨fun j => L[j.val]'(by omega), ?_⟩
  change List.ofFn (fun j : Fin (2 * n + c) => L[j.val]'(by omega)) = L
  apply List.ext_getElem
  · rw [List.length_ofFn, hL]
  · intro j hj1 hj2
    simp [List.getElem_ofFn]

/-- Hard core: existence of a length-doubling poly-time function `f` that is next-bit
unpredictable against deterministic polynomial-advice predictors at every bit position `i < 2*n`. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) ∧ (∀ x, (f x).length = 2 * x.length) ∧
    ∀ (pred : ℕ × List Bool × List Bool → Bool) (advice : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) pred) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ i : ℕ, i < 2 * n →
        ∀ r : Fin (advice.eval n) → Bool,
          (((Finset.univ.filter fun x : Fin n → Bool =>
            pred (n, (f (List.ofFn x)).take i, List.ofFn r) =
              ((f (List.ofFn x))[i]?.getD false)).card : ℚ) / (2 : ℚ) ^ n) <
          1 / 2 + 1 / (n : ℚ) ^ k

/-- Polynomial-time closure of Yao's next-bit predictor constructed from a distinguisher `test`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool → Bool),
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b]) test) →
    Nonempty (TM2ComputableInPolyTime enc (fun b : Bool => [b])
      (fun p : ℕ × List Bool × List Bool =>
        let b0 := p.2.2.headD false
        let tail := p.2.2.drop 1
        let w := tail.take (2 * p.1 - 1 - p.2.1.length)
        let r := tail.drop (2 * p.1 - 1)
        if test (p.1, p.2.1 ++ b0 :: w, r) then b0 else !b0))

/-- Yao's hybrid telescoping and averaging bound: if `test` distinguishes `f(U_n)` from `U_{2n}`
with advantage `≥ (1 / n^k) / 2` for `n ≥ 4`, then there exist `i < 2*n`, a probe bit `b0`,
and a suffix `w` of length `2*n - 1 - i` such that Yao's next-bit predictor succeeds at position
`i` with probability `≥ 1/2 + 1 / n^(k + 2)`. -/
def H3 : Prop :=
  ∀ (f : List Bool → List Bool), (∀ x, (f x).length = 2 * x.length) →
    ∀ (test : ℕ × List Bool × List Bool → Bool) (k n : ℕ), 4 ≤ n → ∀ r : List Bool,
      ((Finset.univ.filter fun x : Fin n → Bool =>
        test (n, f (List.ofFn x), r) = true).card : ℚ) / 2 ^ n ≥
      ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
        test (n, List.ofFn y, r) = true).card : ℚ) / 2 ^ (2 * n) +
        (1 / (n : ℚ) ^ k) / 2 →
      ∃ (i : ℕ), i < 2 * n ∧ ∃ (b0 : Bool) (w : List Bool), w.length = 2 * n - 1 - i ∧
        (((Finset.univ.filter fun x : Fin n → Bool =>
          (if test (n, (f (List.ofFn x)).take i ++ b0 :: w, r) then b0 else !b0) =
            ((f (List.ofFn x))[i]?.getD false)).card : ℚ) / (2 : ℚ) ^ n) ≥
        1 / 2 + 1 / (n : ℚ) ^ (k + 2)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2.H1 := by
  rintro ⟨f, hf, hlen, hunpred⟩ hpoly hyao
  refine ⟨f, hf, hlen, fun test advice htest k => ?_⟩
  let pred : ℕ × List Bool × List Bool → Bool := fun p =>
    let b0 := p.2.2.headD false
    let tail := p.2.2.drop 1
    let w := tail.take (2 * p.1 - 1 - p.2.1.length)
    let r := tail.drop (2 * p.1 - 1)
    if test (p.1, p.2.1 ++ b0 :: w, r) then b0 else !b0
  have hpred := hpoly test htest
  let adv' : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + advice
  obtain ⟨N₁, hN₁, hlt⟩ := hunpred pred adv' hpred (k + 2)
  refine ⟨max N₁ 4, lt_of_lt_of_le (by omega : 0 < 4) (le_max_right _ _), fun n hn r => ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₄ : 4 ≤ n := le_trans (le_max_right _ _) hn
  by_contra hge
  push Not at hge
  obtain ⟨i, hi, b0, w, hw, hrate⟩ := hyao f hlen test k n hn₄ (List.ofFn r) hge
  have hsum : 2 * n + advice.eval n = adv'.eval n := by
    simp [adv', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  obtain ⟨r'0, hr'0⟩ := pack_advice n i hi b0 w hw r
  let r' : Fin (adv'.eval n) → Bool := fun j => r'0 (j.cast hsum.symm)
  have hr' : List.ofFn r' = b0 :: w ++ List.replicate i false ++ List.ofFn r := by
    have h1 : List.ofFn r' = List.ofFn r'0 := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn, hsum]
      · intro j hj1 hj2
        simp [r', List.getElem_ofFn]
    exact h1.trans hr'0
  have hlt_nr := hlt n hn₁ i hi r'
  have hpred_eq : ∀ x : Fin n → Bool,
      pred (n, (f (List.ofFn x)).take i, List.ofFn r') =
      if test (n, (f (List.ofFn x)).take i ++ b0 :: w, List.ofFn r) then b0 else !b0 := by
    intro x
    dsimp only [pred]
    rw [hr']
    have hfx_len : (f (List.ofFn x)).length = 2 * n := by
      rw [hlen, List.length_ofFn]
    have hpref_len : ((f (List.ofFn x)).take i).length = i := by
      rw [List.length_take, hfx_len]
      omega
    have hhead : (b0 :: w ++ List.replicate i false ++ List.ofFn r).headD false = b0 := rfl
    have hdrop1 : (b0 :: w ++ List.replicate i false ++ List.ofFn r).drop 1 =
        w ++ List.replicate i false ++ List.ofFn r := rfl
    have htake : (w ++ List.replicate i false ++ List.ofFn r).take (2 * n - 1 - i) = w := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdropR : (w ++ List.replicate i false ++ List.ofFn r).drop (2 * n - 1) = List.ofFn r := by
      have hwl : (w ++ List.replicate i false).length = 2 * n - 1 := by
        simp [List.length_append, List.length_replicate, hw]
        omega
      rw [← hwl, List.drop_left]
    rw [hpref_len, hhead, hdrop1, htake, hdropR]
  have hfilt_eq :
      (Finset.univ.filter fun x : Fin n → Bool =>
        pred (n, (f (List.ofFn x)).take i, List.ofFn r') = ((f (List.ofFn x))[i]?.getD false)) =
      (Finset.univ.filter fun x : Fin n → Bool =>
        (if test (n, (f (List.ofFn x)).take i ++ b0 :: w, List.ofFn r) then b0 else !b0) =
          ((f (List.ofFn x))[i]?.getD false)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpred_eq x]
  rw [hfilt_eq] at hlt_nr
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R2

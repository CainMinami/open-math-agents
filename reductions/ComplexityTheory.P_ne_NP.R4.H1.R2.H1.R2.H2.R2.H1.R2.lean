import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R2.H1
-- Credit: @Zauberio

/-!
# Quarter-Totient Reduction (`φ(p * q) / 4`) → Average-Case Euler Totient Hardness (`ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R2.H1.R2`)

Reduces average-case hardness of computing Euler's totient `φ(p * q) = (p - 1) * (q - 1)` on
products of distinct primes `p ≠ q < 2^m` (`R4.H1.R2.H1.R2.H2.R2.H1`) to computing the shifted
quotient `φ(p * q) / 4` (`H1`). Because little-endian binary decoding satisfies
`val (l.drop 2) = val l / 4`, dropping the lowest `2` bits from any totient algorithm's
output immediately recovers `φ(p * q) / 4` with zero loss of prime pairs or hardness
exponent. Conversely, given `φ(p * q) / 4` and `N = p * q`, there are at most `2`
even candidates for `φ(p * q)`, so `H1` is polynomial-time equivalent to factoring `p * q`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R2

open ComplexityTheory Turing

private lemma val_drop_one (l : List Bool) :
    List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (l.drop 1) =
      List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 l / 2 := by
  cases l with
  | nil => rfl
  | cons b bs =>
    simp only [List.drop_succ_cons, List.drop_zero, List.foldr_cons]
    cases b <;> simp <;> omega

private lemma val_drop_k (l : List Bool) (k : ℕ) :
    List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (l.drop k) =
      List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 l / 2 ^ k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega, ← List.drop_drop, ih, val_drop_one, Nat.div_div_eq_div_mul,
      show 2 * 2 ^ k = 2 ^ (1 + k) by ring]

/-- Average-case hardness of computing `φ(p * q) / 4` on distinct primes `p ≠ q < 2^m`. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ e : ℕ, ∀ (qtot : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id qtot) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter fun pq => pq.1 ≠ pq.2
      1 / (m : ℚ) ^ e ≤
        (((PP ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter
          fun t =>
            val (qtot (m, Computability.encodeNat (t.1.1 * t.1.2), List.ofFn t.2)) ≠
              ((t.1.1 - 1) * (t.1.2 - 1)) / 4).card : ℚ) /
          ((PP.card * 2 ^ coins.eval m : ℕ) : ℚ)

/-- Linear-time `FinTM2` closure of dropping the `2` least-significant output bits. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ tot : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id tot) →
    Nonempty (TM2ComputableInPolyTime enc id fun p => (tot p).drop 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2.H1 := by
  rintro ⟨e, hqtot⟩ hDrop
  refine ⟨e, fun tot coins htot => ?_⟩
  obtain ⟨M, hM⟩ := hqtot (fun p => (tot p).drop 2) coins (hDrop tot htot)
  refine ⟨M, fun m hm => ?_⟩
  let P := (Finset.range (2 ^ m)).filter Nat.Prime
  let PP := (P ×ˢ P).filter fun pq => pq.1 ≠ pq.2
  have hsub :
      ((PP ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
          ((tot (m, Computability.encodeNat (t.1.1 * t.1.2), List.ofFn t.2)).drop 2) ≠
          ((t.1.1 - 1) * (t.1.2 - 1)) / 4) ⊆
      ((PP ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
          (tot (m, Computability.encodeNat (t.1.1 * t.1.2), List.ofFn t.2)) ≠
          (t.1.1 - 1) * (t.1.2 - 1)) := by
    intro t ht
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hmem, fun heq => hbad ?_⟩
    rw [val_drop_k, heq]
    norm_num
  have hcard : (((PP ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
          ((tot (m, Computability.encodeNat (t.1.1 * t.1.2), List.ofFn t.2)).drop 2) ≠
          ((t.1.1 - 1) * (t.1.2 - 1)) / 4).card : ℚ) ≤
      (((PP ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
          (tot (m, Computability.encodeNat (t.1.1 * t.1.2), List.ofFn t.2)) ≠
          (t.1.1 - 1) * (t.1.2 - 1)).card : ℚ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact (hM m hm).trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _))

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R2

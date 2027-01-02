import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2
-- Credit: @Zauberio

/-!
# Prime-Factor Sum (`p + q`) Reduction → Prime-Product Factoring Hardness (`R4.H1.R2.H1.R2.H2.R3`)

Reduces average-case hardness of factoring products `p * q` of two uniform primes `p, q < 2^m`
(`OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H2`) directly to average-case hardness of
computing the prime-factor sum `p + q` from `N = p * q` (which is polynomial-time equivalent to
factoring `p * q` via the quadratic formula `p, q = ((p + q) ± √((p + q)^2 - 4 * N)) / 2`).

Given any polynomial-time factoring algorithm `factor` returning a nontrivial divisor `d` of
`N = p * q`, we have `d = p` or `d = q` (even when `p = q`), so `d + N / d = p + q` with ZERO
loss of prime pairs and ZERO loss in the failure-probability exponent `e`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R3

open ComplexityTheory Turing

private lemma val_encodePosNum (n : PosNum) :
    List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    change 2 * List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodePosNum n) + 0 = _
    rw [ih, PosNum.cast_bit0]; omega
  | bit1 n ih =>
    change 2 * List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodePosNum n) + 1 = _
    rw [ih, PosNum.cast_bit1]; omega

private lemma val_encodeNat (n : ℕ) :
    List.foldr (fun b acc => 2 * acc + cond b 1 0) 0 (Computability.encodeNat n) = n := by
  unfold Computability.encodeNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hn : (n : Num) with
  | zero =>
    rw [hn] at hcast
    have h0 : n = 0 := by simpa using hcast.symm
    subst h0; rfl
  | pos p =>
    simp only [Computability.encodeNum]
    rw [val_encodePosNum]
    rw [hn] at hcast
    simpa using hcast

private lemma nontrivial_divisor_of_prime_mul {p q d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd1 : 1 < d) (hdN : d < p * q) (hdvd : d ∣ p * q) :
    d = p ∨ d = q := by
  rcases hdvd with ⟨k, hk⟩
  have hpdvd : p ∣ d * k := ⟨q, hk.symm⟩
  rcases hp.dvd_mul.mp hpdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · subst hc
    have hck : c * k = q := by
      have : p * (c * k) = p * q := by rw [← mul_assoc]; exact hk.symm
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases hq.eq_one_or_self_of_dvd c ⟨k, hck.symm⟩ with hc1 | hcq
    · left; simp [hc1]
    · exfalso
      rw [hcq] at hck
      have hk1 : k = 1 := by
        have : q * k = q * 1 := by simpa using hck
        exact Nat.eq_of_mul_eq_mul_left hq.pos this
      rw [hcq] at hdN
      exact lt_irrefl _ hdN
  · subst hc
    have hdc : d * c = q := by
      have : p * (d * c) = p * q := by
        calc p * (d * c) = d * (p * c) := by ring
          _ = p * q := hk.symm
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    rcases hq.eq_one_or_self_of_dvd d ⟨c, hdc.symm⟩ with rfl | rfl
    · omega
    · right; rfl

private lemma sum_from_div {p q d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd1 : 1 < d) (hdN : d < p * q) (hdvd : d ∣ p * q) :
    d + p * q / d = p + q := by
  rcases nontrivial_divisor_of_prime_mul hp hq hd1 hdN hdvd with rfl | rfl
  · rw [Nat.mul_div_cancel_left q hp.pos]
  · rw [Nat.mul_div_cancel p hq.pos, add_comm]

/-- Hard core: average-case hardness of computing the prime-factor sum `p + q` from `p * q`
for uniform primes `p, q < 2^m`. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ e : ℕ, ∀ (sumAlg : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id sumAlg) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      1 / (m : ℚ) ^ e ≤
        (((P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter
          fun t =>
            val (sumAlg (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2)) ≠
              t.1 + t.2.1).card : ℚ) /
          ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ)

/-- Polynomial-time `TM2` closure of the prime-sum extractor `(N, d) ↦ d + N / d`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∀ factor : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id factor) →
    Nonempty (TM2ComputableInPolyTime enc id fun p =>
      let N := val p.2.1
      let d := val (factor p)
      if d = 0 then [] else Computability.encodeNat (d + N / d))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H2 := by
  rintro ⟨e, hsum⟩ hWrap
  refine ⟨e, ?_⟩
  intro factor coins hfac
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let sumAlg : ℕ × List Bool × List Bool → List Bool := fun p =>
    let N := val p.2.1
    let d := val (factor p)
    if d = 0 then [] else Computability.encodeNat (d + N / d)
  obtain ⟨M, hM⟩ := hsum sumAlg coins (hWrap factor hfac)
  refine ⟨M, ?_⟩
  intro m hm
  let P := (Finset.range (2 ^ m)).filter Nat.Prime
  have hsub :
      ((P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        val (sumAlg (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2)) ≠
          t.1 + t.2.1) ⊆
      ((P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        let d := val (factor (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2))
        ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1)) := by
    intro t ht
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp ht
    have hp : Nat.Prime t.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
    have hq : Nat.Prime t.2.1 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1).2
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    dsimp only
    rintro ⟨hd1, hdN, hdvd⟩
    apply hbad
    have hval_enc : ∀ k, val (Computability.encodeNat k) = k := val_encodeNat
    dsimp only [sumAlg]
    rw [hval_enc, if_neg (by omega), hval_enc]
    exact sum_from_div hp hq hd1 hdN hdvd
  have hcard : (((P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        val (sumAlg (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2)) ≠
          t.1 + t.2.1).card : ℚ) ≤
      (((P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
        let d := val (factor (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2))
        ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1)).card : ℚ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact (hM m hm).trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _))

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R3

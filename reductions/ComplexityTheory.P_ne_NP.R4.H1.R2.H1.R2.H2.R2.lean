import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2
-- Credit: @Zauberio

/-!
# Miller (1976) Euler Totient Reduction: `φ(p * q)` Hardness → Prime-Product Factoring Hardness (`R4.H1.R2.H1.R2.H2.R2`)

Reduces average-case hardness of factoring products `p * q` of two uniform primes `p, q < 2^m`
(`OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H2`) to average-case hardness of computing
Euler's totient `φ(p * q) = (p - 1) * (q - 1)` on distinct primes `p ≠ q < 2^m`.

Given any polynomial-time factoring algorithm `factor` returning a nontrivial divisor `d` of
`N = p * q`, we have `d = p` or `d = q`, hence `d + N / d = p + q` and
`N + 1 - (d + N / d) = (p - 1) * (q - 1) = φ(p * q)` (requiring only one division, addition,
and subtraction — no multiplication).

Because distinct prime pairs satisfy `PP.card = P.card * (P.card - 1) ≥ P.card^2 / 2` for all
`m ≥ 3` (as `2, 3 ∈ P`), any `1 / m^e` lower bound on totient computation failure over distinct
primes implies a `1 / m^(e + 1)` lower bound on factoring failure over all prime pairs.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2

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

private lemma totient_from_div_sub {p q d : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd1 : 1 < d) (hdN : d < p * q) (hdvd : d ∣ p * q) :
    p * q + 1 - (d + p * q / d) = (p - 1) * (q - 1) := by
  have hsum : d + p * q / d = p + q := by
    rcases nontrivial_divisor_of_prime_mul hp hq hd1 hdN hdvd with rfl | rfl
    · rw [Nat.mul_div_cancel_left q hp.pos]
    · rw [Nat.mul_div_cancel p hq.pos, add_comm]
  rw [hsum]
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  have hle : p + q ≤ p * q + 1 := by nlinarith [hp.two_le, hq.two_le]
  zify [hp1, hq1, hle]
  ring

private lemma distinct_pairs_card {α : Type*} [DecidableEq α] (P : Finset α) :
    ((P ×ˢ P).filter fun pq => pq.1 ≠ pq.2).card + P.card = P.card * P.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := P ×ˢ P) (fun pq => pq.1 ≠ pq.2)
  rw [Finset.card_product] at hpart
  have hdiag : ((P ×ˢ P).filter fun pq => ¬ pq.1 ≠ pq.2).card = P.card := by
    refine Finset.card_bij (fun pq _ => pq.1) ?_ ?_ ?_
    · intro pq hpq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
    · intro a ha b hb heq
      have ha' : a.1 = a.2 := by simpa using (Finset.mem_filter.mp ha).2
      have hb' : b.1 = b.2 := by simpa using (Finset.mem_filter.mp hb).2
      exact Prod.ext heq (ha'.symm.trans (heq.trans hb'))
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, by simp⟩, rfl⟩
  rw [hdiag] at hpart
  exact hpart

/-- Hard core: average-case hardness of computing Euler's totient `φ(p * q) = (p - 1) * (q - 1)`
on products `p * q` of uniform distinct primes `p ≠ q < 2^m`. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ e : ℕ, ∀ (tot : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id tot) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter fun pq => pq.1 ≠ pq.2
      1 / (m : ℚ) ^ e ≤
        (((PP ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter
          fun t =>
            val (tot (m, Computability.encodeNat (t.1.1 * t.1.2), List.ofFn t.2)) ≠
              (t.1.1 - 1) * (t.1.2 - 1)).card : ℚ) /
          ((PP.card * 2 ^ coins.eval m : ℕ) : ℚ)

/-- Polynomial-time `TM2` closure of the totient extractor `(N, d) ↦ N + 1 - (d + N / d)`. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∀ factor : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id factor) →
    Nonempty (TM2ComputableInPolyTime enc id fun p =>
      let N := val p.2.1
      let d := val (factor p)
      if d = 0 then [] else Computability.encodeNat (N + 1 - (d + N / d)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2.H2 := by
  rintro ⟨e, htot⟩ hWrap
  refine ⟨e + 1, ?_⟩
  intro factor coins hfac
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let tot : ℕ × List Bool × List Bool → List Bool := fun p =>
    let N := val p.2.1
    let d := val (factor p)
    if d = 0 then [] else Computability.encodeNat (N + 1 - (d + N / d))
  obtain ⟨M, hM⟩ := htot tot coins (hWrap factor hfac)
  refine ⟨max M 3, ?_⟩
  intro m hm
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hm3 : 3 ≤ m := le_trans (le_max_right _ _) hm
  let P := (Finset.range (2 ^ m)).filter Nat.Prime
  let PP := (P ×ˢ P).filter fun pq => pq.1 ≠ pq.2
  have h28 : 8 ≤ 2 ^ m := calc 8 = 2 ^ 3 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
  have h2P : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h3P : 3 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩
  have hP2 : 2 ≤ P.card := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (by decide : 2 ≤ ({2, 3} : Finset ℕ).card).trans (Finset.card_le_card hsub)
  have hPP_eq : PP.card + P.card = P.card * P.card := distinct_pairs_card P
  have hP2_le_2PP : P.card * P.card ≤ 2 * PP.card := by nlinarith
  have hPP_pos : 0 < PP.card := by nlinarith
  let FailTot := (PP ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
    val (tot (m, Computability.encodeNat (t.1.1 * t.1.2), List.ofFn t.2)) ≠
      (t.1.1 - 1) * (t.1.2 - 1)
  let FailFac := (P ×ˢ P ×ˢ (Finset.univ : Finset (Fin (coins.eval m) → Bool))).filter fun t =>
    let d := val (factor (m, Computability.encodeNat (t.1 * t.2.1), List.ofFn t.2.2))
    ¬ (1 < d ∧ d < t.1 * t.2.1 ∧ d ∣ t.1 * t.2.1)
  have hcard_le : FailTot.card ≤ FailFac.card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1.1, t.1.2, t.2)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp ht
      obtain ⟨hPP, _⟩ := Finset.mem_product.mp hmem
      obtain ⟨hPQ, _⟩ := Finset.mem_filter.mp hPP
      obtain ⟨hpP, hqP⟩ := Finset.mem_product.mp hPQ
      have hp : Nat.Prime t.1.1 := (Finset.mem_filter.mp hpP).2
      have hq : Nat.Prime t.1.2 := (Finset.mem_filter.mp hqP).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpP, Finset.mem_product.mpr ⟨hqP, Finset.mem_univ _⟩⟩, ?_⟩
      dsimp only
      rintro ⟨hd1, hdN, hdvd⟩
      apply hbad
      have hval_enc : ∀ k, val (Computability.encodeNat k) = k := val_encodeNat
      dsimp only [tot]
      rw [hval_enc, if_neg (by omega), hval_enc]
      exact totient_from_div_sub hp hq hd1 hdN hdvd
    · intro a _ b _ heq
      rcases a with ⟨⟨a1, a2⟩, a3⟩
      rcases b with ⟨⟨b1, b2⟩, b3⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rfl
  have htot_m : 1 / (m : ℚ) ^ e ≤ (FailTot.card : ℚ) / ((PP.card * 2 ^ coins.eval m : ℕ) : ℚ) :=
    hM m hmM
  have hPP_pos_q : (0 : ℚ) < (PP.card : ℚ) := Nat.cast_pos.mpr hPP_pos
  have hP_pos_q : (0 : ℚ) < (P.card : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2c_pos_q : (0 : ℚ) < (2 : ℚ) ^ coins.eval m := by positivity
  have hden_tot_pos : (0 : ℚ) < ((PP.card * 2 ^ coins.eval m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hPP_pos (Nat.two_pow_pos _))
  have hden_fac_pos : (0 : ℚ) < ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.two_pow_pos _))
  have hcard_q : (FailTot.card : ℚ) ≤ (FailFac.card : ℚ) := Nat.cast_le.mpr hcard_le
  have hP2_q : (P.card : ℚ) * (P.card : ℚ) ≤ 2 * (PP.card : ℚ) := by exact_mod_cast hP2_le_2PP
  have hstep1 :
      (FailTot.card : ℚ) / ((PP.card * 2 ^ coins.eval m : ℕ) : ℚ) ≤
        2 * ((FailFac.card : ℚ) / ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hden_tot_pos hden_fac_pos]
    have hcast1 : ((PP.card * 2 ^ coins.eval m : ℕ) : ℚ) = (PP.card : ℚ) * (2 : ℚ) ^ coins.eval m := by
      push_cast; rfl
    have hcast2 : ((P.card * P.card * 2 ^ coins.eval m : ℕ) : ℚ) =
        (P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval m := by
      push_cast; rfl
    rw [hcast1, hcast2]
    have hle1 : (FailTot.card : ℚ) * ((P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval m) ≤
        (FailFac.card : ℚ) * (2 * ((PP.card : ℚ) * (2 : ℚ) ^ coins.eval m)) := by
      have hnn1 : (0 : ℚ) ≤ (FailTot.card : ℚ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℚ) ≤ (P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval m := by positivity
      have hmul : (P.card : ℚ) * (P.card : ℚ) * (2 : ℚ) ^ coins.eval m ≤
          2 * ((PP.card : ℚ) * (2 : ℚ) ^ coins.eval m) := by nlinarith
      nlinarith
    linarith
  have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
  have hme_pos : (0 : ℚ) < (m : ℚ) ^ e := by positivity
  have hpow_step : 1 / (m : ℚ) ^ (e + 1) ≤ (1 / 2 : ℚ) * (1 / (m : ℚ) ^ e) := by
    rw [pow_succ, show (1 / 2 : ℚ) * (1 / (m : ℚ) ^ e) = 1 / (2 * (m : ℚ) ^ e) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hcomb := htot_m.trans hstep1
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2

import OMAReductions.R_oeis_a175424_R1_H2_R1_H2_R1
import Mathlib

/-! # A two-stage digit frequency test for powers of two -/

namespace OMA.R_oeis_a175424_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a175424

/-- Evaluation of the fold, absorption of zeros and preservation of parity. -/
def H1 : Prop := ∀ n : ℕ,
    step n = (n%10)^(Nat.digits 10 (n/10)).prod ∧
    (0 ∈ Nat.digits 10 n → step n < 10) ∧
    (2 ∣ n → 2 ∣ step n ∨ step n = 1)

/-- Enough even digits and fives force the last five digits 09376
in the next nonterminal value. -/
def H2 : Prop := ∀ n : ℕ, 2 ∣ n →
    let l := Nat.digits 10 (n/10)
    2 ≤ (l.filter (fun x => x%2 == 0)).length → 4 ≤ l.count 5 →
    (n%10)^l.prod < 10 ∨ 0 ∈ Nat.digits 10 ((n%10)^l.prod)

/-- The remaining case concerns consecutive sparse digit strings. -/
def H3 : Prop := ∀ e : ℕ, ¬ 2500 ∣ e → e%100 ≠ 10 →
    (0 < e ∧ ∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) →
    (∃ k : ℕ, step^[k] (2^e) < 10) →
    let sparse := fun x : ℕ =>
      let l := Nat.digits 10 (x/10)
      (l.filter (fun d => d%2 == 0)).length < 2 ∨ l.count 5 < 4
    let F := fun x : ℕ => (x%10)^(Nat.digits 10 (x/10)).prod
    let u := 2^e
    let v := F u
    let w := F v
    10 ≤ u → 0 ∉ Nat.digits 10 u → sparse u →
    10 ≤ v → 0 ∉ Nat.digits 10 v → sparse v →
    10 ≤ w → 0 ∈ Nat.digits 10 w ∨
      (Nat.digits 10 (w/10)).prod ≤ 1 ∨
      (w%10 = 2 ∧ (Nat.digits 10 (w/10)).prod ≤ 3)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a175424_R1_H2_R1_H2_R1.H1 := by
  intro facts many hard e hdiv hr hsmooth reaches
  by_contra bad
  push Not at bad
  let u := 2^e
  let v := step u
  let w := step v
  have h0 : 10 ≤ u := bad 0 (by decide)
  have h1 : 10 ≤ v := bad 1 (by decide)
  have h2 : 10 ≤ w := bad 2 (by decide)
  have h3 : 10 ≤ step w := bad 3 (by decide)
  have nonzero (x : ℕ) (h : 10 ≤ step x) : 0 ∉ Nat.digits 10 x :=
    fun hz => h.not_gt ((facts x).2.1 hz)
  have sparse (x : ℕ) (he : 2 ∣ x) (ha : 10 ≤ step x) (hb : 10 ≤ step (step x)) :
      let l := Nat.digits 10 (x/10)
      (l.filter (fun d => d%2 == 0)).length < 2 ∨ l.count 5 < 4 := by
    dsimp only
    by_contra! hn
    have ht := many x he hn.1 hn.2
    rw [← (facts x).1] at ht
    exact ht.elim ha.not_gt (nonzero _ hb)
  have hu : 2 ∣ u := dvd_pow_self 2 hsmooth.1.ne'
  have hv : 2 ∣ v := ((facts u).2.2 hu).resolve_right (by change v ≠ 1; omega)
  have hey := hard e hdiv hr hsmooth reaches
  dsimp only at hey
  rw [← (facts u).1,← (facts v).1] at hey
  have ht := hey h0 (nonzero u h1) (sparse u hu h1 h2)
    h1 (nonzero v h2) (sparse v hv h2 h3) h2
  let D := (Nat.digits 10 (w/10)).prod
  have hpow : 10 ≤ (w%10)^D := (facts w).1 ▸ h3
  rcases ht with hz|hl|⟨hw,hl⟩
  · exact nonzero w h3 hz
  · change D ≤ 1 at hl
    interval_cases D <;> simp only [pow_zero,pow_one] at hpow <;> omega
  · change D ≤ 3 at hl
    change w%10 = 2 at hw
    rw [hw] at hpow
    have hu' := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    omega

end OMA.R_oeis_a175424_R1_H2_R1_H2_R1_H1_R1

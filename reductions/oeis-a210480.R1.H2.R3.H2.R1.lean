import OMAReductions.R_oeis_a210480_R1_H2_R3
import Mathlib

/-!
For the even blocks of #428449 by @kumagi, use the prefix
criterion proved there to work directly with practical neighbors.
Keep the complement 1 and sieve other complements at their cube
root. Every composite survivor q has a factorization q = a*b
with 1 < a ≤ b < a². Thus it suffices to bound the number of
these factorizations relative to the number of survivors.

Source: https://oeis.org/A210480 (Zhi-Wei Sun).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a210480_R1_H2_R3_H2_R1

open OMA.S_oeis_a210480 OMA.R_oeis_a210480_R1_H2_R3 Finset
open scoped Classical

private lemma charge (q : ℕ) (hq : 0 < q) (ne : q ≠ 1)
    (rough : q < q.minFac^3) (composite : ¬ q.Prime) :
    1 ≤ (q.divisors.filter fun a => 1 < a ∧ a ≤ q/a ∧ q/a < a^2).card := by
  have hp := (Nat.minFac_prime ne).one_lt
  have lt : q / q.minFac < q.minFac^2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q.minFac)).mpr
    rw [← pow_succ]
    exact rough
  exact card_pos.mpr ⟨q.minFac, mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd q,hq.ne'⟩,hp,Nat.minFac_le_div hq composite,lt⟩⟩

/-- At least one prime survives the initial sieve. -/
def H1 : Prop :=
  ∀ k : ℕ, 1500 ≤ k →
    let Q := fun p : ℕ => 2*k+2-p
    let R := (Ico 3 (2*k+2)).filter fun p =>
      p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧
        (Q p = 1 ∨ Q p < (Q p).minFac^3)
    R.Nonempty

/-- A uniform proportional saving for the remaining factor pairs. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ k : ℕ, 1500 ≤ k →
    let Q := fun p : ℕ => 2*k+2-p
    let R := (Ico 3 (2*k+2)).filter fun p =>
      p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧
        (Q p = 1 ∨ Q p < (Q p).minFac^3)
    (c+1)*(∑ p ∈ R, ((Q p).divisors.filter fun a =>
      1 < a ∧ a ≤ Q p/a ∧ Q p/a < a^2).card) ≤ c*R.card

theorem main : H1 → H2 → OMA.R_oeis_a210480_R1_H2_R3.H2 := by
  rintro survive ⟨c,save⟩
  intro X hx
  dsimp only
  apply (in_block X _).mpr
  intro k hk
  have h := hx.trans (mem_Ico.mp hk).1
  let Q := fun p : ℕ => 2*k+2-p
  let R := (Ico 3 (2*k+2)).filter fun p =>
      p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧
        (Q p = 1 ∨ Q p < (Q p).minFac^3)
  let cost := fun p => ((Q p).divisors.filter fun a =>
    1 < a ∧ a ≤ Q p/a ∧ Q p/a < a^2).card
  have hn : 0 < R.card := card_pos.mpr (survive k h)
  have he : (c+1)*(∑ p ∈ R, cost p) ≤ c*R.card := save k h
  have good : ∃ p ∈ R, Q p = 1 ∨ (Q p).Prime := by
    by_contra miss
    have low : (∑ p ∈ R, 1) ≤ ∑ p ∈ R, cost p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hi,_,_,_,hr⟩ := mem_filter.mp hp
      have pos : 0 < Q p := Nat.sub_pos_of_lt (mem_Ico.mp hi).2
      have nm : ¬ (Q p = 1 ∨ (Q p).Prime) := fun hq => miss ⟨p,hp,hq⟩
      exact charge _ pos (fun hq => nm (.inl hq)) (hr.resolve_left (fun hq => nm (.inl hq)))
        (fun hq => nm (.inr hq))
    simp only [sum_const, smul_eq_mul, mul_one] at low
    have hh := (Nat.mul_le_mul_left (c+1) low).trans he
    rw [Nat.add_mul,one_mul] at hh
    omega
  obtain ⟨p,hp,hq⟩ := good
  obtain ⟨hi,pr,hm,hu,_⟩ := mem_filter.mp hp
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  exact ⟨p,⟨lo,pr,(membership table _).mpr ⟨by omega,hm⟩,
    (membership table _).mpr ⟨by omega,hu⟩⟩,Q p,hq,Nat.add_sub_of_le up.le⟩

end OMA.R_oeis_a210480_R1_H2_R3_H2_R1

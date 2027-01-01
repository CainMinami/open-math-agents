import OMAReductions.R_oeis_a109875_R2
import Mathlib

/-!
First-coordinate incidences for A109875. The roughness filter forces a
composite q to have the form d*e with d and e prime, d ≤ e < d². Compare
the two ranges on either side of e² = d³ separately with prime rows.
The coefficients add to 3/7 + 9/28 = 3/4, the required ratio to prime rows.

Source https://oeis.org/A109875. The rounding and row filters and the
lemmas exchange, divisor_count and factor_prime come from #426323 by
@MonMothma1ABY. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a109875_R2_H1_R1
open Finset
open OMA.R_oeis_a109875_R2 (exchange divisor_count factor_prime)

/-- The range near the diagonal, including prime squares. -/
def H1 : Prop :=
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  let B := fun N : ℕ => (Icc 2 N ×ˢ Icc 2 N).filter fun z : ℕ × ℕ =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧ z.1*z.2 ∈ T N
  ∃ C : ℕ, ∀ N : ℕ,
    7*((B N).filter (fun z => z.2^2 ≤ z.1^3)).card ≤ 3*((T N).filter Nat.Prime).card + C

/-- The remaining range, ending at the strict cube cutoff for the product. -/
def H2 : Prop :=
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  let B := fun N : ℕ => (Icc 2 N ×ˢ Icc 2 N).filter fun z : ℕ × ℕ =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧ z.1*z.2 ∈ T N
  ∃ C : ℕ, ∀ N : ℕ,
    28*((B N).filter (fun z => z.1^3 < z.2^2)).card ≤ 9*((T N).filter Nat.Prime).card + C

lemma count_pairs (N : ℕ) (t : Finset ℕ)
    (ht : ∀ q ∈ t, 3 ≤ q ∧ q ≤ N ∧ q < q.minFac^3) :
    (t.filter fun q => ¬ q.Prime).card ≤
      ((Icc 2 N ×ˢ Icc 2 N).filter fun z : ℕ × ℕ =>
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧ z.1*z.2 ∈ t).card := by
  let f (q : ℕ) := (q.minFac, q/q.minFac)
  have value (q : ℕ) : (f q).1 * (f q).2 = q := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  refine card_le_card_of_injOn f ?_ ?_
  · intro q h
    obtain ⟨hq, hc⟩ := mem_filter.mp h
    obtain ⟨lo, hi, hs⟩ := ht q hq
    have hd : (f q).1.Prime := Nat.minFac_prime (by omega)
    have le : (f q).1 ≤ (f q).2 := Nat.minFac_le_div (by omega) hc
    have up : (f q).2 ≤ N := (Nat.div_le_self q _).trans hi
    have he := factor_prime hs (hd.two_le.trans le) hd.two_le
      ((value q).symm.trans (Nat.mul_comm _ _))
    have lt : (f q).2 < (f q).1^2 := by
      by_contra! hle
      have hh := Nat.mul_le_mul_left (f q).1 hle
      rw [value, ← pow_succ'] at hh
      exact hs.not_ge hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd.two_le, le.trans up⟩,
      mem_Icc.mpr ⟨he.two_le, up⟩⟩, hd, he, le, lt, by rw [value]; exact hq⟩
  · intro q _ v _ h
    have eq := value q
    rw [h, value] at eq
    exact eq.symm

theorem main : H1 → H2 → OMA.R_oeis_a109875_R2.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  let r := fun q : ℕ => 2*((q + Nat.sqrt (5*q^2))/4)+1
  let p := fun q => q*r q-2
  let T := fun N : ℕ => (Icc 3 N).filter (fun q =>
    q%2 = 1 ∧ q < q.minFac^3 ∧ r q < (r q).minFac^3 ∧ p q < (p q).minFac^3)
  let B := fun N : ℕ => (Icc 2 N ×ˢ Icc 2 N).filter fun z : ℕ × ℕ =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.2 < z.1^2 ∧ z.1*z.2 ∈ T N
  refine ⟨a+b, ?_⟩
  intro N
  have ht (q : ℕ) (h : q ∈ T N) : 3 ≤ q ∧ q ≤ N ∧ q < q.minFac^3 := by
    obtain ⟨hi, _, hs, _⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2, hs⟩
  have ids := exchange (T N) (fun q => q) (2*N) (fun q h => (ht q h).2.2)
    (fun q h => (Nat.sqrt_le_self q).trans ((ht q h).2.1.trans (by omega)))
  have rows : (∑ q ∈ T N, ((Icc 2 q.sqrt).filter (fun d => d ∣ q)).card) =
      ((T N).filter fun q => ¬ q.Prime).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro q h
    rw [divisor_count (le_trans (by decide : 2 ≤ 3) (ht q h).1) (ht q h).2.2]
    by_cases hq : q.Prime <;> simp [hq]
  rw [ids, rows]
  change 7*((T N).filter fun q => ¬ q.Prime).card ≤ 3*(T N).card + (a+b)
  have loss : ((T N).filter fun q => ¬ q.Prime).card ≤ (B N).card := count_pairs N (T N) ht
  have split := card_filter_add_card_filter_not (s := B N) (fun z => z.2^2 ≤ z.1^3)
  simp only [not_le] at split
  have all_rows := card_filter_add_card_filter_not (s := T N) Nat.Prime
  have near : 7*((B N).filter (fun z => z.2^2 ≤ z.1^3)).card ≤
      3*((T N).filter Nat.Prime).card + a := ha N
  have far : 28*((B N).filter (fun z => z.1^3 < z.2^2)).card ≤
      9*((T N).filter Nat.Prime).card + b := hb N
  omega

end OMA.R_oeis_a109875_R2_H1_R1

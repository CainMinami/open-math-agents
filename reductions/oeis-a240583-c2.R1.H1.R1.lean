import OMAReductions.R_oeis_a240583_c2_R1
import Mathlib

/-!
For H1 of #427789 by @MonMothma1ABY, replace the moving
sixth-root band by prime intervals [p, p²). Factor the sieve
weights into ordinary Mertens weights and a quadratic correction.
Source https://oeis.org/A240583. Corrected statement by @saphitv.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a240583_c2_R1_H1_R1

open Finset

/-- A Mertens ratio on intervals starting at primes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    (249 : ℚ) / 500 ≤ ∏ a ∈ (Ico p (p ^ 2)).filter Nat.Prime, (1 - 1 / (a : ℚ))

/-- A uniform tail estimate for a convergent sum. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ a ∈ S, a.Prime ∧ 11 ≤ a) →
    (∑ a ∈ S, 1 / ((a : ℚ) - 1)^2) ≤ (9 : ℚ) / 250

private lemma correction (S : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ a ∈ S, 0 ≤ f a ∧ f a ≤ 1) :
    1 - (∑ a ∈ S, f a) ≤ ∏ a ∈ S, (1 - f a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hf a (mem_insert_self _ _)
    have hS : ∀ b ∈ S, 0 ≤ f b ∧ f b ≤ 1 := fun b hb => hf b (mem_insert_of_mem hb)
    have hn := sum_nonneg (fun b hb => (hS b hb).1)
    rw [sum_insert ha, prod_insert ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr h.2))
    nlinarith only [mul_nonneg h.1 hn]

theorem main : H1 → H2 → OMA.R_oeis_a240583_c2_R1.H1 := by
  intro hm hs E hE
  let U := (range (E.sqrt + 1)).filter (fun a : ℕ => a.Prime ∧ E < a ^ 6 ∧ a ^ 3 ≤ E)
  change (12 : ℚ) / 25 ≤ ∏ a ∈ U, (1 - 1 / ((a : ℚ) - 1))
  rcases U.eq_empty_or_nonempty with h | h
  · rw [h, prod_empty]
    norm_num
  have large (a : ℕ) (ha : a ∈ U) : a.Prime ∧ 11 ≤ a := by
    obtain ⟨_, hp, he, _⟩ := mem_filter.mp ha
    refine ⟨hp, ?_⟩
    by_contra! hsmall
    have := Nat.pow_le_pow_left (show a ≤ 10 by omega) 6
    omega
  let p := U.min' h
  have hp : p ∈ U := min'_mem U h
  let V := (Ico p (p ^ 2)).filter Nat.Prime
  have sub : U ⊆ V := by
    intro a ha
    have ha3 := (mem_filter.mp ha).2.2.2
    have hp6 := (mem_filter.mp hp).2.2.1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨min'_le _ _ ha, ?_⟩, (large a ha).1⟩
    by_contra! hge
    have hpow := Nat.pow_le_pow_left hge 3
    rw [← pow_mul] at hpow
    exact (not_lt_of_ge (hpow.trans ha3)) hp6
  have lower : (249 : ℚ) / 500 ≤ ∏ a ∈ U, (1 - 1 / (a : ℚ)) := by
    refine le_trans (hm p (large p hp).1 (large p hp).2)
      (prod_le_prod_of_subset_of_le_one sub ?_ ?_)
    · intro a ha
      have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast (mem_filter.mp ha).2.one_le
      exact sub_nonneg.mpr (div_le_self (by norm_num) ha1)
    · intro a _ _
      exact sub_le_self _ (by positivity)
  have tail : (241 : ℚ) / 250 ≤ ∏ a ∈ U, (1 - 1 / ((a : ℚ) - 1)^2) := by
    refine le_trans ?_ (correction U (fun a => 1 / ((a : ℚ) - 1)^2) ?_)
    · linarith only [hs U large]
    · intro a ha
      have ha1 : (11 : ℚ) ≤ a := by exact_mod_cast (large a ha).2
      exact ⟨by positivity, div_le_self (by norm_num) (by nlinarith)⟩
  have factor (a : ℕ) (ha : a ∈ U) :
      1 - 1 / ((a : ℚ) - 1) = (1 - 1 / (a : ℚ)) * (1 - 1 / ((a : ℚ) - 1)^2) := by
    have ha1 : (11 : ℚ) ≤ a := by exact_mod_cast (large a ha).2
    have ha0 : (a : ℚ) ≠ 0 := by linarith
    have ha2 : (a : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [prod_congr rfl factor, prod_mul_distrib]
  exact le_trans (by norm_num : (12 : ℚ) / 25 ≤ 249 / 500 * (241 / 250))
    (mul_le_mul lower tail (by norm_num) (le_trans (by norm_num) lower))

end OMA.R_oeis_a240583_c2_R1_H1_R1

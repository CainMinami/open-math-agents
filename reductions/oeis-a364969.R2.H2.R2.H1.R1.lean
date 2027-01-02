import OMAReductions.R_oeis_a364969_R2_H2_R2
import Mathlib

/-!
For the simultaneous witness set in #429144 by @kumagi, choose the
largest lookup value reachable from a prefix multiplicity. Count all
rows reaching this one height. The difference between their number
and the frequency of the height is accounted for by two kinds of visits.

Source: https://oeis.org/A364969 (Tanmaya Mohanty).
Uses the prefix lemmas of @alan008 and the rank crossing identity
formalized by @kumagi from the counting argument of @HoganV.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a364969_R2_H2_R2_H1_R1

open OMA.S_oeis_a364969 Finset
open OMA.R_oeis_a364969_R2 (prefix_member rank_monotone)
open OMA.R_oeis_a364969_R2_H2_R2 (transport label_sum)

/-- At heights above one, even lookups are the only possible deficit
in replacing a label frequency by the number of rows of that height or taller. -/
private lemma balance (k y : ℕ) (hy : 1 < y) :
    (((pre (2*k+1)).toFinset.filter fun x => y ≤ (pre (2*k+1)).count x).card +
      (∑ i ∈ range k, if a (a (2*i+1)) = y then 1 else 0)) =
    (pre (2*k+1)).count y +
      (∑ i ∈ range (k+1), if (pre (2*i+1)).count (a (2*i+1)) = y then 1 else 0) := by
  have ht := transport k y (by omega) (pre (2*k+1)).toFinset
    (fun _ hi hu => List.mem_toFinset.mpr (prefix_member hi hu))
  rw [if_neg (ne_of_lt hy), add_zero, ← sum_filter, sum_const, smul_eq_mul, mul_one] at ht
  rw [ht, label_sum]
  omega

/-- Eventual frequency bound for the single highest reachable output. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ z j : ℕ, 1 ≤ j → j ≤ (pre (2*k+1)).count z →
    (∀ w i : ℕ, 1 ≤ i → i ≤ (pre (2*k+1)).count w → a i ≤ a j) →
    2*k+2 < 2^((pre (2*k+1)).count (a j))

/-- Eventually at most two even lookups hit any given upper bound
for the reachable outputs. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ y : ℕ, 1 < y →
    (∀ w i : ℕ, 1 ≤ i → i ≤ (pre (2*k+1)).count w → a i ≤ y) →
    (∑ i ∈ range k, if a (a (2*i+1)) = y then 1 else 0) ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a364969_R2_H2_R2.H1 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 2 (max B C), fun k hk => ?_⟩
  let S := (pre (2*k+1)).toFinset
  have h3 : 3 ≤ (pre (2*k+1)).count 1 :=
    le_trans (show 3 ≤ (pre 5).count 1 by decide)
      (rank_monotone 1 (show 5 ≤ 2*k+1 by omega))
  have hone : 1 ∈ S := List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
  obtain ⟨z,_,hz⟩ := exists_max_image S (fun z => (pre (2*k+1)).count z) ⟨1,hone⟩
  have ha : 3 ∈ Icc 1 ((pre (2*k+1)).count z) :=
    mem_Icc.mpr ⟨by decide, h3.trans (hz 1 hone)⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ a ⟨3,ha⟩
  have hy : 1 < a j := lt_of_lt_of_le (show 1 < a 3 by decide) (hmax 3 ha)
  have top : ∀ w i : ℕ, 1 ≤ i → i ≤ (pre (2*k+1)).count w → a i ≤ a j := by
    intro w i hi hu
    have hw : w ∈ S := List.mem_toFinset.mpr (List.count_pos_iff.mp (hi.trans hu))
    exact hmax i (mem_Icc.mpr ⟨hi, hu.trans (hz w hw)⟩)
  let W := S.filter fun x => a j ≤ (pre (2*k+1)).count x
  refine ⟨W, ?_, fun x hx w i hi hu => (top w i hi hu).trans (mem_filter.mp hx).2⟩
  have hf := hB k (by omega) z j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 top
  have he := hC k (by omega) (a j) hy top
  have hb := balance k (a j) hy
  exact lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide)
    (show (pre (2*k+1)).count (a j) ≤ W.card+2 by unfold W S; omega))

end OMA.R_oeis_a364969_R2_H2_R2_H1_R1

import OMAReductions.R_oeis_a088259_R1_H1_R1
import Mathlib

/-! Add the largest sieving prime last so that all earlier local errors stay unchanged. -/
open Finset
namespace Local88259

def left (S P : Finset ℕ) (f : ℕ → ℕ) :=
  S.filter (fun i => ∀ p ∈ P, ¬p ∣ f i)

def before (S P : Finset ℕ) (f : ℕ → ℕ) (q : ℕ) :=
  S.filter (fun i => ∀ p ∈ P, p < q → ¬p ∣ f i)

def err (f : ℕ → ℕ) (T : Finset ℕ) (q : ℕ) : ℚ :=
  max 0 (((T.filter (fun i => q ∣ f i)).card : ℚ) - 2 / (q:ℚ) * T.card)

end Local88259
open Local88259

theorem OMA.solution : OMA.R_oeis_a088259_R1_H1_R1.H1 := by
  intro S P f hP
  change (S.card : ℚ) * (∏ q ∈ P, (1 - 2 / (q:ℚ))) ≤
    ((left S P f).card : ℚ) + ∑ q ∈ P, err f (before S P f q) q
  induction P using Finset.induction_on_max with
  | empty => simp [left]
  | insert q P hmax ih =>
    have hq : q ∉ P := fun h => (lt_irrefl _ (hmax q h))
    have hq2 : (2:ℚ) ≤ q := by exact_mod_cast hP q (mem_insert_self _ _)
    have hpos : 0 < (q:ℚ) := by linarith
    specialize ih (fun p hp => hP p (mem_insert_of_mem hp))
    let T := left S P f
    let E := ∑ p ∈ P, err f (before S P f p) p
    have hE : 0 ≤ E := sum_nonneg (fun _ _ => le_max_left _ _)
    have he : ∀ p ∈ P, before S (insert q P) f p = before S P f p := by
      intro p hp
      have hn := (hmax p hp).not_gt
      ext i
      simp [before, hn]
    have hqT : before S (insert q P) f q = T := by
      ext i
      simp only [before,T,left,mem_filter,forall_mem_insert,lt_self_iff_false,
        false_implies,true_and]
      exact and_congr_right fun _ => ⟨fun h p hp => h p hp (hmax p hp), fun h p hp _ => h p hp⟩
    have hnext : left S (insert q P) f = T.filter (fun i => ¬q ∣ f i) := by
      ext i
      simp [T,left,and_comm,and_left_comm]
    have hs : (∑ p ∈ P, err f (before S (insert q P) f p) p) = E :=
      sum_congr rfl (fun p hp => by rw [he p hp])
    rw [prod_insert hq, sum_insert hq, hs, hqT, hnext, ← mul_assoc, mul_right_comm]
    have hw : 0 ≤ 1 - 2 / (q:ℚ) := sub_nonneg.mpr ((div_le_one hpos).mpr hq2)
    have hh := mul_le_mul_of_nonneg_right ih hw
    have hc : ((T.filter (fun i => q ∣ f i)).card : ℚ) +
        ((T.filter (fun i => ¬q ∣ f i)).card : ℚ) = T.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s:=T) (fun i => q ∣ f i))
    have heq : ((T.filter (fun i => q ∣ f i)).card : ℚ) - 2/(q:ℚ)*T.card ≤ err f T q :=
      le_max_right _ _
    have hprod : 0 ≤ E*(2/(q:ℚ)) := mul_nonneg hE (by positivity)
    change _ ≤ ((T.filter (fun i => ¬q ∣ f i)).card : ℚ) + (err f T q + E)
    change _ ≤ ((T.card:ℚ) + E) * (1-2/(q:ℚ)) at hh
    linarith only [hh,hc,heq,hprod]

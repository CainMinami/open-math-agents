import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2

-- Step OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2: hypothesis H2 of reduction OeisA215926.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1.R2
-- Credit: @chrisneeley

namespace QED215926
open Finset

def f (p : ℕ) : ℚ := (p : ℚ) / ((p - 1 : ℕ) : ℚ)

lemma f_nonneg (p : ℕ) : 0 ≤ f p := by
  unfold f
  positivity

lemma f_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : 1 ≤ f b ∧ f b ≤ f a := by
  have h : (2 : ℚ) ≤ a := mod_cast ha
  have h' : (a : ℚ) ≤ b := mod_cast hab
  unfold f
  rw [Nat.cast_pred (by omega), Nat.cast_pred (by omega), one_le_div, div_le_div_iff₀] <;>
    (try constructor) <;> linarith

lemma upper (S L : Finset ℕ) (T : ℕ) (hT : 2 ≤ T) (hL : ∀ a ∈ L, 2 ≤ a ∧ a ≤ T)
    (hc : #S ≤ #L) (hS : ∀ p ∈ S, p ∈ L ∨ T ≤ p) : ∏ p ∈ S, f p ≤ ∏ p ∈ L, f p := by
  rw [← prod_inter_mul_prod_sdiff S L, ← prod_inter_mul_prod_sdiff L S, inter_comm]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p _ => f_nonneg p)
  calc
    _ ≤ ∏ _p ∈ S \ L, f T := prod_le_prod (fun p _ => f_nonneg p) fun p hp => by
        rw [mem_sdiff] at hp
        exact (f_anti hT ((hS p hp.1).resolve_left hp.2)).2
    _ ≤ ∏ _p ∈ L \ S, f T := by
        simp only [prod_const]
        exact pow_le_pow_right₀ (f_anti hT le_rfl).1 (card_sdiff_le_card_sdiff_iff.2 hc)
    _ ≤ _ := prod_le_prod (fun _ _ => f_nonneg _) fun p hp =>
        have h := hL p (mem_sdiff.1 hp).1
        (f_anti h.1 h.2).2

end QED215926

open QED215926 Finset in
theorem OMA.solution :
    OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro S hcard hS hprod
  have small : ∀ p ∈ S, p ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31] ∨ 37 ≤ p := fun p hp => by
    obtain ⟨hp, h5⟩ := hS p hp
    refine (le_or_gt 37 p).symm.imp_left fun h => ?_
    interval_cases p <;> norm_num at hp <;> norm_num
  have key : ∀ q ∈ [5, 7], q ∈ S := fun q hq => by
    by_contra hn
    have h := hprod.trans (upper S (({5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ).erase q)
      37 (by norm_num) (fun a ha => by simp at ha; omega) (by fin_cases hq <;> exact hcard)
      fun p hp => by
        have := small p hp
        have := ne_of_mem_of_not_mem hp hn
        simp at *
        omega)
    fin_cases hq <;> norm_num [f, erase_insert_of_ne] at h
  refine ⟨?_, key 5 (by simp), key 7 (by simp)⟩
  by_contra hn
  have h := hprod.trans (upper S {5, 7, 11, 13, 17, 19} 19 (by norm_num) (by simp)
    (by omega : #S ≤ 6) fun p hp => by
      have := small p hp
      simp at this ⊢
      omega)
  norm_num [f] at h

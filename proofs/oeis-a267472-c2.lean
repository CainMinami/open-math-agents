import OMAStatements.S_oeis_a267472_c2
import Mathlib

/-
Proof of the completing edition oeis-a267472-c2. Part (2) is the parent's proof (from the upstream
default branch), copied with credit into the namespace Parent below (its lemmas, visibility marks
removed) and assembled as parent_main. Part (1) is new: the Good lists of length 4 with entries at
most n are the images of the quadruples satisfying Q (good_iff, set_eq), and the indicator of Q,
summed over the four letters, is the parent's sum words (n + 1) (sum_eq).
-/

namespace OMA.P_oeis_a267472_c2.Parent

open Finset OMA.S_oeis_a267472_c2

theorem exceptional (q b : ℕ) (hb : b < q) (u v : ℤ) :
    (∑ i ∈ range q, if i = b then u else v) = u + (q - 1 : ℤ) * v := by
  have h (i : ℕ) : (if i = b then u else v) = v + if i = b then u - v else 0 := by
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib, sum_const, card_range, sum_ite_eq', if_pos (mem_range.2 hb), nsmul_eq_mul]
  ring

theorem middle (q b : ℕ) (hb : b < q) :
    (∑ a ∈ range q, if a = b then ((b : ℤ) + 1) ^ 2
      else ∑ c ∈ range q, if c = b then (b : ℤ) + 1 else (q : ℤ)) =
      ((b : ℤ) + 1) ^ 2 + ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - q + b + 1) := by
  rw [exceptional q b hb, exceptional q b hb]
  ring

theorem outer (q : ℕ) : ∀ n : ℕ,
    6 * ∑ b ∈ range n, (((b : ℤ) + 1) ^ 2 + ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - q + b + 1)) =
      2 * (n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 + n + 6 * n * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - q + 1) +
        3 * ((q : ℤ) - 1) * n * (n - 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, outer q n]
    push_cast
    ring

theorem words_eq (q : ℕ) :
    6 * words q = 6 * (q : ℤ) ^ 4 - 7 * (q : ℤ) ^ 3 + 9 * (q : ℤ) ^ 2 - 2 * q := by
  unfold words
  rw [Finset.sum_congr rfl fun b hb => middle q b (Finset.mem_range.1 hb), outer q q]
  ring

/-- The fifth difference of `words` vanishes. -/
theorem rec_words (q : ℕ) :
    words (q + 5) = 5 * words (q + 4) - 10 * words (q + 3) + 10 * words (q + 2)
      - 5 * words (q + 1) + words q := by
  have h5 := words_eq (q + 5)
  have h4 := words_eq (q + 4)
  have h3 := words_eq (q + 3)
  have h2 := words_eq (q + 2)
  have h1 := words_eq (q + 1)
  have h0 := words_eq q
  push_cast at h5 h4 h3 h2 h1
  have e : 6 * (words (q + 5) - (5 * words (q + 4) - 10 * words (q + 3) + 10 * words (q + 2)
      - 5 * words (q + 1) + words q)) = 0 := by
    linear_combination h5 - 5 * h4 + 10 * h3 - 10 * h2 + 5 * h1 - h0
  clear h5 h4 h3 h2 h1 h0
  omega

theorem rec5 (t : ℕ) :
    coeff (t + 6) = 5 * coeff (t + 5) - 10 * coeff (t + 4) + 10 * coeff (t + 3)
      - 5 * coeff (t + 2) + coeff (t + 1) := by
  exact rec_words (t + 2)

theorem parent_main : (∀ m, coeff m - 5*shift coeff 1 m + 10*shift coeff 2 m
        - 10*shift coeff 3 m + 5*shift coeff 4 m - shift coeff 5 m = numerator m) ∧
      (∀ t, coeff (t+6) = 5*coeff (t+5) - 10*coeff (t+4) + 10*coeff (t+3)
        - 5*coeff (t+2) + coeff (t+1)) := by
  refine ⟨fun m => ?_, rec5⟩
  rcases Nat.lt_or_ge m 6 with hm | hm
  · have w2 := words_eq 2
    have w3 := words_eq 3
    have w4 := words_eq 4
    have w5 := words_eq 5
    have w6 := words_eq 6
    norm_num at w2 w3 w4 w5 w6
    interval_cases m <;> simp [shift, coeff, numerator] <;> omega
  · obtain ⟨t,rfl⟩ : ∃ t, m = t+6 := ⟨m-6,by omega⟩
    simp [shift,numerator]
    rw [rec5]; ring


end OMA.P_oeis_a267472_c2.Parent

namespace OMA.P_oeis_a267472_c2
open Finset OMA.S_oeis_a267472_c2

/-- The condition `Good` on a list (a, b, c, d), written out. -/
def Q (p : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (p.1 = p.2.1 ∧ p.2.2.1 ≤ p.1 ∧ p.2.2.2 ≤ p.1) ∨
    (p.1 ≠ p.2.1 ∧ (p.2.1 = p.2.2.1 → p.2.2.2 ≤ p.2.1))

instance : DecidablePred Q := fun p => by unfold Q; infer_instance

lemma good_iff (a b c d : ℕ) : Good [a, b, c, d] ↔ Q (a, b, c, d) := by
  simp only [Good, Q, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  by_cases h1 : a = b
  · subst h1; simp
  · by_cases h2 : b = c
    · subst h2; simp [h1]
    · by_cases h3 : c = d <;> simp [h1, h2]

def quads (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)

lemma set_eq (n : ℕ) : {x : List ℕ | x.length = 4 ∧ (∀ y ∈ x, y ≤ n) ∧ Good x} =
    ↑(((quads n).filter Q).image (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2])) := by
  ext x
  simp only [Set.mem_ofPred_eq, coe_image, coe_filter, Set.mem_image, quads,
    mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨hl, hy, hg⟩
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, x⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hy
    refine ⟨a, b, c, d, ⟨⟨by omega, by omega, by omega, by omega⟩, (good_iff a b c d).1 hg⟩, rfl⟩
  · rintro ⟨a, b, c, d, ⟨⟨ha, hb, hc, hd⟩, hq⟩, rfl⟩
    refine ⟨rfl, ?_, (good_iff a b c d).2 hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

lemma count_eq (n : ℕ) : count n = ((quads n).filter Q).card := by
  rw [count, set_eq, Set.ncard_coe_finset, card_image_of_injective]
  intro p q h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

lemma cnt_le (q b : ℕ) (hb : b < q) :
    (∑ c ∈ range q, if c ≤ b then (1 : ℤ) else 0) = (b : ℤ) + 1 := by
  rw [sum_boole]
  have : (range q).filter (fun c => c ≤ b) = range (b + 1) := by
    ext c; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]; push_cast; ring

lemma sum_eq (n : ℕ) : (((quads n).filter Q).card : ℤ) = words (n + 1) := by
  rw [card_filter (p := Q) (s := quads n), quads]
  push_cast
  simp only [sum_product]
  rw [Finset.sum_comm, words]
  refine sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha hb
  split_ifs with h
  · subst h
    have e : ∀ c d : ℕ, (if Q (a, a, c, d) then (1 : ℤ) else 0) =
        (if c ≤ a then 1 else 0) * (if d ≤ a then 1 else 0) := by
      intro c d; simp only [Q]; split_ifs <;> simp_all
    simp only [e, ← sum_mul_sum, cnt_le _ _ hb]
    ring
  · refine sum_congr rfl fun c hc => ?_
    split_ifs with hc'
    · subst hc'
      have e : ∀ d : ℕ, (if Q (a, c, c, d) then (1 : ℤ) else 0) = if d ≤ c then 1 else 0 := by
        intro d; simp only [Q]; split_ifs <;> simp_all
      simp only [e, cnt_le _ _ hb]
    · have e : ∀ d : ℕ, (if Q (a, b, c, d) then (1 : ℤ) else 0) = 1 := by
        intro d; simp only [Q]; split_ifs <;> simp_all
      simp [e]

theorem count_eq_coeff (n : ℕ) (hn : 1 ≤ n) : (count n : ℤ) = coeff n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [count_eq, sum_eq, coeff]

end OMA.P_oeis_a267472_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267472_c2.main :=
  ⟨OMA.P_oeis_a267472_c2.count_eq_coeff, OMA.P_oeis_a267472_c2.Parent.parent_main⟩

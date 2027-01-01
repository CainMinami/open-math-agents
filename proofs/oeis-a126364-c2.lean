import OMAStatements.S_oeis_a126364_c2
import Mathlib

/-!
Route.

Part (i), the enumeration, is this edition's. Sorting the smooth strings of length k+1 by their
first digit d, `row k d` is their number: for k = 0 there is one string per digit, and a smooth
string of length k+2 starting at d is d followed by a smooth string of length k+1 whose first digit
differs from d by at most one, so the counts obey the earlier edition's transfer recurrence.
Summing over d gives `a (k+1)`; the empty string gives a 0 = 1.

Part (ii) is the earlier edition's disproof on main (proofs/oeis-a126364.lean): at n = 12 the two
sides are 1161634 and 1161632, computed by the kernel from the definitions. Credit: @Heart-galaxy
for the earlier statement, and the authors of that proof (first version in upstream PR 9939).
-/

namespace OMA.P_oeis_a126364_c2

open Finset OMA.S_oeis_a126364_c2

lemma smooth_cons {k : ℕ} (d : Fin 10) (w : Fin (k + 1) → Fin 10) :
    Smooth (Fin.cons d w : Fin (k + 2) → Fin 10) ↔
      ((d : ℕ) ≤ w 0 + 1 ∧ (w 0 : ℕ) ≤ d + 1) ∧ Smooth w := by
  constructor
  · intro h
    refine ⟨?_, fun i j hij => ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, h⟩ i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have hj : j = 1 := by ext; simp at hij; simp [hij]
      subst hj
      simpa using h0
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp at hij
      · simp only [Fin.cons_succ]
        exact h i' j' (by simpa using hij)

lemma count_first (k : ℕ) (d : Fin 10) :
    (Finset.univ.filter fun w : Fin (k + 1) → Fin 10 => Smooth w ∧ w 0 = d).card = row k d := by
  induction k generalizing d with
  | zero =>
    rw [row]
    rw [Finset.card_eq_one]
    refine ⟨fun _ => d, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; funext i; rw [Fin.fin_one_eq_zero i, h]
    · rintro rfl; refine ⟨?_, rfl⟩
      intro i j hij; have := j.isLt; omega
  | succ k ih =>
    rw [row, Matrix.mulVec, dotProduct]
    have hmaps : ((Finset.univ.filter fun w : Fin (k + 2) → Fin 10 => Smooth w ∧ w 0 = d :
        Finset _) : Set (Fin (k + 2) → Fin 10)).MapsTo (fun w => w 1) (Finset.univ : Finset (Fin 10)) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ih e]
    unfold adjacency
    split_ifs with hde
    · rw [one_mul]
      refine Finset.card_bij' (fun w _ => Fin.tail w) (fun w' _ => Fin.cons d w') ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨⟨hs, h0⟩, h1⟩ := hw
        rw [← Fin.cons_self_tail w, h0, smooth_cons] at hs
        exact ⟨hs.2, by simpa [Fin.tail] using h1⟩
      · intro w' hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
        refine ⟨⟨(smooth_cons d w').mpr ⟨?_, hw'.1⟩, by simp⟩, ?_⟩
        · rw [hw'.2]; exact hde
        · simpa using hw'.2
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [← hw.1.2]; exact Fin.cons_self_tail w
      · intro w' _; exact Fin.tail_cons _ _
    · rw [zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hwS h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwS
      obtain ⟨hs, h0⟩ := hwS
      rw [← Fin.cons_self_tail w, h0, smooth_cons] at hs
      apply hde
      have : Fin.tail w 0 = e := by simpa [Fin.tail] using h1
      rw [this] at hs
      exact hs.1

theorem N_eq (n : ℕ) : N n = a n := by
  rcases n with _ | k
  · rw [N, a, if_pos rfl, Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · rintro rfl i; exact i.elim0
  · rw [N, a, if_neg (by omega), show k + 1 - 1 = k by omega]
    have hmaps : ((Finset.univ.filter fun w : Fin (k + 1) → Fin 10 => Smooth w :
        Finset _) : Set (Fin (k + 1) → Fin 10)).MapsTo (fun w => w 0) (Finset.univ : Finset (Fin 10)) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← count_first k d, Finset.filter_filter]

end OMA.P_oeis_a126364_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a126364_c2.main :=
  ⟨OMA.P_oeis_a126364_c2.N_eq, fun h => absurd (h 12) (by decide +kernel)⟩

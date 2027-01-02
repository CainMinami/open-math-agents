import OMAReductions.R_oeis_a321137_c2_R1
import Mathlib

-- Credit: @TheBeems
-- Positive fibers on smooth inputs are finite by the nondegenerate
-- S-unit theorem (Evertse, Schlickewei and Schmidt): for L nonzero digits,
-- 14^L + sum_{d_i>1} 13*(d_i-1)*14^i - 13*m = 1.
-- Each positive term is at least two, so no proper subsum vanishes.
-- H1 isolates this input. H2 asks only to bound the last multidigit
-- value on zero-ending trajectories, not their initial values.
namespace OMA.R_oeis_a321137_c2_R1_H2_R1

open OMA.S_oeis_a321137_c2 Function

lemma sparse (l : List ℕ) (h : 0 < l.prod) :
    (l.filter (fun d => d != 1)).length < l.prod := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.prod_cons] at h ⊢
    have hd0 := (mul_ne_zero_iff.mp h.ne').1
    have hl := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp h.ne').2
    have hi := ih hl
    by_cases hd : d = 1
    · subst d
      simpa [List.filter_cons] using hi
    · have keep : (d != 1) = true := by simp [hd]
      have grow : l.prod < d * l.prod := by
        have hd' : 1 < d := by omega
        simpa only [one_mul] using mul_lt_mul_of_pos_right hd' hl
      have len : (l.filter (fun d => d != 1)).length + 1 ≤ l.prod := by omega
      simpa [List.filter_cons, keep, hd] using lt_of_le_of_lt len grow

-- Adapted from the private list argument in the parent reduction.
lemma smooth_digits {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (small : ∀ d ∈ l, d < 14) (hn : l.prod ≠ 0) (hd : p ∣ l.prod) : p ≤ 13 := by
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons d ds ih =>
    rw [List.prod_cons] at hn hd
    rcases hp.dvd_mul.mp hd with h | h
    · have pos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hn).1
      exact (Nat.le_of_dvd pos h).trans (Nat.le_of_lt_succ (small d (by simp)))
    · exact ih (fun e he => small e (by simp [he])) (mul_ne_zero_iff.mp hn).2 h

lemma smooth_iter {m : ℕ} (sm : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13)
    (j : ℕ) (pos : 0 < (digitProduct^[j]) m) :
    ∀ p : ℕ, p.Prime → p ∣ (digitProduct^[j]) m → p ≤ 13 := by
  cases j with
  | zero => exact sm
  | succ j =>
    rw [Function.iterate_succ_apply'] at pos ⊢
    intro p hp hd
    by_cases hz : (digitProduct^[j]) m = 0
    · simp [hz, digitProduct] at pos
    · simp only [digitProduct, if_neg hz] at pos hd
      exact smooth_digits hp _ (fun _ => Nat.digits_lt_base (by decide)) pos.ne' hd

def H1 : Prop :=
  ∀ B : ℕ, {m : ℕ | 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) ∧
    0 < digitProduct m ∧ ((Nat.digits 14 m).filter (fun d => d != 1)).length ≤ B}.Finite

def H2 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) →
    ¬ 7 ∣ m → 14 ≤ (digitProduct^[9]) m → (digitProduct^[10]) m = 0 →
    (digitProduct^[9]) m ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a321137_c2_R1.H2 := by
  intro sparseFinite terminal
  obtain ⟨B, hB⟩ := terminal
  let S := {m : ℕ | 0 < m ∧ Persistence m 10 ∧
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) ∧ ¬ 7 ∣ m}
  have large : ∀ m ∈ S, ∀ i : ℕ, i < 10 → 14 ≤ (digitProduct^[i]) m := by
    intro m hm i hi
    by_contra! h
    have hle : 10 ≤ i := hm.2.1.2 h
    omega
  have back : ∀ j : ℕ, j < 10 →
      ((digitProduct^[j+1]) '' S).Finite → ((digitProduct^[j]) '' S).Finite := by
    intro j hj fin
    obtain ⟨K, hk⟩ := fin.bddAbove
    refine ((Set.finite_Iic B).union (sparseFinite K)).subset ?_
    rintro _ ⟨m, hm, rfl⟩
    have pos : 0 < (digitProduct^[j]) m := lt_of_lt_of_le (by decide) (large m hm j hj)
    have le : (digitProduct^[j+1]) m ≤ K := hk ⟨m, hm, rfl⟩
    by_cases zero : (digitProduct^[j+1]) m = 0
    · have h9 : j = 9 := by
        by_contra hne
        have := large m hm (j+1) (by omega)
        omega
      subst j
      exact Or.inl (hB m hm.1 hm.2.2.1 hm.2.2.2 (large m hm 9 (by decide)) zero)
    · right
      rw [Function.iterate_succ_apply'] at zero le
      refine ⟨pos, smooth_iter hm.2.2.1 j pos, Nat.pos_of_ne_zero zero, ?_⟩
      simp only [digitProduct, if_neg pos.ne'] at zero le
      exact (sparse _ (Nat.pos_of_ne_zero zero)).le.trans le
  have last : ((digitProduct^[10]) '' S).Finite := by
    refine (Set.finite_Iio (14 : ℕ)).subset ?_
    rintro _ ⟨m, hm, rfl⟩
    exact hm.2.1.1
  have go : ∀ k : ℕ, k ≤ 10 → ((digitProduct^[10-k]) '' S).Finite := by
    intro k
    induction k with
    | zero => intro _; exact last
    | succ k ih =>
      intro hk
      apply back (10 - (k+1)) (by omega)
      rw [show 10 - (k+1) + 1 = 10-k by omega]
      exact ih (by omega)
  change S.Finite
  simpa only [Nat.sub_self, Function.iterate_zero, Set.image_id] using go 10 le_rfl

end OMA.R_oeis_a321137_c2_R1_H2_R1

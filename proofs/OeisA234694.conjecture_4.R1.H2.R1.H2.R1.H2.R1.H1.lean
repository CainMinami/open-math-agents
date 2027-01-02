import OMAReductions.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A window criterion for two linked prime indices. Enumerate all nonprimes
starting with 0,1. The primes immediately after those nonprimes encode
each distinct offset once, so candidate indices can be checked independently.
-/

namespace Offsets234694

noncomputable def missing (d : ℕ) := Nat.nth (fun x : ℕ => ¬ x.Prime) d

def good (r : ℕ) := r.Prime ∧ (Nat.nth Nat.Prime r - (r+1)).Prime

def witness (n : ℕ) := ∃ k, 0 < k ∧ k < n ∧
  let m := k + Nat.nth Nat.Prime (n - k - 1)
  Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

lemma partition_count (x : ℕ) :
    Nat.count Nat.Prime x + Nat.count (fun y : ℕ => ¬ y.Prime) x = x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : x.Prime <;> simp only [hp, not_true_eq_false, not_false_eq_true,
      if_true, if_false] <;> omega

lemma offset_of_gap {d : ℕ} (h : (missing d + 1).Prime) :
    Nat.count Nat.Prime (missing d + 1) + d = missing d := by
  have hn : Nat.nth (fun y : ℕ => ¬ y.Prime) d ≠ 0 := by
    change missing d ≠ 0
    have := h.two_le
    omega
  have hx : ¬ (missing d).Prime := Nat.nth_mem_of_ne_zero hn
  have hd : Nat.count (fun y : ℕ => ¬ y.Prime) (missing d) = d :=
    Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hn)
  rw [Nat.count_succ, if_neg hx, add_zero]
  have hpart := partition_count (missing d)
  omega

lemma from_gap {n r : ℕ} (hr : n ≤ r) (hg : good r)
    (hb : missing (r + 1 - n) < r) (hp : (missing (r + 1 - n) + 1).Prime) :
    witness n := by
  let x := missing (r + 1 - n)
  have he : Nat.count Nat.Prime (x+1) + (r + 1 - n) = x := offset_of_gap hp
  change x < r at hb
  refine ⟨r-x, by omega, by omega, ?_⟩
  dsimp only
  rw [show n - (r-x) - 1 = Nat.count Nat.Prime (x+1) by omega,
    Nat.nth_count (show (x+1).Prime from hp), show r-x+(x+1) = r+1 by omega,
    Nat.add_sub_cancel]
  exact hg

/-- The consecutive primes 2 and 3 give the same offset. Use 2 in that case. -/
lemma before_prime {p : ℕ} (hp : p.Prime) :
    ∃ x : ℕ, ¬x.Prime ∧ (x+1).Prime ∧ x < p ∧
      x + Nat.count Nat.Prime p + 1 = p + Nat.count Nat.Prime x := by
  by_cases he : p = 3
  · subst p
    exact ⟨1, by decide, by decide, by decide, by decide⟩
  have hpos := hp.two_le
  have hnp : ¬ (p-1).Prime := by
    intro h
    have hlo := h.two_le
    rcases h.eq_two_or_odd with ha | ha <;> rcases hp.eq_two_or_odd with hb | hb <;> omega
  have hc : Nat.count Nat.Prime (p-1) = Nat.count Nat.Prime p := by
    have h := Nat.count_succ_eq_count_iff.mpr hnp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h.symm
  exact ⟨p-1, hnp, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)], by omega, by omega⟩

lemma gaps_iff (n : ℕ) : witness n ↔
    ∃ r ≥ n, good r ∧ missing (r+1-n) < r ∧ (missing (r+1-n) + 1).Prime := by
  constructor
  · rintro ⟨k, hk, hkn, hw⟩
    let i := n-k-1
    let p := Nat.nth Nat.Prime i
    have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hi : Nat.count Nat.Prime p = i :=
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    obtain ⟨x,hx,hxp,hlt,he⟩ := before_prime hp
    have hc := partition_count x
    have hlow : 2 ≤ p := hp.two_le
    have bound : ∀ j, j + 2 ≤ Nat.nth Nat.Prime j := by
      intro j
      induction j with
      | zero => rw [Nat.nth_prime_zero_eq_two]
      | succ j ih =>
        have h : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j+1) :=
          Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
        omega
    have hdiff : i + 2 ≤ p := bound i
    have hn : i = n-k-1 := rfl
    have hd : k + p - 1 + 1 - n = Nat.count (fun y : ℕ => ¬ y.Prime) x := by omega
    have hm : missing (k+p-1+1-n) = x := by
      rw [hd]
      exact Nat.nth_count (p := fun y : ℕ => ¬ y.Prime) hx
    refine ⟨k+p-1, by omega, ?_, by rw [hm]; omega, by rwa [hm]⟩
    rw [good, Nat.sub_add_cancel (by omega : 1 ≤ k+p)]
    exact hw
  · rintro ⟨r,hr,hg,hb,hp⟩
    exact from_gap hr hg hb hp


lemma window {n r : ℕ} (hn : 2 ≤ n) (hr : n ≤ r) (hp : (missing (r+1-n) + 1).Prime) :
    missing (r+1-n) < r ↔ r ≤ Nat.nth Nat.Prime (n-2) := by
  have hx : Nat.nth (fun y : ℕ => ¬ y.Prime) (r+1-n) ≠ 0 := by
    change missing (r+1-n) ≠ 0
    have := hp.two_le
    omega
  have hnd : ¬ (missing (r+1-n)).Prime := Nat.nth_mem_of_ne_zero hx
  have hcount : Nat.count (fun y : ℕ => ¬ y.Prime) (missing (r+1-n)) = r+1-n :=
    Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hx)
  have he := partition_count r
  rw [← Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime]
  constructor
  · intro h
    have hlt := Nat.count_strict_mono (p := fun y : ℕ => ¬ y.Prime) hnd h
    omega
  · intro h
    exact Nat.lt_of_count_lt_count (p := fun y : ℕ => ¬ y.Prime) (by omega)

theorem window_iff {n : ℕ} (hn : 2 ≤ n) : witness n ↔
    ∃ r ∈ Finset.Icc n (Nat.nth Nat.Prime (n-2)),
      good r ∧ (missing (r+1-n) + 1).Prime := by
  rw [gaps_iff]
  constructor
  · rintro ⟨r, hr, hg, hb, hp⟩
    exact ⟨r, Finset.mem_Icc.mpr ⟨hr, (window hn hr hp).mp hb⟩, hg, hp⟩
  · rintro ⟨r, h, hg, hp⟩
    obtain ⟨hr, hu⟩ := Finset.mem_Icc.mp h
    exact ⟨r, hr, hg, (window hn hr hp).mpr hu, hp⟩

end Offsets234694

theorem OMA.solution : OMA.R_OeisA234694_conjecture_4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact Offsets234694.window_iff hn


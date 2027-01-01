import OMAStatements.S_oeis_a299439_c2
import Mathlib

/-
The mathematics is the observation of Hermessz in upstream issue 182225 (2026-12-02):
n - 2 ones together with x and y have equal sum and product exactly when (x-1)(y-1) = n - 1,
so a factorisation n - 1 = d * e with d, e >= 2 gives a list of n numbers bounded by d + e < n,
and therefore a(n) = n forces n - 1 to be prime. Part 1 is the first comment of the entry
(Chai Wah Wu, OEIS A299439), with the list (1,..,1,2,n) it names. Only the Lean is new here.
-/

open Finset

namespace OMA.P_oeis_a299439_c2

open OMA.S_oeis_a299439_c2

/-- The list of `t + 2` numbers consisting of `x`, `y` and `t` ones. -/
def pairList (x y t : ℕ) : Fin (t + 2) → ℕ :=
  Fin.cons x (Fin.cons y (fun _ => 1))

lemma pairList_prod (x y t : ℕ) : (∏ j, pairList x y t j) = x * y := by
  unfold pairList
  rw [Fin.prod_cons, Fin.prod_cons]
  simp

lemma pairList_sum (x y t : ℕ) : (∑ j, pairList x y t j) = x + (y + t) := by
  unfold pairList
  rw [Fin.sum_cons, Fin.sum_cons]
  simp

lemma pairList_mem (x y t : ℕ) (j : Fin (t + 2)) :
    pairList x y t j = x ∨ pairList x y t j = y ∨ pairList x y t j = 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · left; simp [pairList]
  · refine Fin.cases ?_ (fun i2 => ?_) i
    · right; left; simp [pairList]
    · right; right; simp [pairList]

/-- If `x * y = x + y + t` then `t + 2` numbers bounded by `k` have equal product and sum. -/
lemma represents_of_pair (x y t k : ℕ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hxk : x ≤ k)
    (hyk : y ≤ k) (hk1 : 1 ≤ k) (h : x * y = x + (y + t)) :
    Represents k (t + 2) := by
  refine ⟨pairList x y t, fun j => ?_, ?_⟩
  · rcases pairList_mem x y t j with hj | hj | hj
    · rw [hj]; exact ⟨hx1, hxk⟩
    · rw [hj]; exact ⟨hy1, hyk⟩
    · rw [hj]; exact ⟨le_refl 1, hk1⟩
  · rw [pairList_prod, pairList_sum]; exact h

/-- Part 1: the entry list `(1,..,1,2,n)`. -/
lemma part_one : ∀ n : ℕ, 2 ≤ n → Represents n n := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 2 := ⟨n - 2, by omega⟩
  exact represents_of_pair 2 (t + 2) t (t + 2) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by ring)

/-- Part 2: a factorisation of `n - 1` gives a bound below `n`. -/
lemma part_two : ∀ n : ℕ, 3 ≤ n → ¬ Nat.Prime (n - 1) → ∃ k : ℕ, k < n ∧ Represents k n := by
  intro n hn hnp
  obtain ⟨d, hdvd, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ n - 1) hnp
  obtain ⟨e, he⟩ := hdvd
  have he2 : 2 ≤ e := by
    by_contra hc
    interval_cases e <;> omega
  have hsum : d + e ≤ d * e := Nat.add_le_mul hd2 he2
  refine ⟨d + e, by omega, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n = t + 2 := ⟨n - 2, by omega⟩
  subst ht
  have ht1 : t + 1 = d * e := by omega
  have hexp : (d + 1) * (e + 1) = d * e + (d + e + 1) := by ring
  exact represents_of_pair (d + 1) (e + 1) t (d + e) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

end OMA.P_oeis_a299439_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a299439_c2.main :=
  ⟨OMA.P_oeis_a299439_c2.part_one, OMA.P_oeis_a299439_c2.part_two, by
    intro n hn hL
    by_contra hnp
    obtain ⟨k, hk, hrep⟩ := OMA.P_oeis_a299439_c2.part_two n hn hnp
    exact absurd (hL.2 hrep) (by omega)⟩

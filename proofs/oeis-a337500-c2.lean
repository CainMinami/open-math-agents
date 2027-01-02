import OMAStatements.S_oeis_a337500_c2
import Mathlib

/-!
Route.

Part (i), the enumeration, is this edition's: splitting the vote sequences by the number k of
votes for the first candidate, the margin is 2k - n, so a sequence is counted exactly when
|n - 2k| <= 3, and the fibre over k has binomial(n,k) members because sending a sequence to the
set of positions voting for the first candidate is a bijection onto the k-element subsets of
Fin n. Summing the fibres over k in 0..n gives the earlier edition's sum a n.

Part (ii), the recurrence, is @agchua's earlier proof of this problem, repeated here word for word
up to the change of namespace: only three (n even) or four (n odd) binomials survive, which gives
a(2m) = (3m+1) C(2m,m)/(m+1) and a(2m+1) = 4(2m+1) C(2m,m)/(m+2); with
C(2m+2,m+1) = 2(2m+1) C(2m,m)/(m+1) the recurrence is a rational identity in each parity.
Credit: @agchua.
-/

namespace OMA.P_oeis_a337500_c2

open OMA.S_oeis_a337500_c2 Finset

/-- The positions voting for the first candidate. -/
def support {n : ℕ} (w : Ballot n) : Finset (Fin n) := univ.filter fun i => w i = true

/-- The number of votes for the first candidate. -/
def votesFor {n : ℕ} (w : Ballot n) : ℕ := (support w).card

lemma margin_eq {n : ℕ} (w : Ballot n) : margin w = 2 * (votesFor w : ℤ) - n := by
  classical
  have h1 : ∀ i : Fin n, (if w i = true then (1 : ℤ) else -1)
      = 2 * (if w i = true then (1 : ℤ) else 0) - 1 := by
    intro i; by_cases h : w i = true <;> simp [h]
  rw [margin, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp [votesFor, support]

lemma mem_counted_iff {n : ℕ} (w : Ballot n) :
    |margin w| ≤ 3 ↔ (n ≤ 2 * votesFor w + 3 ∧ 2 * votesFor w ≤ n + 3) := by
  rw [abs_le, margin_eq]
  omega

lemma card_fiber (n k : ℕ) :
    (univ.filter fun w : Ballot n => votesFor w = k).card = n.choose k := by
  classical
  have h : (univ.filter fun w : Ballot n => votesFor w = k).card
      = (powersetCard k (univ : Finset (Fin n))).card := by
    refine card_bij' (fun w _ => support w) (fun s _ => (fun i => decide (i ∈ s) : Ballot n))
      ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      simp [mem_powersetCard, ← hw.2, votesFor]
    · intro s hs
      rw [mem_powersetCard] at hs
      have hsupp : support (fun i => decide (i ∈ s) : Ballot n) = s := by ext i; simp [support]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [votesFor, hsupp]; exact hs.2⟩
    · intro w hw; funext i; simp [support]
    · intro s hs; ext i; simp [support]
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

lemma count_eq (n : ℕ) : N n = a n := by
  classical
  have hmaps : ((counted n : Finset (Ballot n)) : Set (Ballot n)).MapsTo votesFor
      (Finset.range (n + 1)) := by
    intro w _
    have hle : votesFor w ≤ n := by
      simpa [votesFor, support, Fintype.card_fin] using
        Finset.card_filter_le (univ : Finset (Fin n)) (fun i => w i = true)
    simpa using Nat.lt_succ_of_le hle
  rw [N, Finset.card_eq_sum_card_fiberwise hmaps, a]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hc : n ≤ 2 * k + 3 ∧ 2 * k ≤ n + 3
  · rw [if_pos hc, ← card_fiber n k]
    congr 1
    ext w
    simp only [counted, Finset.mem_filter, Finset.mem_univ, true_and, mem_counted_iff]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro h; exact ⟨by rw [h]; exact hc, h⟩
  · rw [if_neg hc, Finset.card_eq_zero]
    ext w
    simp only [counted, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and, mem_counted_iff]
    rintro ⟨hw1, hw2⟩ h
    exact hc (by rw [← h]; exact ⟨hw1, hw2⟩)

theorem even337500 (m : ℕ) : (a (2 * m) : ℚ) = (3 * m + 1) * Nat.centralBinom m / (m + 1) := by
  rcases m with _ | p
  · norm_num [a]
  rw [eq_div_iff (by positivity), a, ← sum_filter, show (range _).filter _ = {p, p + 1, p + 2} by
      ext k; simp; omega,
    sum_insert (by simp), sum_insert (by simp), sum_singleton,
    Nat.choose_symm_of_eq_add (by omega : 2 * (p + 1) = p + 2 + p),
    Nat.centralBinom_eq_two_mul_choose]
  have hr := Nat.choose_succ_right_eq (2 * (p + 1)) p
  rw [show 2 * (p + 1) - p = p + 2 by omega] at hr
  qify at hr
  push_cast
  linear_combination (-2) * hr

theorem odd337500 (m : ℕ) :
    (a (2 * m + 1) : ℚ) = 4 * (2 * m + 1) * Nat.centralBinom m / (m + 2) := by
  rcases m with _ | p
  · norm_num [a, sum_range_succ]
  rw [eq_div_iff (by positivity), a, ← sum_filter,
    show (range _).filter _ = {p, p + 1, p + 2, p + 3} by ext k; simp; omega,
    sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_singleton,
    Nat.choose_symm_of_eq_add (by omega : 2 * (p + 1) + 1 = p + 3 + p),
    Nat.choose_symm_of_eq_add (by omega : 2 * (p + 1) + 1 = p + 2 + (p + 1)),
    Nat.centralBinom_eq_two_mul_choose]
  have hr := Nat.choose_succ_right_eq (2 * (p + 1) + 1) p
  have hc := Nat.choose_mul_succ_eq (2 * (p + 1)) (p + 1)
  rw [show 2 * (p + 1) + 1 - p = p + 3 by omega] at hr
  rw [show 2 * (p + 1) + 1 - (p + 1) = p + 2 by omega] at hc
  qify at hr hc
  push_cast
  linear_combination (-2) * hr - 4 * hc

end OMA.P_oeis_a337500_c2

open OMA.P_oeis_a337500_c2 OMA.S_oeis_a337500_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a337500_c2.main := by
  refine ⟨count_eq, ?_⟩
  intro n hn
  have c (m : ℕ) : (Nat.centralBinom (m + 1) : ℚ) = 2 * (2 * m + 1) * Nat.centralBinom m / (m + 1) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.succ_mul_centralBinom_succ m
    qify at this
    linear_combination this
  qify
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 3 ∨ n = 2 * m + 4 := ⟨(n - 3) / 2, by omega⟩
  rw [show 2 * m + 3 - 1 = 2 * (m + 1) by omega, show 2 * m + 3 - 2 = 2 * m + 1 by rfl,
    show 2 * m + 3 - 3 = 2 * m by rfl, show 2 * m + 3 = 2 * (m + 1) + 1 by omega]
  on_goal 2 => rw [show 2 * m + 4 - 1 = 2 * (m + 1) + 1 by omega,
    show 2 * m + 4 - 2 = 2 * (m + 1) by omega,
    show 2 * m + 4 - 3 = 2 * m + 1 by rfl, show 2 * m + 4 = 2 * (m + 2) by omega]
  all_goals simp only [even337500, odd337500, c]; push_cast; field_simp; ring

import OMAReductions.R_oeis_a364969_R2
import Mathlib

/-!
# A364969: separating row lengths and the parity of rank crossings

At an odd cutoff, rows of length at least y are in bijection with visits
of rank y. Those at even positions are followed by an odd label y.
We formalize this accounting and turn it into a local sufficient condition
for a logarithmic lower bound at the next lookup.
-/
-- Credit: @kumagi
-- Source: https://oeis.org/A364969
-- Credit: @alan008 for the parent reduction and prefix lemmas.
-- Credit: @HoganV for the odd-cutoff counting identity in the parent notes.

namespace OMA.R_oeis_a364969_R2_H2_R2
open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R2 (rank_step rank_monotone bounds read_even odd_rank prefix_member)
open Finset

/-- Exactly one new row reaches height y when the new visit has rank y. -/
lemma crossing (S : Finset ℕ) (i y : ℕ) (hi : a (i+1) ∈ S) :
    (∑ x ∈ S, if y ≤ (pre (i+1)).count x then 1 else 0) =
    (∑ x ∈ S, if y ≤ (pre i).count x then 1 else 0) +
      if (pre (i+1)).count (a (i+1)) = y then 1 else 0 := by
  let z := a (i+1)
  have eq : (∑ x ∈ S.erase z, if y ≤ (pre (i+1)).count x then 1 else 0) =
      ∑ x ∈ S.erase z, if y ≤ (pre i).count x then 1 else 0 := by
    apply sum_congr rfl
    intro x hx
    rw [rank_step, if_neg (mem_erase.mp hx).1.symm, Nat.add_zero]
  rw [← add_sum_erase S (fun x => if y ≤ (pre (i+1)).count x then 1 else 0) hi,
    ← add_sum_erase S (fun x => if y ≤ (pre i).count x then 1 else 0) hi]
  unfold z at eq
  rw [eq, rank_step, if_pos rfl]
  split_ifs <;> omega

/-- Split total counts into odd visits and their even lookups. -/
lemma label_sum (k y : ℕ) :
    (pre (2*k+1)).count y = (∑ i ∈ range (k+1), if a (2*i+1) = y then 1 else 0) +
      (∑ i ∈ range k, if a (a (2*i+1)) = y then 1 else 0) := by
  induction k with
  | zero =>
    rw [sum_range_succ, sum_range_zero, sum_range_zero, add_zero]
    exact rank_step 0 y
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, rank_step, rank_step, ih,
      read_even (index := 2*k+1) (by omega) (by omega),
      sum_range_succ _ (k+1), sum_range_succ (fun i => if a (a (2*i+1)) = y then 1 else 0) k,
      show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rw [show 2*k+1+1+1 = 2*k+2+1 by omega]
    omega

/-- Count tall rows in any ambient alphabet containing the prefix. -/
lemma transport (k y : ℕ) (hy : 0 < y) (S : Finset ℕ)
    (hs : ∀ i, 0 < i → i ≤ 2*k+1 → a i ∈ S) :
    (∑ x ∈ S, if y ≤ (pre (2*k+1)).count x then 1 else 0) + (if 1 = y then 1 else 0) =
      (∑ i ∈ range (k+1), if (pre (2*i+1)).count (a (2*i+1)) = y then 1 else 0) +
      (∑ i ∈ range (k+1), if a (2*i+1) = y then 1 else 0) := by
  induction k with
  | zero =>
    have h := crossing S 0 y (hs 1 (by omega) (by omega))
    have h0 : (∑ x ∈ S, if y ≤ (pre 0).count x then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro x _
      exact if_neg (Nat.not_le.mpr hy)
    rw [h0] at h
    rw [sum_range_succ, sum_range_succ (fun i => if a (2*i+1) = y then 1 else 0),
      sum_range_zero, sum_range_zero, zero_add, zero_add]
    rw [h, zero_add]
    rfl
  | succ k ih =>
    have ep := crossing S (2*k+1) y (hs _ (by omega) (by omega))
    have op := crossing S (2*k+1+1) y (hs _ (by omega) (by omega))
    have step := odd_rank (index := 2*k+1+1) (by omega) (by omega)
    specialize ih (fun i hi hi' => hs i hi (by omega))
    rw [sum_range_succ _ (k+1), sum_range_succ (fun i => if a (2*i+1) = y then 1 else 0) (k+1),
      show 2*(k+1)+1 = 2*k+1+1+1 by omega, op, ep, ← step]
    omega

/-- A local dichotomy independent of the next lookup: every set of
rows reaching y either requires at least half as many visits to y, or
the odd crossings exceed both the odd supply and twice the even supply. -/
lemma row_bound (k y : ℕ) (hy : 0 < y) (W : Finset ℕ)
    (hw : ∀ x ∈ W, y ≤ (pre (2*k+1)).count x)
    (budget : (∑ i ∈ range (k+1), if (pre (2*i+1)).count (a (2*i+1)) = y then 1 else 0) ≤
      max (∑ i ∈ range (k+1), if a (2*i+1) = y then 1 else 0)
        (2 * (∑ i ∈ range k, if a (a (2*i+1)) = y then 1 else 0))) :
    W.card + (if 1 = y then 1 else 0) ≤ 2 * (pre (2*k+1)).count y := by
  let S := W ∪ (pre (2*k+1)).toFinset
  have hs : ∀ i, 0 < i → i ≤ 2*k+1 → a i ∈ S := by
    intro i hi hu
    exact mem_union_right W (List.mem_toFinset.mpr (prefix_member hi hu))
  have hcard : W.card ≤ (∑ x ∈ S, if y ≤ (pre (2*k+1)).count x then 1 else 0) := by
    calc
      W.card = ∑ x ∈ W, if y ≤ (pre (2*k+1)).count x then 1 else 0 := by
        rw [sum_congr (s₂ := W) (g := fun _ => 1) rfl
          (fun x hx => if_pos (hw x hx))]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
  have ht := transport k y hy S hs
  rw [label_sum]
  omega

/-- At each sufficiently late odd prefix a rectangle of tall rows
dominates every lookup address reachable by any row length. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ W : Finset ℕ, 2*k+2 < 2^(W.card+2) ∧
    ∀ x ∈ W, ∀ z j : ℕ, 1 ≤ j → j ≤ (pre (2*k+1)).count z →
      a j ≤ (pre (2*k+1)).count x

/-- Parity balance on the lookup range. Count odd visits of rank y,
odd labels y and completed parent lookups y, respectively. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ z j : ℕ, 1 ≤ j → j ≤ (pre (2*k+1)).count z →
    let y := a j
    (∑ i ∈ range (k+1), if (pre (2*i+1)).count (a (2*i+1)) = y then 1 else 0) ≤
      max (∑ i ∈ range (k+1), if a (2*i+1) = y then 1 else 0)
        (2 * (∑ i ∈ range k, if a (a (2*i+1)) = y then 1 else 0))

/-- No two completed even-to-odd transitions have the same ordered pair:
a repeated source emits a strictly larger rank. -/
lemma distinct_edges {i j : ℕ} (hlt : i < j)
    (heq : a (2*i+2) = a (2*j+2)) : a (2*i+2+1) < a (2*j+2+1) := by
  rw [odd_rank (index := 2*i+2) (by omega) (by omega),
    odd_rank (index := 2*j+2) (by omega) (by omega), heq]
  have hm := rank_monotone (a (2*j+2)) (show 2*i+2 ≤ 2*j+1 by omega)
  exact lt_of_le_of_lt hm (by rw [rank_step, if_pos rfl]; exact Nat.lt_succ_self _)

/-- Unconditional finite lower bound on the number of distinct labels. -/
lemma support_size (k : ℕ) : k ≤ (pre (2*k+1)).toFinset.card ^ 2 := by
  let S := (pre (2*k+1)).toFinset
  let edge := fun i : ℕ => (a (2*i+2), a (2*i+2+1))
  have hm : Set.MapsTo edge (↑(range k)) (↑(S ×ˢ S)) := by
    intro i hi
    have := mem_range.mp hi
    exact mem_product.mpr ⟨List.mem_toFinset.mpr (prefix_member (by omega) (by omega)),
      List.mem_toFinset.mpr (prefix_member (by omega) (by omega))⟩
  have hinj : Set.InjOn edge (↑(range k)) := by
    intro i _ j _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((distinct_edges h h₁).ne h₂).elim
    · exact h
    · exact ((distinct_edges h h₁.symm).ne h₂.symm).elim
  simpa only [card_range, card_product, sq, S] using card_le_card_of_injOn edge hm hinj

/-- Even a support bound along arbitrarily late odd prefixes, with any
fixed multiplicative constant, suffices for the original question. -/
theorem coverage_of_support_bound
    (h : ∃ C : ℕ, ∀ N : ℕ, ∃ k ≥ N, (pre (2*k+1)).toFinset.card ≤
      C * (pre (2*k+1)).count 1) :
    ∀ x : ℕ, 1 ≤ x → ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
  obtain ⟨C,hc⟩ := h
  apply OMA.R_oeis_a364969_R2.full_of_recurring_one
  apply Set.infinite_of_forall_exists_gt
  intro b
  by_contra! late
  have frozen (t : ℕ) (ht : b ≤ t) : (pre t).count 1 = (pre b).count 1 := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have ne : a (t+1) ≠ 1 := fun he => by
        have := late (t+1) he
        omega
      rw [rank_step, if_neg ne, ih, Nat.add_zero]
  obtain ⟨k, hk, hs⟩ := hc ((C * (pre b).count 1)^2 + b + 1)
  rw [frozen (2*k+1) (by omega)] at hs
  have hle := (support_size k).trans (Nat.pow_le_pow_left hs 2)
  omega

/-- The parity budget alone implies a square-root lower bound for the
number of ones on all sufficiently late odd prefixes. -/
theorem many_ones (h : H2) : ∃ K : ℕ, ∀ k ≥ K,
    (pre (2*k+1)).toFinset.card + 1 ≤ 2 * (pre (2*k+1)).count 1 ∧
    k ≤ (2 * (pre (2*k+1)).count 1)^2 := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, fun k h₁ => ?_⟩
  have hc : 1 ≤ (pre (2*k+1)).count 1 :=
    List.count_pos_iff.mpr (prefix_member (position := 1) (by decide) (by omega))
  have ht := row_bound k 1 (by decide) (pre (2*k+1)).toFinset
    (fun x hx => List.count_pos_iff.mpr (List.mem_toFinset.mp hx)) (hk k h₁ 1 1 le_rfl hc)
  exact ⟨ht, (support_size k).trans (Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans ht) 2)⟩

/-- The parity hypothesis alone implies the original coverage statement. -/
theorem coverage (h : H2) : ∀ x : ℕ, 1 ≤ x → ∃ n : ℕ, 1 ≤ n ∧ a n = x := by
  obtain ⟨K, hk⟩ := many_ones h
  apply coverage_of_support_bound
  exact ⟨2, fun N => ⟨max K N, le_max_right _ _,
    (Nat.le_add_right _ _).trans (hk _ (le_max_left K N)).1⟩⟩

/-- A logarithmic lower bound simultaneously for every reachable lookup,
including addresses other than the next odd output. -/
lemma lookup_bound (h₁ : H1) (h₂ : H2) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ z j : ℕ, 1 ≤ j → j ≤ (pre (2*k+1)).count z →
      2*k+2 < 4^((pre (2*k+1)).count (a j) + 1) := by
  obtain ⟨B, hb⟩ := h₁
  obtain ⟨C, hc⟩ := h₂
  refine ⟨max B C, fun k hk z j hj hlen => ?_⟩
  obtain ⟨W, hw, hr⟩ := hb k (by omega)
  have h := row_bound k (a j) (bounds j hj).1 W (fun x hx => hr x hx z j hj hlen)
    (hc k (by omega) z j hj hlen)
  apply lt_of_lt_of_le hw
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a364969_R2.H2 := by
  intro h₁ h₂
  obtain ⟨K, hk⟩ := lookup_bound h₁ h₂
  refine ⟨2*K+4, ?_⟩
  intro n hn _ he
  obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+1+1 := ⟨n/2-1, by omega⟩
  have hj := (bounds (2*k+1) (by omega)).1
  have heq := odd_rank (index := 2*k) (by omega) (by omega)
  have hle : a (2*k+1) ≤ (pre (2*k+1)).count (a (2*k)) := by
    rw [heq]
    exact rank_monotone _ (by omega : 2*k ≤ 2*k+1)
  have hb := hk k (by omega) _ _ hj hle
  intro r
  have hr : r = (pre (2*k+1)).count (a (a (2*k+1))) + 1 := by
    unfold r
    rw [rank_step, if_pos rfl, read_even (index := 2*k+1) (by omega) (by omega)]
  apply lt_of_le_of_lt (List.count_le_length (a := r))
  rw [OMA.R_oeis_a364969_R2.prefix_size, hr]
  exact hb

end OMA.R_oeis_a364969_R2_H2_R2


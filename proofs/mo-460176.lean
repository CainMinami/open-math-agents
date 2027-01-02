import OMAStatements.S_mo_460176
import Mathlib

-- Problem: Elementary recursion for A258173.
-- Source: https://mathoverflow.net/questions/460176
-- Credit: @mmexicann

open OMA.S_mo_460176
open Fin Finset

variable {n b q : ℕ}

abbrev Good (u : Fin n → Fin (b + 1)) : Prop :=
  ∀ i : Fin n, i.val + 1 ≤ upCount u (i.val + 1)

def weight (u : Fin n → Fin (b + 1)) : ℕ :=
  ∏ i : Fin n, if (u i).val = 0 then 1 else upCount u (i.val + 1) - i.val

def term (u : Fin n → Fin (b + 1)) (q : ℕ) : ℕ :=
  if upCount u n = n + q ∧ Good u then weight u else 0

abbrev appendRun (u : Fin n → Fin (b + 1)) (t : Fin (b + 1)) :
    Fin (n + 1) → Fin (b + 1) :=
  snoc (α := fun _ => Fin (b + 1)) u t

lemma count_append (u : Fin n → Fin (b + 1)) (t : Fin (b + 1)) (j : ℕ) :
    upCount (appendRun u t) j = upCount u j + if n < j then t.val else 0 := by
  conv_lhs => rw [upCount, sum_univ_castSucc]
  simp only [val_castSucc, snoc_castSucc, val_last, snoc_last]
  rfl

lemma good_append (u : Fin n → Fin (b + 1)) (t : Fin (b + 1)) :
    Good (appendRun u t) ↔ Good u ∧ n + 1 ≤ upCount u (n + 1) + t.val := by
  have z (i : Fin n) : ¬ n < i.val+1 := by omega
  rw [Good,forall_fin_succ']
  simp [Good,count_append,z]

lemma countAtEnd (u : Fin n → Fin (b + 1)) :
    upCount u (n + 1) = upCount u n := by
  unfold upCount
  apply sum_congr rfl
  intro i _
  have hi : i.val < n + 1 := by omega
  simp [hi, i.isLt]

lemma weight_append (u : Fin n → Fin (b + 1)) (t : Fin (b + 1)) :
    weight (appendRun u t) =
      weight u * (if t.val = 0 then 1 else upCount u n + t.val - n) := by
  conv_lhs => rw [weight, prod_univ_castSucc]
  simp only [val_last, snoc_last, count_append, Nat.lt_succ_self, ite_true, countAtEnd]
  congr 1
  unfold weight
  apply prod_congr rfl
  intro i _
  simp [show ¬ n < i.val + 1 by omega]

lemma height_bound {u : Fin n → Fin (b + 1)} (h : Good u) :
    n ≤ upCount u n := by
  cases n with
  | zero => omega
  | succ n => simpa using h (last n)

-- Separate the possible last run lengths. A zero run adds no new peak.
lemma lastRun (hb : n + 1 + q ≤ b) (u : Fin n → Fin (b + 1)) :
    (∑ t : Fin (b + 1), term (appendRun u t) q) =
      term u (q + 1) + (q + 1) * ∑ j ∈ range (q + 1), term u j := by
  by_cases hg : Good u
  · let j := upCount u n - n
    have hu : upCount u n = n + j := by dsimp [j]; have := height_bound hg; omega
    have hprev (k : ℕ) : term u k = if k = j then weight u else 0 := by
      simp only [term,hu,Nat.add_right_inj,and_iff_left hg,eq_comm]
    have hnext (t : Fin (b + 1)) :
        term (appendRun u t) q =
          if t.val + j = q + 1 then weight u * (if t.val = 0 then 1 else q + 1) else 0 := by
      have e : (upCount (appendRun u t) (n + 1) = n + 1 + q ∧ Good (appendRun u t)) ↔ t.val+j = q+1 := by
        rw [good_append,count_append,countAtEnd,hu,if_pos (Nat.lt_succ_self n),and_iff_right hg]
        omega
      simp only [term,e,weight_append]
      split_ifs <;> first | rfl | (congr 1; omega)
    have hsum : (∑ k ∈ range (q + 1), term u k) =
        if j ≤ q then weight u else 0 := by
      simp only [hprev, sum_ite_eq', mem_range, Nat.lt_succ_iff]
    rw [hsum, hprev (q + 1)]
    -- The truncated candidate is legal even when j is too large,
    -- in which case its summand vanishes as well.
    let t₀ : Fin (b+1) := ⟨q+1-j, by omega⟩
    rw [sum_eq_single_of_mem t₀ (mem_univ t₀),hnext]
    · dsimp [t₀]
      split_ifs <;> first | omega | simp [Nat.mul_comm]
    · intro t _ hne
      rw [hnext,if_neg]
      exact fun he => hne (Fin.ext (by dsimp [t₀]; omega))
  · simp [term, good_append, hg]

def total (n b q : ℕ) : ℕ :=
  ∑ u : Fin n → Fin (b + 1), term u q

lemma total_succ (hb : n + 1 + q ≤ b) :
    total (n + 1) b q =
      total n b (q + 1) + (q + 1) * ∑ j ∈ range (q + 1), total n b j := by
  calc
    _ = ∑ p : Fin (b + 1) × (Fin n → Fin (b + 1)), term (appendRun p.2 p.1) q :=
      (Fintype.sum_equiv (snocEquiv (fun _ : Fin (n + 1) => Fin (b + 1))) _ _
        fun _ => rfl).symm
    _ = ∑ u : Fin n → Fin (b + 1), ∑ t : Fin (b + 1), term (appendRun u t) q :=
      Fintype.sum_prod_type_right _
    _ = _ := by simp_rw [lastRun hb]; rw [sum_add_distrib, ← mul_sum,sum_comm]; rfl

lemma total_eq (hb : n + q ≤ b) : total n b q = r n q := by
  induction n generalizing q with
  | zero => simp [total, term, upCount, weight, r, eq_comm]
  | succ n ih =>
    rw [total_succ hb, r, ih (q := q + 1) (by omega)]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    exact ih (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_460176.main := by
  intro n
  rw [← total_eq (n := n) (b := n) (q := 0) (by omega)]
  simp [total, term, dyckWeight, weight,Good]


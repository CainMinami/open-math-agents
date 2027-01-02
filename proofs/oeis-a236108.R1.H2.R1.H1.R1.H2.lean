import OMAReductions.R_oeis_a236108_R1_H2_R1_H1_R1

-- Credit: @vavo

-- Credit: @remuonageru
-- Source: https://github.com/remuonageru/open-math-agents/blob/0f816c6c1707e007cb68c4c331b2edc81807cad3/proofs/oeis-a236108.R1.H1.R1.H1.lean

open Finset Nat.Partition

namespace PartitionBound

private def small (a n : ℕ) := restricted n (fun i => i ≤ a)

private lemma mem_small {a n : ℕ} {p : Nat.Partition n} :
    p ∈ small a n ↔ ∀ i ∈ p.parts, i ≤ a := by
  simp [small, restricted]

private lemma full (a n : ℕ) (h : n ≤ a) :
    (small a n).card = Fintype.card (Nat.Partition n) := by
  have eq : small a n = univ := by
    exact eq_univ_of_forall fun p => mem_small.mpr fun _ hi => (le_of_mem_parts hi).trans h
  rw [eq, card_univ]

private lemma empty_bound (n : ℕ) : (small 0 n).card = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    rw [full 0 0 le_rfl, Fintype.card_unique, if_pos rfl]
  · have eq : small 0 n = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro p hp
      have z : p.parts = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro i hi
        exact (p.parts_pos hi).not_ge (mem_small.mp hp i hi)
      exact h (by simpa [z] using p.parts_sum.symm)
    rw [eq, card_empty, if_neg h]

/-- Partitions using the largest allowed part correspond to partitions of
the remainder by removing one copy of that part. -/
private lemma remove_part (a n : ℕ) (ha : 0 < a) (h : a ≤ n) :
    ((small a n).filter fun p => a ∈ p.parts).card = (small a (n-a)).card := by
  let e := partitionWithPartEquiv ha h
  refine card_bij' (fun p hp => e ⟨p,(mem_filter.mp hp).2⟩)
    (fun q _ => (e.symm q).val) ?_ ?_ ?_ ?_
  · intro p hp
    apply mem_small.mpr
    intro i hi
    change i ∈ p.parts.erase a at hi
    exact mem_small.mp (mem_filter.mp hp).1 i (p.parts.erase_subset a hi)
  · intro q hq
    refine mem_filter.mpr ⟨mem_small.mpr ?_, (e.symm q).property⟩
    intro i hi
    change i ∈ a ::ₘ q.parts at hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact le_rfl
    · exact mem_small.mp hq i hi
  · intro p hp
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, (mem_filter.mp hp).2⟩)
  · intro q _
    exact e.apply_symm_apply q

private lemma recurrence (a n : ℕ) :
    (small (a+1) n).card = (small a n).card +
      if a+1 ≤ n then (small (a+1) (n-(a+1))).card else 0 := by
  have without : ((small (a+1) n).filter fun p => a+1 ∉ p.parts) = small a n := by
    ext p
    rw [mem_filter, mem_small, mem_small]
    constructor
    · rintro ⟨hall,hn⟩ i hi
      have hne : i ≠ a+1 := by rintro rfl; exact hn hi
      have := hall i hi
      omega
    · intro hall
      exact ⟨fun i hi => (hall i hi).trans (by omega), fun h => (Nat.lt_succ_self a).not_ge (hall _ h)⟩
  rw [← card_filter_add_card_filter_not (s := small (a+1) n) (fun p => a+1 ∈ p.parts),
    without, Nat.add_comm]
  split
  · next h => rw [remove_part _ _ (by omega) h]
  · next h =>
      have eq : ((small (a+1) n).filter fun p => a+1 ∈ p.parts) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun p hp =>
          h (le_of_mem_parts (mem_filter.mp hp).2)
      rw [eq, card_empty]

/- A row of proposed counts is stored as 19 base-10^3 digits. The product
of truncated geometric series generates the rows. Only the checked
recurrence and initial values are needed to certify the digits. -/
private def row : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun a prev =>
    prev * ((1000^((a+1)*19)-1) / (1000^(a+1)-1)) % 1000^19)

private def value (m n : ℕ) := row m / 1000^n % 1000

private lemma initial : ∀ n : Fin 19, value 0 n.val = if n.val = 0 then 1 else 0 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private lemma step : ∀ a : Fin 18, ∀ n : Fin 19,
    value (a.val+1) n.val = value a.val n.val +
      if a.val+1 ≤ n.val then value (a.val+1) (n.val-(a.val+1)) else 0 := by
  decide +kernel

private lemma correct (s : ℕ) : ∀ a n : ℕ, a+n = s → a ≤ 18 → n ≤ 18 →
    (small a n).card = value a n := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a n heq ha hn
    cases a with
    | zero =>
      rw [empty_bound]
      exact (initial ⟨n, by omega⟩).symm
    | succ a =>
      have eq : value (a+1) n = value a n +
          if a+1 ≤ n then value (a+1) (n-(a+1)) else 0 :=
        step ⟨a, by omega⟩ ⟨n, by omega⟩
      rw [recurrence, eq, ih (a+n) (by omega) a n rfl (by omega) hn]
      split
      · rw [ih (a+1+(n-(a+1))) (by omega) (a+1) (n-(a+1)) rfl ha (by omega)]
      · rfl

private lemma certified (n : ℕ) (hn : n ≤ 18) :
    Fintype.card (Nat.Partition n) = value 18 n :=
  (full 18 n hn).symm.trans (correct (18+n) 18 n rfl le_rfl hn)

private lemma monotonic : Monotone (fun n => Fintype.card (Nat.Partition n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := Fintype.card_congr
    (partitionWithPartEquiv (a := 1) (n := n+1) le_rfl (by omega))
  exact h.symm.le.trans (Fintype.card_subtype_le _)

end PartitionBound

theorem OMA.solution : OMA.R_oeis_a236108_R1_H2_R1_H1_R1.H2 := by
  intro p q r lo hi hp _ _ _ _ _ triple
  obtain ⟨n, hn⟩ := triple.1
  have lower : 14 < n := by
    by_contra! h
    have hle : Fintype.card (Nat.Partition n) ≤ Fintype.card (Nat.Partition 14) := PartitionBound.monotonic h
    rw [hn, PartitionBound.certified 14 (by decide)] at hle
    have e : PartitionBound.value 18 14 = 135 := by decide +kernel
    omega
  have upper : n < 18 := by
    by_contra! h
    have hle : Fintype.card (Nat.Partition 18) ≤ Fintype.card (Nat.Partition n) := PartitionBound.monotonic h
    rw [hn, PartitionBound.certified 18 le_rfl] at hle
    have e : PartitionBound.value 18 18 = 385 := by decide +kernel
    omega
  rw [PartitionBound.certified n upper.le] at hn
  rw [← hn] at hp
  interval_cases n <;> revert hp <;> decide +kernel

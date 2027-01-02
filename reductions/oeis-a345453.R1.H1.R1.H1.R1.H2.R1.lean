import OMAReductions.R_oeis_a345453_R1_H1_R1_H1_R1

/-!
Count one-step predecessors by the value of the first letter.
At fixed sorting time compare the number of admissible inverse
rotations to the derangement count. Only consecutive occupied sizes
need a cross-product estimate, even if there are gaps in the support.
The known growth bound supplies an occupied row at the boundary.
-/

namespace OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open scoped Classical

def H1 : Prop :=
  let A (i k : ℕ) := (univ.filter (fun p : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x)).card
  let B (i k : ℕ) := ∑ a : Fin (i+1), (univ.filter (fun q : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => q x) = id} k ∧
      q a = a ∧ ∀ x, q (x+a) ≠ x)).card
  ∀ i k : ℕ, A i (k+1) = B i k

def H2 : Prop :=
  ∀ A B : ℕ → ℕ, ∀ L r : ℕ, r < L → 0 < A r → A r ≤ B r →
    (∀ i j, i < j → j < L → 0 < A i + B i → 0 < A j + B j →
      (∀ l, i < l → l < j → A l + B l = 0) →
        B i * A j ≤ A i * B j) →
    ∃ s ≤ r, ∀ j < L, (j < s → B j ≤ A j) ∧ (s ≤ j → A j ≤ B j)

def H3 : Prop :=
  let A (i k : ℕ) := (univ.filter (fun p : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x)).card
  let B (i k : ℕ) := ∑ a : Fin (i+1), (univ.filter (fun q : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => q x) = id} k ∧
      q a = a ∧ ∀ x, q (x+a) ≠ x)).card
  ∀ k : ℕ, 4 ≤ k → ∀ i j : ℕ, i < j → j+1 ≤ k*(k+2) →
    0 < A i k + B i k → 0 < A j k + B j k →
    (∀ l, i < l → l < j → A l k + B l k = 0) →
    B i k * A j k ≤ A i k * B j k

def H4 : Prop :=
  let A (i k : ℕ) := (univ.filter (fun p : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x)).card
  let B (i k : ℕ) := ∑ a : Fin (i+1), (univ.filter (fun q : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => q x) = id} k ∧
      q a = a ∧ ∀ x, q (x+a) ≠ x)).card
  ∀ k : ℕ, 4 ≤ k → A (5*k+3) k ≤ B (5*k+3) k

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a345453_R1_H1_R1_H1_R1.H2 := by
  intro rot threshold minor edge k hk
  let A (i k : ℕ) := (univ.filter (fun p : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x)).card
  let B (i k : ℕ) := ∑ a : Fin (i+1), (univ.filter (fun q : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => q x) = id} k ∧
      q a = a ∧ ∀ x, q (x+a) ≠ x)).card
  have big : 5*k+3 < k*(k+2) := by nlinarith [Nat.mul_le_mul_left k hk]
  have occ : 0 < A (5*k+3) k := by
    have h := many (k-1) (3*k+4)
    rw [show 3*k+4+2*(k-1) = 5*k+2 by omega] at h
    have p : 0 < count (5*k+2) (k-1) := by
      by_contra! no
      rw [show count (5*k+2) (k-1) = 0 by omega,mul_zero] at h
      exact (not_lt_of_ge h) (by positivity)
    have low := derangement_bound (5*k+2) (k-1)
    rw [show k-1+1=k by omega] at low
    change count (5*k+2) (k-1) ≤ 2 * A (5*k+3) k at low
    omega
  obtain ⟨s,hs,sign⟩ := threshold (fun i => A i k) (fun i => B i k) _ _ big occ
    (edge k hk) (fun i j lt hj => minor k hk i j lt (by omega))
  refine ⟨s+1,by omega,?_⟩
  intro j hj
  cases j with
  | zero =>
    have empty (l : ℕ) (hl : 0 < l) :
        (univ.filter (fun p : Equiv.Perm (Fin 0) =>
          IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} l ∧ ∀ x, p x ≠ x)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have bad := (mem_filter.mp hp).2.1.2 (show 0 ∈
        {t : ℕ | (step^[t]) (fun x => p x) = id} from funext fun i => Fin.elim0 i)
      omega
    simp only [empty k (by omega),empty (k+1) (by omega),card_empty,le_refl,implies_true,and_self]
  | succ j =>
    change (j+1 < s+1 → A j (k+1) ≤ A j k) ∧ (s+1 ≤ j+1 → A j k ≤ A j (k+1))
    have eq : A j (k+1) = B j k := rot j k
    rw [eq]
    exact ⟨fun h => (sign j (by omega)).1 (by omega),fun h => (sign j (by omega)).2 (by omega)⟩

end OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H2_R1

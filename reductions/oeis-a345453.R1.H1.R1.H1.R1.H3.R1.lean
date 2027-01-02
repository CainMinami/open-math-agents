import OMAReductions.R_oeis_a345453_R1_H1_R1_H1_R1

/-!
Use only the top two support sizes. Each fixed nonzero position
of a level-k permutation gives a candidate inverse rotation.
The obstruction count records how many positions that rotation
would fix. Odd partial sums of inclusion-exclusion give lower
bounds using factorial moments at level k alone.
-/

namespace OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H3_R1

open Finset OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open scoped Classical

def H1 : Prop :=
  let F (n k : ℕ) := univ.filter (fun x : Equiv.Perm (Fin (n+1)) × Fin (n+1) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => x.1 i) = id} k ∧ x.2 ≠ 0 ∧ x.1 x.2 = x.2)
  let h (n : ℕ) (x : Equiv.Perm (Fin (n+1)) × Fin (n+1)) :=
    (univ.filter (fun i => x.1 (i+x.2) = i)).card
  ∀ n k : ℕ, ((F n k).filter (fun x => h n x = 0)).card ≤
    (univ.filter (fun p : Equiv.Perm (Fin (n+1)) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card

def H2 : Prop :=
  ∀ (α : Type) (s : Finset α) (f : α → ℕ) (l : ℕ),
    (∑ i ∈ range (2*l+2), (-1:ℤ)^i * (∑ x ∈ s, ((f x).choose i:ℤ))) ≤
      ((s.filter (fun x => f x = 0)).card:ℤ)

def H3 : Prop :=
  let F (n k : ℕ) := univ.filter (fun x : Equiv.Perm (Fin (n+1)) × Fin (n+1) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => x.1 i) = id} k ∧ x.2 ≠ 0 ∧ x.1 x.2 = x.2)
  let h (n : ℕ) (x : Equiv.Perm (Fin (n+1)) × Fin (n+1)) :=
    (univ.filter (fun i => x.1 (i+x.2) = i)).card
  let M (n k l : ℕ) := ∑ i ∈ range (2*l+2), (-1:ℤ)^i *
    (∑ x ∈ F n k, ((h n x).choose i:ℤ))
  ∀ k : ℕ, 4 ≤ k → ∃ l ≤ k, (count (5*k+4) k:ℤ) ≤
    ((5*k+4:ℕ):ℤ) * M (5*k+2) k l + M (5*k+3) k l

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a345453_R1_H1_R1_H1_R1.H3 := by
  intro place trunc estimate k hk
  obtain ⟨l,_,bound⟩ := estimate k hk
  let F (n k : ℕ) := univ.filter (fun x : Equiv.Perm (Fin (n+1)) × Fin (n+1) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => x.1 i) = id} k ∧ x.2 ≠ 0 ∧ x.1 x.2 = x.2)
  let h (n : ℕ) (x : Equiv.Perm (Fin (n+1)) × Fin (n+1)) :=
    (univ.filter (fun i => x.1 (i+x.2) = i)).card
  let M (n : ℕ) := ∑ i ∈ range (2*l+2), (-1:ℤ)^i *
    (∑ x ∈ F n k, ((h n x).choose i:ℤ))
  let D (j : ℕ) := (univ.filter (fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} (k+1) ∧ ∀ i, p i ≠ i)).card
  have low (n : ℕ) : M n ≤ (D (n+1):ℤ) :=
    (trunc _ (F n k) (h n) l).trans (Int.ofNat_le.mpr (place n k))
  let r := 5*k+3
  have both : (r+1)*D r + D (r+1) ≤ count (r+1) (k+1) := by
    have sub : ({r,r+1} : Finset ℕ) ⊆ range (r+1+1) := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rw [mem_range]
      omega
    have hh : (∑ j ∈ ({r,r+1} : Finset ℕ), (r+1).choose j * D j) ≤ count (r+1) (k+1) :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
        (support_bound (r+1) (k+1))
    simpa only [sum_insert (by simp : r ∉ ({r+1} : Finset ℕ)),sum_singleton,
      Nat.choose_self,Nat.choose_succ_self_right,one_mul] using hh
  apply Int.ofNat_le.mp
  refine le_trans bound (le_trans ?_ (Int.ofNat_le.mpr both))
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (low (5*k+2)) (Int.natCast_nonneg _)) (low r)

end OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H3_R1

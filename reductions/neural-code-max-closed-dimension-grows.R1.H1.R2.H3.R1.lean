import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R2

-- Credit: @leviathofnoesia
/-!
Jeffs, arXiv:2111.01010, Conjecture 6.2, closed case.
This refines PythonProgrammer77's missing-intersection step.

The first bound treats a single absent face of the nerve. The second
counts witnesses across all ranks. For a nonmaximal word the alternating
sum above it can force it after the maximal words survive. For a maximum
the only possible charge is an absent deletion private to that maximum
above every choice of absent face. This allows many more faces than
the lower-face count in the parent. The third step keeps the five-letter
boundary and the instances escaping both improvements.
-/

namespace OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H3_R1
open OMA.S_neural_code_max_closed_dimension_grows
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C → Finset.univ ∉ C →
    ∀ s : Finset (Fin n), s ∉ C → (∀ a ∈ C, ∀ t ⊆ a, t ∉ C → t = s) →
    ∀ d : ℕ, RealizableIn C d → ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C → Finset.univ ∉ C →
    ∀ r : ℕ, 1 ≤ r → Nat.card
      {a : Finset (Fin n) // a ∈ C ∧
        (((∃ u ⊆ a, u ∉ C) ∧
          (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
            a ⊆ t ∧ ∃ b ∈ C, t ⊆ b), (-1 : ℤ)^t.card) = 0) ∨
        ((Maximal (· ∈ C) a ∧ ∃ u ⊆ a, u ∉ C) ∧
          ∀ u ⊆ a, u ∉ C → ∃ i ∈ a, i ∉ u ∧
            (∀ b, Maximal (· ∈ C) b → a.erase i ⊆ b → b = a) ∧ a.erase i ∉ C))} ≤ r+1 →
    ∀ d : ℕ, RealizableIn C d → RealizableIn C (r+(n-1))

def H3 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ C : Set (Finset (Fin n)), ∅ ∈ C → Finset.univ ∉ C →
    (∃ s : Finset (Fin n), 1 ≤ s.card ∧ s.card + 4 ≤ n ∧ s ∉ C ∧
      (∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M) ∧
      (∀ M, Maximal (· ∈ C) M → s ⊆ M → s.card + 2 ≤ M.card) ∧
      ∀ t : Finset (Fin n), t ⊂ s →
        (∀ i ∉ t, ∃ M, Maximal (· ∈ C) M ∧ t ⊆ M ∧ i ∉ M) → t ∈ C) →
    (6 ≤ n → (n-1).choose ((n-1)/2) - n <
      Nat.card {a // a ∈ C ∧ ∃ b ∈ C, a ∩ b ∉ C}) →
    (6 ≤ n → ∀ k : ℕ, (∀ a ∈ C, a.card ≤ k) →
      (n-1).choose ((n-1)/2) - (n-1) <
        Nat.card {t : Finset (Fin n) // t.card < k ∧ (∃ a ∈ C, t ⊆ a) ∧
          ∃ s, s ⊆ t ∧ s ∉ C}) →
    (6 ≤ n → ∃ a ∈ C, ∃ t ⊆ a, t ∉ C ∧ ∃ b ∈ C, ∃ u ⊆ b, u ∉ C ∧ t ≠ u) →
    (6 ≤ n → (n-1).choose ((n-1)/2) - (n-1) < Nat.card
      {a : Finset (Fin n) // a ∈ C ∧
        (((∃ u ⊆ a, u ∉ C) ∧
          (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
            a ⊆ t ∧ ∃ b ∈ C, t ⊆ b), (-1 : ℤ)^t.card) = 0) ∨
        ((Maximal (· ∈ C) a ∧ ∃ u ⊆ a, u ∉ C) ∧
          ∀ u ⊆ a, u ∉ C → ∃ i ∈ a, i ∉ u ∧
            (∀ b, Maximal (· ∈ C) b → a.erase i ⊆ b → b = a) ∧ a.erase i ∉ C))}) →
    ∀ d : ℕ, RealizableIn C d → ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k

theorem main : H1 → H2 → H3 → OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2.H3 := by
  intro one sample rest n hn C he nf witness many ranks d real
  by_contra! bad
  have holes : 6 ≤ n → ∃ a ∈ C, ∃ t ⊆ a, t ∉ C ∧ ∃ b ∈ C, ∃ u ⊆ b, u ∉ C ∧ t ≠ u := by
    intro six
    obtain ⟨s,_,size,miss,exts,_⟩ := witness
    have proper : s ≠ Finset.univ := by
      intro e
      rw [e,Finset.card_univ,Fintype.card_fin] at size
      omega
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => proper (Finset.eq_univ_of_forall h))
    obtain ⟨a,ha,sa,_⟩ := exts i hi
    refine ⟨a,ha.1,s,sa,miss,?_⟩
    by_contra! none
    obtain ⟨k,lt,hk⟩ := one n six C he nf s miss
      (fun b hb t tb no => (none b hb t tb no).symm) d real
    exact bad k lt hk
  suffices almost : (6 ≤ n → (n-1).choose ((n-1)/2) - (n-1) < Nat.card
      {a : Finset (Fin n) // a ∈ C ∧
        (((∃ u ⊆ a, u ∉ C) ∧
          (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
            a ⊆ t ∧ ∃ b ∈ C, t ⊆ b), (-1 : ℤ)^t.card) = 0) ∨
        ((Maximal (· ∈ C) a ∧ ∃ u ⊆ a, u ∉ C) ∧
          ∀ u ⊆ a, u ∉ C → ∃ i ∈ a, i ∉ u ∧
            (∀ b, Maximal (· ∈ C) b → a.erase i ⊆ b → b = a) ∧ a.erase i ∉ C))}) by
    obtain ⟨k,lt,hk⟩ := rest n hn C he nf witness many ranks holes almost d real
    exact bad k lt hk
  intro six
  have big : n+1 ≤ (n-1).choose ((n-1)/2) := by
    apply le_trans _ (Nat.choose_le_middle 2 _)
    rw [Nat.choose_two_right]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le six
    rw [show 6+m-1 = 5+m by omega,show 5+m-1 = 4+m by omega]
    have : 2 * (6+m+1) ≤ (5+m)*(4+m) := by nlinarith
    omega
  by_contra! few
  let r := (n-1).choose ((n-1)/2) - n
  apply bad (r+(n-1)) (by unfold r; omega)
  exact sample n six C he nf r (by unfold r; omega)
    (few.trans (by unfold r; omega)) d real

end OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R2_H3_R1

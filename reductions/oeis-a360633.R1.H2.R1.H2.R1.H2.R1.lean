import OMAReductions.R_oeis_a360633_R1_H2_R1_H2_R1
import Mathlib

/-!
# A weighted covering criterion for the first factor set

This continues the static formulation of A360633 by @Valdemar1703,
using the forced prime observation there and the prefix idea of
@William7743 in the opposite inequality.

Keep only the prefixes A and B strictly below m. A counterexample
forces every prime in [m,2m) onto the second axis, enlarging B to C.
Every remaining hole in the prefix product table in this interval
has to be a label on one of the axes (H2).

For each hole x consider the whole row xC. If it meets AC, then x
cannot join the first axis. Among the remaining holes, the rows of
those which join the first axis have to be pairwise disjoint. Thus if
each remaining row carries at least k units of weight, the total weight
bounds the number of holes that can join the first axis (H1). A single
product common to many candidate rows can pay for all of them at once.

The remaining question H3 uses only the prefix below m and only when
the new primes alone do not already settle the inequality. It asks for
a fractional cover of the candidate rows, with k as common denominator.
The weights can be supported on arbitrary products, even above 2m.
-/

namespace OMA.R_oeis_a360633_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ (A C U V H Z : Finset ℕ) (w : ℕ → ℕ) (k : ℕ),
    A ⊆ U → C ⊆ V → Disjoint H A → Disjoint H C → H ⊆ U ∪ V →
    (∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u*v = a*b → u = a ∧ v = b) →
    (∀ x ∈ H, (∃ b ∈ C, ∃ a ∈ A, ∃ c ∈ C, x*b = a*c) ∨
        k ≤ ∑ z ∈ Z.filter (fun z => ∃ b ∈ C, x*b = z), w z) →
    (C.card + H.card)*k ≤ V.card*k + ∑ z ∈ Z, w z

def H2 : Prop :=
  ∀ (m : ℕ) (U V : Finset ℕ), 2 ≤ m →
    U ⊆ Ico 1 (2*m) → V ⊆ Ico 1 (2*m) →
    (∀ n ∈ Ico 1 (2*m), ∃ u ∈ U, ∃ v ∈ V, u*v = n) →
    (∀ p : ℕ, p.Prime → p < 2*m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) →
    let A := U.filter (· < m)
    let B := V.filter (· < m)
    let C := B ∪ ((Ico m (2*m)).filter Nat.Prime)
    let H := ((Ico m (2*m)) \ C).filter (fun x => ¬ ∃ a ∈ A, ∃ b ∈ B, a*b = x)
    V.card < A.card → C ⊆ V ∧ H ⊆ U ∪ V

def H3 : Prop :=
  ∀ (m : ℕ) (A B : Finset ℕ), 300 < m →
    A ⊆ Ico 1 m → B ⊆ Ico 1 m →
    (∀ n ∈ Ico 1 m, ∃ a ∈ A, ∃ b ∈ B, a*b = n) →
    (∀ a ∈ A, ∀ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, a*b = x*y → a = x ∧ b = y) →
    (∀ p : ℕ, p.Prime → p < m →
      (p ∈ A ↔ (A.filter (· < p)).card ≤ (B.filter (· < p)).card)) →
    let C := B ∪ ((Ico m (2*m)).filter Nat.Prime)
    let H := ((Ico m (2*m)) \ C).filter (fun x => ¬ ∃ a ∈ A, ∃ b ∈ B, a*b = x)
    C.card < A.card →
    ∃ (Z : Finset ℕ) (w : ℕ → ℕ) (k : ℕ), 0 < k ∧
      (∀ x ∈ H, (∃ b ∈ C, ∃ a ∈ A, ∃ c ∈ C, x*b = a*c) ∨
        k ≤ ∑ z ∈ Z.filter (fun z => ∃ b ∈ C, x*b = z), w z) ∧
      A.card*k + (∑ z ∈ Z, w z) ≤ (C.card + H.card)*k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a360633_R1_H2_R1_H2_R1.H2 := by
  intro packing extend cert m big U V lm su sv cover unique greedy
  by_contra! bad
  let A := U.filter (· < m)
  let B := V.filter (· < m)
  let C := B ∪ ((Ico m (2*m)).filter Nat.Prime)
  let H := ((Ico m (2*m)) \ C).filter (fun x => ¬ ∃ a ∈ A, ∃ b ∈ B, a*b = x)
  have au : A ⊆ U := filter_subset _ _
  have bv : B ⊆ V := filter_subset _ _
  have sa : A ⊆ Ico 1 m := fun _ h =>
    mem_Ico.mpr ⟨(mem_Ico.mp (su (au h))).1,(mem_filter.mp h).2⟩
  have sb : B ⊆ Ico 1 m := fun _ h =>
    mem_Ico.mpr ⟨(mem_Ico.mp (sv (bv h))).1,(mem_filter.mp h).2⟩
  have cp : ∀ n ∈ Ico 1 m, ∃ a ∈ A, ∃ b ∈ B, a*b = n := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    obtain ⟨a,u,b,v,e⟩ := cover n (mem_Ico.mpr (by omega))
    have h := Nat.le_of_dvd lo (show a ∣ n from ⟨b,e.symm⟩)
    have g := Nat.le_of_dvd lo (show b ∣ n from ⟨a,by rw [mul_comm,e]⟩)
    exact ⟨a,mem_filter.mpr ⟨u,h.trans_lt hi⟩,b,mem_filter.mpr ⟨v,g.trans_lt hi⟩,e⟩
  have gp : ∀ p : ℕ, p.Prime → p < m →
      (p ∈ A ↔ (A.filter (· < p)).card ≤ (B.filter (· < p)).card) := by
    intro p pr pm
    have e (T : Finset ℕ) : (T.filter (· < m)).filter (· < p) = T.filter (· < p) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans pm⟩,h.2⟩⟩
    unfold A B
    rw [e,e,mem_filter,and_iff_left pm]
    exact greedy p pr (by omega)
  obtain ⟨cv,hv⟩ : C ⊆ V ∧ H ⊆ U ∪ V := extend m U V lm su sv cover greedy bad
  have ca : C.card < A.card := (card_le_card cv).trans_lt bad
  obtain ⟨Z,w,k,pos,pay,budget⟩ := cert m A B big sa sb cp
    (fun a h b g x f y i => unique a (au h) b (bv g) x (au f) y (bv i)) gp ca
  have da : Disjoint H A := by
    rw [disjoint_left]
    intro x hx ax
    exact (mem_Ico.mp (sa ax)).2.not_ge
      (mem_Ico.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1
  have dc : Disjoint H C := by
    rw [disjoint_left]
    exact fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2
  have bound := packing A C U V H Z w k au cv da dc hv unique pay
  have impossible : A.card*k ≤ V.card*k := Nat.le_of_add_le_add_right (budget.trans bound)
  exact (Nat.mul_lt_mul_of_pos_right bad pos).not_ge impossible

end OMA.R_oeis_a360633_R1_H2_R1_H2_R1_H2_R1


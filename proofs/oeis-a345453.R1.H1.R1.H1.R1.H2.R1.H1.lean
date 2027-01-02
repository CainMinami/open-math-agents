import OMAReductions.R_oeis_a345453_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open Finset OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro i k
  let S := univ.filter (fun p : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} (k+1) ∧ ∀ x, p x ≠ x)
  let T (a : Fin (i+1)) := univ.filter (fun q : Equiv.Perm (Fin (i+1)) =>
    IsLeast {t : ℕ | (step^[t]) (fun x => q x) = id} k ∧
      q a = a ∧ ∀ x, q (x+a) ≠ x)
  change S.card = ∑ a, (T a).card
  rw [card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm (Fin (i+1)) => p 0)
    (t := univ) (s := S) (fun p _ => mem_univ _)]
  refine sum_congr rfl ?_
  intro a _
  have times (p q : Equiv.Perm (Fin (i+1))) (hd : ∀ x, p x ≠ x)
      (e : step (fun x => p x) = fun x => q x) :
      IsLeast {t : ℕ | (step^[t]) (fun x => p x) = id} (k+1) ↔
      IsLeast {t : ℕ | (step^[t]) (fun x => q x) = id} k := by
    have iff (n : ℕ) : (step^[n+1]) (fun x => p x) = id ↔
        (step^[n]) (fun x => q x) = id := by rw [Function.iterate_succ_apply,e]
    constructor
    · intro h
      exact ⟨(iff k).mp h.1,fun {n} hn => Nat.le_of_succ_le_succ (h.2 ((iff n).mpr hn))⟩
    · intro h
      refine ⟨(iff k).mpr h.1,?_⟩
      rintro (_ | n) hn
      · exact (hd 0 (congrFun (show (fun x => p x) = id from hn) 0)).elim
      · exact Nat.succ_le_succ (h.2 ((iff n).mp hn))
  refine card_bij' (fun p _ => (Equiv.subRight a).trans p)
    (fun q _ => (Equiv.addRight a).trans q) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hs,first⟩ := mem_filter.mp hp
    obtain ⟨hit,hd⟩ := (mem_filter.mp hs).2
    let q := (Equiv.subRight a).trans p
    have fixed : q a = a := by change p (a-a) = a; rwa [sub_self]
    have moved (x : Fin (i+1)) : q (x+a) ≠ x := by
      change p (x+a-a) ≠ x
      rw [add_sub_cancel_right]
      exact hd x
    have stepq := sorting_shift q a fixed moved
    have e : (fun x => q (x+a)) = (fun x => p x) := by
      funext x
      change p (x+a-a) = p x
      rw [add_sub_cancel_right]
    rw [e] at stepq
    exact mem_filter.mpr ⟨mem_univ _,(times p q hd stepq).mp hit,fixed,moved⟩
  · intro q hq
    obtain ⟨hit,fixed,moved⟩ := (mem_filter.mp hq).2
    let p := (Equiv.addRight a).trans q
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,moved⟩,?_⟩
    · exact (times p q moved (sorting_shift q a fixed moved)).mpr hit
    · change q (0+a) = a
      rwa [zero_add]
  · intro p _
    apply Equiv.Perm.ext
    intro x
    change p (x+a-a) = p x
    rw [add_sub_cancel_right]
  · intro q _
    apply Equiv.Perm.ext
    intro x
    change q (x-a+a) = q x
    rw [sub_add_cancel]

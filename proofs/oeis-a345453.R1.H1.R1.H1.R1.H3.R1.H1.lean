import OMAReductions.R_oeis_a345453_R1_H1_R1_H1_R1_H3_R1
import Mathlib

open Finset OMA.S_oeis_a345453 OMA.R_oeis_a345453_R1_H1_R1
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a345453_R1_H1_R1_H1_R1_H3_R1.H1 := by
  classical
  intro n k
  let g (x : Equiv.Perm (Fin (n+1)) × Fin (n+1)) :=
    (Equiv.addRight x.2).trans x.1
  apply card_le_card_of_injOn g
  · rintro ⟨q,a⟩ hx
    obtain ⟨base,none⟩ := mem_filter.mp hx
    obtain ⟨hit,_,fixed⟩ := (mem_filter.mp base).2
    have hd (i : Fin (n+1)) : q (i+a) ≠ i := by
      intro eq
      have empty := card_eq_zero.mp none
      exact (filter_eq_empty_iff.mp empty) (mem_univ i) eq
    have stepq := sorting_shift q a fixed hd
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,hd⟩
    change IsLeast {t : ℕ | (step^[t]) (fun i => q (i+a)) = id} (k+1)
    have e (t : ℕ) : (step^[t+1]) (fun i => q (i+a)) = (step^[t]) (fun i => q i) := by
      rw [Function.iterate_succ_apply,stepq]
    refine ⟨(e k).trans hit.1,?_⟩
    rintro (_ | t) ht
    · exact (hd 0 (congrFun (show (fun i => q (i+a)) = id from ht) 0)).elim
    · exact Nat.succ_le_succ (hit.2 ((e t).symm.trans ht))
  · rintro ⟨q,a⟩ hx ⟨r,b⟩ hy eq
    have fa : q a = a := (mem_filter.mp (mem_filter.mp hx).1).2.2.2
    have fb : r b = b := (mem_filter.mp (mem_filter.mp hy).1).2.2.2
    have atx (i : Fin (n+1)) : q (i+a) = r (i+b) :=
      congrArg (fun f : Equiv.Perm (Fin (n+1)) => f i) eq
    have ab := atx 0
    rw [zero_add,zero_add,fa,fb] at ab
    subst b
    have qr : q = r := by
      apply Equiv.Perm.ext
      intro i
      simpa only [sub_add_cancel] using atx (i-a)
    rw [qr]

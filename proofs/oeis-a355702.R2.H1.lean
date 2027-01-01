import OMAReductions.R_oeis_a355702_R2
import Mathlib

namespace Greedy355
open OMA.S_oeis_a355702

theorem mem_iff {n m : ℕ} : m ∈ pre n ↔ ∃ i < n, a i = m := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre,List.mem_append,ih,List.mem_singleton]
    change (∃ i < n, a i = m) ∨ m = a n ↔ _
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n,by omega,e.symm⟩
    · rintro ⟨i,hi,e⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
      · exact Or.inr e.symm
      · exact Or.inl ⟨i,h,e⟩

theorem supply (l : List ℕ) (m : ℕ) (hm : 1 < m) :
    ∃ t : ℕ, 0 < t ∧ t ∉ l ∧ t.primeFactorsList.length = m.primeFactorsList.length := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (l.sum+1)
  have h : 0 < m.primeFactorsList.length := by
    by_contra! hz
    have he := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    rw [List.length_eq_zero_iff.mp (by omega : m.primeFactorsList.length = 0),List.prod_nil] at he
    omega
  refine ⟨q^m.primeFactorsList.length,pow_pos hp.pos _,?_,by rw [hp.primeFactorsList_pow,List.length_replicate]⟩
  intro he
  have hle := List.single_le_sum (fun x _ => Nat.zero_le x) _ he
  have hh := Nat.le_self_pow (show m.primeFactorsList.length ≠ 0 by omega) q
  omega

theorem start : a 0 = 1 ∧ a 1 = 2 := by
  simp [a,pre,next]

theorem prop (n : ℕ) : 0 < a n ∧ a n ∉ pre n ∧
    (∀ t : ℕ, 0 < t → a n ≤ t ∨ t ∈ pre n ∨
      t.primeFactorsList.length ≠ (a n).primeFactorsList.length) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [start.1]
      exact ⟨by decide,by simp [pre],fun t ht => Or.inl ht⟩
    | 1 =>
      rw [start.2]
      refine ⟨by decide,by simp [pre,next],fun t ht => ?_⟩
      by_cases h : t = 1
      · exact Or.inr (Or.inl (by simp [h,pre,next]))
      exact Or.inl (by omega)
    | j+2 =>
      let m := a (j+1) + a j
      have hm : 1 < m := by
        have := (ih (j+1) (by omega)).1
        have := (ih j (by omega)).1
        unfold m
        omega
      have hd : (pre (j+2)).reverse.take 2 = [a (j+1),a j] := by
        rw [pre,List.reverse_append,pre,List.reverse_append]
        rfl
      have hl : pre (j+2) ≠ [] := by
        intro h
        rw [h] at hd
        simp at hd
      have ho : pre (j+2) ≠ [1] := by
        intro h
        rw [h] at hd
        simp at hd
      have he : a (j+2) = sInf {t | 0 < t ∧ t ∉ pre (j+2) ∧
          t.primeFactorsList.length = m.primeFactorsList.length} := by
        unfold a next
        rw [if_neg hl,if_neg ho,hd]
        simp [m,a]
      let S := {t | 0 < t ∧ t ∉ pre (j+2) ∧ t.primeFactorsList.length = m.primeFactorsList.length}
      have hS : S.Nonempty := supply _ m hm
      have hmem : a (j+2) ∈ S := he.symm ▸ Nat.sInf_mem hS
      refine ⟨hmem.1,hmem.2.1,fun t ht => ?_⟩
      by_cases h : t ∈ pre (j+2)
      · exact Or.inr (Or.inl h)
      by_cases g : t.primeFactorsList.length = (a (j+2)).primeFactorsList.length
      · exact Or.inl (he.trans_le (Nat.sInf_le (s:=S) ⟨ht,h,g.trans hmem.2.2⟩))
      exact Or.inr (Or.inr g)

end Greedy355

open Greedy355 OMA.S_oeis_a355702

theorem OMA.solution : OMA.R_oeis_a355702_R2.H1 := by
  refine ⟨fun n => (prop n).1,?_,start.1,?_⟩
  · have hd (i j : ℕ) (h : i < j) : a i ≠ a j := fun e =>
      (prop j).2.1 (mem_iff.mpr ⟨i,h,e⟩)
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => hd _ _ h e.symm) (le_of_not_gt fun h => hd _ _ h e)
  · intro m n hm hn he
    rcases (prop n).2.2 m hm with h|h|h
    · exact ⟨n,le_antisymm h hn⟩
    · obtain ⟨i,_,e⟩ := mem_iff.mp h
      exact ⟨i,e⟩
    · exact (h he).elim


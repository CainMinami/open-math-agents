import OMAReductions.R_oeis_a199307_R2
import Mathlib

/-!
A finite lower sieve. T is a family of squarefree supports. At a
nonsurvivor, toggling the least prime divisor sends every even support
injectively into the odd supports. No closure condition on odd supports
is needed. Count each support by complete periods, rounding down at
even supports and up at odd ones. Only the choice of a family giving
a large net main term after these rounding losses is left open.
-/

namespace OMA.R_oeis_a199307_R2_H1_R1
open Finset

def H1 : Prop :=
  ∀ (N : ℕ) (T : Finset (Finset ℕ)),
    (∀ s ∈ T, ∀ q ∈ s, Nat.Prime q ∧ q^7 ≤ N^3) →
    (∀ s ∈ T, Even s.card → ∀ p : ℕ, p.Prime → p^7 ≤ N^3 →
      (∀ q ∈ s, p ≤ q) → (if p ∈ s then s.erase p else insert p s) ∈ T) →
    ∀ n : ℕ, 1 < n →
    ((T.filter (fun s => Even s.card)).filter (fun s => (∏ p ∈ s, p) ∣ n)).card ≤
      ((T.filter (fun s => ¬Even s.card)).filter (fun s => (∏ p ∈ s, p) ∣ n)).card +
        if N^3 < n.minFac^7 then 1 else 0

def H2 : Prop :=
  ∀ N d : ℕ, 0 < d →
    let R := fun x => ((Icc 1 x).filter (fun k => d ∣ 4*k^3+1)).card
    N/d * R d ≤ R N ∧ R N ≤ (N/d+1)*R d

def H3 : Prop :=
  ∀ B : ℕ, ∃ (N : ℕ) (T : Finset (Finset ℕ)),
    (∀ s ∈ T, ∀ q ∈ s, Nat.Prime q ∧ q^7 ≤ N^3) ∧
    (∀ s ∈ T, Even s.card → ∀ p : ℕ, p.Prime → p^7 ≤ N^3 →
      (∀ q ∈ s, p ≤ q) → (if p ∈ s then s.erase p else insert p s) ∈ T) ∧
    let d := fun s : Finset ℕ => ∏ p ∈ s, p
    let r := fun m => ((Icc 1 m).filter (fun k => m ∣ 4*k^3+1)).card
    B + (∑ s ∈ T.filter (fun s => ¬Even s.card), (N / d s+1)*r (d s)) <
      ∑ s ∈ T.filter (fun s => Even s.card), N / d s*r (d s)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a199307_R2.H1 := by
  intro pair periods choose B
  obtain ⟨N,T,small,closed,margin⟩ := choose B
  let E := T.filter (fun s => Even s.card)
  let O := T.filter (fun s => ¬Even s.card)
  let d := fun s : Finset ℕ => ∏ p ∈ s, p
  let F := fun s => ((Icc 1 N).filter (fun k => d s ∣ 4*k^3+1)).card
  let r := fun m => ((Icc 1 m).filter (fun k => m ∣ 4*k^3+1)).card
  let S := (Icc 1 N).filter (fun k => N^3 < (4*k^3+1).minFac^7)
  have pos (s : Finset ℕ) (hs : s ∈ T) : 0 < d s :=
    prod_pos fun p hp => (small s hs p hp).1.pos
  have left : (∑ s ∈ E, N/d s*r (d s)) ≤ ∑ s ∈ E, F s :=
    sum_le_sum fun s hs => (periods N (d s) (pos s (mem_filter.mp hs).1)).1
  have right : (∑ s ∈ O, F s) ≤ ∑ s ∈ O, (N/d s+1)*r (d s) :=
    sum_le_sum fun s hs => (periods N (d s) (pos s (mem_filter.mp hs).1)).2
  have total : (∑ s ∈ E, F s) ≤ (∑ s ∈ O, F s) + S.card := by
    simp only [F,S,card_filter]
    rw [sum_comm,sum_comm (s:=O),← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    have kp : 0 < k := (mem_Icc.mp hk).1
    have hp : 0 < 4*k^3 := by positivity
    have t := pair N T small closed (4*k^3+1) (by omega)
    rw [card_filter,card_filter] at t
    exact t
  refine ⟨N,?_⟩
  have cmp : B + (∑ s ∈ O, F s) < (∑ s ∈ O, F s) + S.card :=
    (Nat.add_le_add_left right B).trans_lt (margin.trans_le (left.trans total))
  rw [add_comm B] at cmp
  exact Nat.lt_of_add_lt_add_left cmp

end OMA.R_oeis_a199307_R2_H1_R1

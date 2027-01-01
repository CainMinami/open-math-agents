import OMAReductions.R_oeis_a249949_R1_H1_R1_H2_R1
import Mathlib

/-!
# Odd run indices in the Kolakoski word

A single one comes from a run with odd index and length one.
Starting from either position of a double one, follow the map to
the first position of the indexed run. If the first 300 indices
are odd, this one chain supplies witnesses for every requested depth.
-/

namespace OMA.R_oeis_a249949_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a249949

def H1 : Prop :=
  let jump (j : ℕ) := (kState (j-3)).1.length + 1
  ∀ j, 3 ≤ j → Odd j → kol j = 1 →
    j < jump j ∧ parent (jump j) = j ∧ IsSingle (jump j)

def H2 : Prop :=
  ∀ q k : ℕ, 1 ≤ k → IsDouble (parent^[k] q) →
    (∀ d < k, IsSingle (parent^[d] q)) → ∃ n, 1 ≤ n ∧ a n = k

def H3 : Prop :=
  let jump (j : ℕ) := (kState (j-3)).1.length + 1
  ∃ z, 3 ≤ z ∧ IsDouble z ∧ ∀ d < 300, Odd (jump^[d] z)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a249949_R1_H1_R1_H2_R1.H1 := by
  rintro step read ⟨z,l,dbl,odd⟩ k pos le _
  let jump (j : ℕ) := (kState (j-3)).1.length + 1
  have chain (m : ℕ) (hm : m ≤ 300) :
      3 ≤ jump^[m] z ∧ kol (jump^[m] z) = 1 ∧ parent^[m] (jump^[m] z) = z ∧
      ∀ d < m, IsSingle (parent^[d] (jump^[m] z)) := by
    induction m with
    | zero => exact ⟨l,dbl.1,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨lo,one,eq,earlier⟩ := ih (by omega)
      obtain ⟨up,hp,s⟩ := step _ lo (odd m (by omega)) one
      rw [Function.iterate_succ_apply' jump,Function.iterate_succ_apply parent,hp]
      refine ⟨lo.trans up.le,s.2.1,eq,?_⟩
      intro d hd
      cases d with
      | zero => exact s
      | succ d =>
        rw [Function.iterate_succ_apply,hp]
        exact earlier d (by omega)
  obtain ⟨_,_,eq,all⟩ := chain k le
  exact read _ k pos (by rw [eq]; exact dbl) all

end OMA.R_oeis_a249949_R1_H1_R1_H2_R1_H1_R1


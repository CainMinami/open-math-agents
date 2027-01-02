import OMAReductions.R_oeis_a291712_R1_H1_R1_H2_R2
import Mathlib

open OMA.S_oeis_a291712 OMA.R_oeis_a291712_R1

namespace GreedyArrivals

theorem positive (n : ℕ) : 1 ≤ a (n+1) := by
  have he : a (n+1) = sInf {m : ℕ | Ok (tab n) m} := by
    unfold a
    rw [tab_succ]
    simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [tab_length])]
    simp [tab_length]
  rw [he]
  exact (show Ok (tab n) (sInf {m : ℕ | Ok (tab n) m}) from Nat.sInf_mem (ok_exists _)).1

theorem blocked {x n : ℕ} (hx : 1 ≤ x) (h : x < a (n+1+1))
    (free : ∀ i, i < n → (a (i+1),a (i+1+1)) ≠ (a (n+1),x)) :
    ∃ i, i ≤ n ∧ a (i+1) = x ∧ (∀ j, i < j → j ≤ n → a (j+1) ≠ x) ∧
      i % 2 = (n+1) % 2 := by
  by_contra! bad
  apply h.not_ge
  apply greedy hx free
  intro i hi hai hlast
  exact bad i hi hai hlast

theorem forced {x n : ℕ} (hx : 1 ≤ x) (h : x < a (n+1+1))
    (free : ∀ i, i < n → (a (i+1),a (i+1+1)) ≠ (a (n+1),x))
    (missing : ∀ i, (a (i+1),a (i+1+1)) ≠ (a (n+1+1),x)) :
    a (n+1+1+1) < x := by
  obtain ⟨i,hi,hai,hlast,hpar⟩ := blocked hx h free
  have hle : a (n+1+1+1) ≤ x := by
    apply greedy hx (fun j _ => missing j)
    intro j hj haj hjlast
    have hjn : j ≤ n := by
      by_contra! hgt
      have e : j = n+1 := by omega
      rw [e] at haj
      omega
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (hlast j hij hjn haj).elim
    · omega
    · exact (hjlast i hij (by omega) hai).elim
  exact lt_of_le_of_ne hle fun eq => missing (n+1) (Prod.ext rfl eq)

end GreedyArrivals

open GreedyArrivals in
theorem OMA.solution : OMA.R_oeis_a291712_R1_H1_R1_H2_R2.H1 := by
  intro i hi hxy x y miss S hs
  have hx : 1 ≤ x := by
    cases i with
    | zero => omega
    | succ i => exact positive i
  let f := fun n => a (n+1+1+1)
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro j hj k hk heq
    have e : j+1 = k+1 := pair_injective
      (Prod.ext ((hs j hj).1.trans (hs k hk).1.symm) heq)
    exact Nat.succ.inj e
  have sub : S.image f ⊆ Finset.Ico 1 x := by
    intro u hu
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hy,hcase⟩ := hs n hn
    refine Finset.mem_Ico.mpr ⟨positive _, ?_⟩
    rcases hcase with free|hsmall
    · apply forced hx (show x < a (n+1+1) by rw [hy]; exact hxy) free
      rw [hy]
      exact miss
    · exact hsmall
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Nat.card_Ico] at hc
  omega

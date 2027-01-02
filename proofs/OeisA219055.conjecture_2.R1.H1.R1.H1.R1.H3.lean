import OMAReductions.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1
import Mathlib

/-! Local admissibility for every prime modulus. -/

open Finset

private theorem localD (a b : ℕ) (ha : 6 ∣ a) (hb : 6 ∣ b)
    (n : ℕ) (hn : Even n) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, t < p ∧ t ∉ ({0, (p-b%p)%p, n%p, (n+a)%p} : Finset ℕ) := by
  have h2 := hp.two_le
  by_cases hs : p ≤ 4
  · interval_cases p
    · have hn0 := Nat.even_iff.mp hn
      have hb0 : b%2=0 := by omega
      have ha0 : (n+a)%2=0 := by omega
      exact ⟨1,by decide,by rw [hn0,hb0,ha0]; decide⟩
    · by_cases h : n%3 = 1
      · exact ⟨2,by decide,by simp only [mem_insert,mem_singleton]; omega⟩
      · exact ⟨1,by decide,by simp only [mem_insert,mem_singleton]; omega⟩
    · norm_num at hp
  let T := ({0, (p-b%p)%p, n%p, (n+a)%p} : Finset ℕ)
  have ht : T.card ≤ 4 := by
    unfold T
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right _ 1
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right _ 1
    exact (card_insert_le _ _).trans (by simp)
  by_contra! h
  have he : range p ⊆ T := fun t hmem => h t (mem_range.mp hmem)
  have := (card_le_card he).trans ht
  rw [card_range] at this
  omega

theorem OMA.solution : OMA.R_OeisA219055_conjecture_2_R1_H1_R1_H1_R1.H3 := localD

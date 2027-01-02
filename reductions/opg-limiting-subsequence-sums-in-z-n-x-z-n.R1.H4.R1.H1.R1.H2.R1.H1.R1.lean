import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
# Rectangles of subsequence sums

Use the sums on one set of positions as a base. Each added position
translates all sums obtained so far. If no nonempty outside sum is a
difference of two base sums, every translate is disjoint from the base.
Thus a counterexample has collisions across every balanced partition.
-/

open Finset
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1 (mem_subseqSums)
open scoped Classical

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1

/-- The empty sum and at least one further sum per selected position. -/
def H1 : Prop :=
  ∀ (n l : ℕ) (a : Fin l → ZMod n × ZMod n), 0 ∉ subseqSums a →
    ∀ s : Finset (Fin l), s.card + 1 ≤ (s.powerset.image fun I => ∑ i ∈ I, a i).card

/-- Translate a full set of base sums successively along a disjoint block. -/
def H2 : Prop :=
  ∀ (n l : ℕ) (a : Fin l → ZMod n × ZMod n) (s t : Finset (Fin l)), Disjoint s t →
    (∀ p ⊆ s, ∀ q ⊆ s, ∀ r ⊆ t, r.Nonempty →
      (∑ i ∈ p, a i) + (∑ i ∈ r, a i) ≠ ∑ i ∈ q, a i) →
    (t.card + 1) * (s.powerset.image fun I => ∑ i ∈ I, a i).card ≤
      ((s ∪ t).powerset.image fun I => ∑ i ∈ I, a i).card

/-- Remaining sequences have a collision across every balanced cut. -/
def H3 : Prop :=
  ∀ n t : ℕ, 150 < n → n ≤ 300 → ¬ n.Prime → 5 ≤ t → t + 3 ≤ n →
    ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n, 0 ∉ subseqSums a →
    (∀ s : Finset (Fin (n - 1 + t)), t ≤ s.card → s.card < n →
      ∃ p ⊆ s, ∃ q ⊆ s, ∃ r ⊆ sᶜ, r.Nonempty ∧
        (∑ i ∈ p, a i) + (∑ i ∈ r, a i) = ∑ i ∈ q, a i) →
    n * (t + 1) - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → H3 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro base rect residual n t hlo hhi _ hnp ht htn a ha
  by_contra bad
  apply bad
  apply residual n t hlo hhi hnp ht htn a ha
  intro s hl hu
  by_contra! avoid
  have hr := rect n _ a s sᶜ disjoint_compl_right avoid
  rw [Finset.union_compl] at hr
  have sub : (univ.powerset.image fun I => ∑ i ∈ I, a i) ⊆ insert 0 (subseqSums a) := by
    intro x hx
    obtain ⟨I, _, rfl⟩ := mem_image.mp hx
    rcases I.eq_empty_or_nonempty with he | he
    · simp [he]
    exact mem_insert_of_mem ((mem_subseqSums a _).mpr ⟨I, he, rfl⟩)
  have hle := card_le_card sub
  rw [card_insert_of_notMem ha] at hle
  have hc : (sᶜ).card + 1 + s.card = n + t := by
    rw [card_compl, Fintype.card_fin]
    omega
  have h1 : n * (t+1) ≤ ((sᶜ).card+1) * (s.card+1) := by
    have h2 : (sᶜ).card + 1 ≥ t + 1 := by omega
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h2
    have hn : n = t + 1 + x + y := by omega
    rw [hy, hx, hn]
    nlinarith [Nat.zero_le (x*y)]
  have hg := (h1.trans (Nat.mul_le_mul_left _ (base n _ a ha s))).trans (hr.trans hle)
  omega

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H1_R1_H2_R1_H1_R1

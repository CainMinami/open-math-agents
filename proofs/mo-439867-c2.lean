import OMAStatements.S_mo_439867_c2
import Mathlib

namespace MO439867C2
open OMA.S_mo_439867_c2

theorem fin3 (c d c' d' : Fin 3) (h : c ≠ d) (h' : c' ≠ d') :
    c = c' ∨ c = d' ∨ d = c' ∨ d = d' := by omega

theorem finle3 {n : ℕ} (hn : n ≤ 3) (a b a' b' : Fin n) (h : a ≠ b) (h' : a' ≠ b') :
    a = a' ∨ a = b' ∨ b = a' ∨ b = b' := by omega

theorem quad_top {n : ℕ} {s : Finset (V n)} (hs : s ∈ quad n) : ¬ Disjoint s (top n) := by
  obtain ⟨a, b, _, c, d, _, rfl⟩ := hs
  rw [Finset.not_disjoint_iff]
  refine ⟨some (Sum.inl c), by simp, ?_⟩
  simp only [top, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, Sum.inl.injEq]
  omega

theorem quad_quad {n : ℕ} {s t : Finset (V n)} (hs : s ∈ quad n) (ht : t ∈ quad n) :
    ¬ Disjoint s t := by
  obtain ⟨a, b, _, c, d, hcd, rfl⟩ := hs
  obtain ⟨a', b', _, c', d', hcd', rfl⟩ := ht
  rw [Finset.not_disjoint_iff]
  rcases fin3 c d c' d' hcd hcd' with h | h | h | h
  · exact ⟨some (Sum.inl c), by simp, by simp [h]⟩
  · exact ⟨some (Sum.inl c), by simp, by simp [h]⟩
  · exact ⟨some (Sum.inl d), by simp, by simp [h]⟩
  · exact ⟨some (Sum.inl d), by simp, by simp [h]⟩

theorem cone_cone {n : ℕ} {s t : Finset (V n)} (hs : s ∈ cone n) (ht : t ∈ cone n) :
    ¬ Disjoint s t := by
  obtain ⟨a, b, _, rfl⟩ := hs
  obtain ⟨a', b', _, rfl⟩ := ht
  rw [Finset.not_disjoint_iff]
  exact ⟨none, by simp, by simp⟩

theorem quad_cone {n : ℕ} (hn : n ≤ 3) {s t : Finset (V n)} (hs : s ∈ quad n) (ht : t ∈ cone n) :
    ¬ Disjoint s t := by
  obtain ⟨a, b, hab, c, d, _, rfl⟩ := hs
  obtain ⟨a', b', hab', rfl⟩ := ht
  rw [Finset.not_disjoint_iff]
  rcases finle3 hn a b a' b' hab hab' with h | h | h | h
  · exact ⟨some (Sum.inr a), by simp, by simp [h]⟩
  · exact ⟨some (Sum.inr a), by simp, by simp [h]⟩
  · exact ⟨some (Sum.inr b), by simp, by simp [h]⟩
  · exact ⟨some (Sum.inr b), by simp, by simp [h]⟩

end MO439867C2

open OMA.S_mo_439867_c2 MO439867C2 in
theorem OMA.solution : type_of% @OMA.S_mo_439867_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n s hs t ht
    simp only [Set.mem_union, Set.mem_singleton_iff] at hs ht
    rcases hs with hs | rfl <;> rcases ht with ht | rfl
    · exact quad_quad hs ht
    · exact quad_top hs
    · exact fun h => quad_top ht h.symm
    · intro h
      have := Finset.disjoint_self_iff_empty _ |>.mp h
      simp [top] at this
  · intro n
    constructor
    · intro H
      by_contra hn
      push Not at hn
      have hs : ({some (Sum.inr ⟨0, by omega⟩), some (Sum.inr ⟨1, by omega⟩), some (Sum.inl 0),
          some (Sum.inl 1)} : Finset (V n)) ∈ quad n ∪ cone n :=
        Or.inl ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, 0, 1, by decide, rfl⟩
      have ht : ({none, some (Sum.inr ⟨2, by omega⟩), some (Sum.inr ⟨3, by omega⟩)} :
          Finset (V n)) ∈ quad n ∪ cone n :=
        Or.inr ⟨⟨2, by omega⟩, ⟨3, by omega⟩, by simp, rfl⟩
      apply H _ hs _ ht
      rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp [Fin.ext_iff]
    · intro hn s hs t ht
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact quad_quad hs ht
      · exact quad_cone hn hs ht
      · exact fun h => quad_cone hn ht hs h.symm
      · exact cone_cone hs ht
  · intro n hn
    refine ⟨{none, some (Sum.inr ⟨0, by omega⟩), some (Sum.inr ⟨1, by omega⟩)},
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, rfl⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [top]

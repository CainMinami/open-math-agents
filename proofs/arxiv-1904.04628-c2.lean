import OMAStatements.S_arxiv_1904_04628_c2
import Mathlib

namespace Pf190404628
open OMA.S_arxiv_1904_04628_c2

variable {G : Type} [Group G]

def Rel (x y : G) : Prop := x * y ^ 2 * x⁻¹ * y ^ 2 = 1 ∧ y * x ^ 2 * y⁻¹ * x ^ 2 = 1

lemma Rel.swap {x y : G} (h : Rel x y) : Rel y x := ⟨h.2, h.1⟩

lemma Rel.invl {x y : G} (h : Rel x y) : Rel x⁻¹ y := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · calc x⁻¹ * y ^ 2 * x⁻¹⁻¹ * y ^ 2 = x⁻¹ * y ^ 2 * (x * y ^ 2 * x⁻¹ * y ^ 2) * (y ^ 2)⁻¹ * x := by group
      _ = 1 := by rw [h1]; group
  · calc y * x⁻¹ ^ 2 * y⁻¹ * x⁻¹ ^ 2 = x ^ 2 * (y * x ^ 2 * y⁻¹ * x ^ 2)⁻¹ * (x ^ 2)⁻¹ := by group
      _ = 1 := by rw [h2]; group

lemma Rel.invr {x y : G} (h : Rel x y) : Rel x y⁻¹ := h.swap.invl.swap

lemma key {x y : G} (h : Rel x y) : (y * x) ^ 2 * (x * y) ^ 2 = 1 := by
  have h1 := h.2
  have h2 := h.invl.1
  calc (y * x) ^ 2 * (x * y) ^ 2
      = y * x * (y * x ^ 2 * y⁻¹ * x ^ 2) * x⁻¹ * (x⁻¹ * y ^ 2 * x⁻¹⁻¹ * y ^ 2) * y⁻¹ := by simp only [sq, inv_inv]; group
    _ = 1 := by rw [h1, h2]; group

lemma core [LinearOrder G] (hm : ∀ (a : G) {b c : G}, b < c → a * b < a * c) {x y : G}
    (hx : 1 < x) (hy : 1 < y) (h : Rel x y) : False := by
  have pos : ∀ a b : G, 1 < a → 1 < b → 1 < a * b := by
    intro a b ha hb
    have := hm a hb
    rw [mul_one] at this
    exact ha.trans this
  have h1 : 1 < (y * x) ^ 2 := by rw [sq]; exact pos _ _ (pos _ _ hy hx) (pos _ _ hy hx)
  have h2 : 1 < (x * y) ^ 2 := by rw [sq]; exact pos _ _ (pos _ _ hx hy) (pos _ _ hx hy)
  have := pos _ _ h1 h2
  rw [key h] at this
  exact lt_irrefl _ this

lemma sign [LinearOrder G] (hm : ∀ (a : G) {b c : G}, b < c → a * b < a * c) {x : G} (hx : x ≠ 1) :
    1 < x ∨ 1 < x⁻¹ := by
  rcases lt_trichotomy x 1 with h | h | h
  · right
    have := hm x⁻¹ h
    rwa [inv_mul_cancel, mul_one] at this
  · exact absurd h hx
  · exact Or.inl h

theorem notLO (x y : G) (hx : x ≠ 1) (hy : y ≠ 1) (h1 : x * y ^ 2 * x⁻¹ * y ^ 2 = 1)
    (h2 : y * x ^ 2 * y⁻¹ * x ^ 2 = 1) : ¬ IsLeftOrderable G := by
  rintro ⟨o, hm⟩
  letI := o
  have h : Rel x y := ⟨h1, h2⟩
  rcases sign hm hx with ax | ax <;> rcases sign hm hy with ay | ay
  · exact core hm ax ay h
  · exact core hm ax ay h.invr
  · exact core hm ax ay h.invl
  · exact core hm ax ay h.invl.invr

/-- the map onto the Klein four group -/
def f : Fin 2 → Multiplicative (ZMod 2 × ZMod 2) :=
  ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]

lemma hf : ∀ r ∈ hwRels, FreeGroup.lift f r = 1 := by
  intro r hr
  simp only [hwRels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl <;> decide

end Pf190404628

open Pf190404628 OMA.S_arxiv_1904_04628_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628_c2.main := by
  have n0 : (PresentedGroup.of 0 : HW) ≠ 1 := by
    intro h
    have := congrArg (PresentedGroup.toGroup hf) h
    rw [PresentedGroup.toGroup.of, map_one] at this
    exact absurd this (by decide)
  have n1 : (PresentedGroup.of 1 : HW) ≠ 1 := by
    intro h
    have := congrArg (PresentedGroup.toGroup hf) h
    rw [PresentedGroup.toGroup.of, map_one] at this
    exact absurd this (by decide)
  have r : ∀ r ∈ hwRels, PresentedGroup.mk hwRels r = 1 := fun r hr => PresentedGroup.one_of_mem hr
  have r1 := r _ (Set.mem_insert _ _)
  have r2 := r _ (Set.mem_insert_of_mem _ rfl)
  simp only [map_mul, map_pow, map_inv] at r1 r2
  refine ⟨fun G _ x y => notLO x y, n0, n1, notLO _ _ n0 n1 r1 r2⟩

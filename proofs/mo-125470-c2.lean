import OMAStatements.S_mo_125470_c2
import Mathlib.Init

open OMA.S_mo_125470_c2

theorem OMA.solution : type_of% @OMA.S_mo_125470_c2.main := by
  have valid : ∀ (g : Fin 2) (k x y : Four),
      tab g k (op g x y) = tab g k x + tab g k y := by decide +kernel
  have inject : ∀ (g : Fin 2) (k l : Four),
      tab g k 1 = tab g l 1 → tab g k 2 = tab g l 2 → k = l := by decide +kernel
  have basis : ∀ (g : Fin 2) (u v : Four),
      (if g = 0 then v else 0) = u + u → 0 = v + v →
      ∃ k : Four, tab g k 1 = u ∧ tab g k 2 = v := by decide +kernel
  have zero : ∀ z : Four, z = z + z → z = 0 := by decide +kernel
  have twiceOne : ∀ g, op g 1 1 = if g = 0 then 2 else 0 := by decide +kernel
  have twiceTwo : ∀ g, op g 2 2 = 0 := by decide +kernel
  have sum12 : ∀ g, op g 1 2 = 3 := by decide +kernel
  have id0 : ∀ g, op g 0 0 = 0 := by decide +kernel
  refine ⟨⟨1, by decide⟩, by decide +kernel, ?_⟩
  intro g
  refine ⟨valid g, fun k l h => inject g k l (congrFun h 1) (congrFun h 2), ?_⟩
  intro f hf
  have h0 := zero (f 0) (by simpa only [id0] using hf 0 0)
  have hu := hf 1 1
  rw [twiceOne] at hu
  have hv := hf 2 2
  rw [twiceTwo, h0] at hv
  have hb : (if g = 0 then f 2 else 0) = f 1 + f 1 := by
    by_cases h : g = 0
    · rw [if_pos h] at hu ⊢
      exact hu
    · rw [if_neg h, h0] at hu
      rw [if_neg h]
      exact hu
  obtain ⟨k, h1, h2⟩ := basis g (f 1) (f 2) hb hv
  refine ⟨k, ?_⟩
  funext x
  have cases4 : ∀ z : Four, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide +kernel
  rcases cases4 x with rfl | rfl | rfl | rfl
  · rw [h0]
    exact zero _ (by simpa only [id0] using valid g k 0 0)
  · exact h1
  · exact h2
  · rw [← sum12 g, valid, hf 1 2, h1, h2]

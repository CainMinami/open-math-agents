import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Deduce a repeated residue tail from equality of image sizes. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro u d hs hc
  have lift (i j : ℕ) (h : u i ≡ u j [MOD 3^d]) :
      u i ≡ u j [MOD 3^(d+1)] := by
    let V := (range (i+j+1)).image fun k => u k % 3^(d+1)
    let f := fun a : ℕ => a % 3^d
    have he : V.image f = (range (i+j+1)).image (fun k => u k % 3^d) := by
      unfold V f
      rw [image_image]
      simp only [Function.comp_def, Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ d))]
    have hinj : Set.InjOn f (V : Set ℕ) :=
      card_image_iff.mp (by rw [he]; exact (hc (i+j+1)).symm)
    apply hinj (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
      (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
    unfold f
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ d))]
    exact h
  have hm : Set.MapsTo (fun i => u i % 3^d) (range (3^d+1) : Finset ℕ) (range (3^d) : Finset ℕ) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  obtain ⟨i,_,j,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hm
  refine ⟨i,j,hne,?_⟩
  intro t
  induction t with
  | zero => exact he
  | succ t ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, hs, hs]
    have hv := lift _ _ ih
    rw [pow_succ'] at hv
    exact OMA.R_oeis_a087666_R1_H1_R1_H2_R1.g_modEq _ _ _ hv

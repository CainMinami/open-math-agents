import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1
-- Credit: @bnb9001
-- Reused code: the chord-sum argument is adapted from the n_five_le.R1.H3.R1 reduction; the radius
-- colouring comes from n_five_le.R1.H3.R3 (@ivillar #4882, @Genbox #1550).

/-! # A fan four-cycle is a parallelogram

Adjacent triangles of the fan have circles of radius `r` with distinct centres (equal centres would
put four points on a circle), swapped by the point reflection in the midpoint of the shared edge
`a y`, so `a + y` is the sum of the two centres (`link`). Adding the four relations with signs gives
`b₁ + b₃ = b₂ + b₄`. The point reflection `u ↦ b₁ + b₃ - u` then permutes the four-set `Q`, so the
face opposite `u` and the face opposite its image have the same circumradius. This gives the four
ordered pairs. -/

open Finset EuclideanGeometry Erdos827 in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H2_R1_H2_R1.H2 := by
  classical
  intro X gp
  obtain ⟨c, track, -⟩ := Erdos827RefinedGeo.radius_coloring X gp
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ4, a, ha, haQ, r, b₁, b₂, b₃, b₄, e, ⟨o₁, k₁⟩, ⟨o₂, k₂⟩, ⟨o₃, k₃⟩, ⟨o₄, k₄⟩⟩ :=
    mem_filter.mp hQ
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
  have d := (Multiset.toFinset_card_eq_card_iff_nodup (m := {b₁, b₂, b₃, b₄})).1
    (by simpa [e] using Q4)
  have link (w) {x y z o o' : ℝ²} (h : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
      (h' : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) (hY : Q = {w, x, y, z}) :
      a + y = o + o' := by
    have hw : w ∈ Q := by simp [hY]
    have ay : a ≠ y := fun t => haQ (by simp [hY, t])
    have U : insert a (Q.erase w) ⊆ {a, x, y} ∪ {a, y, z} := fun p => by simp [hY]; tauto
    have oo : o ≠ o' := fun t =>
      gp.2 _ (coe_subset.2 (insert_subset ha ((erase_subset w Q).trans QX))) (by simp [haQ, hw, Q4])
        ⟨o, r, fun p hp => (mem_union.1 (U hp)).elim (h p) (t ▸ h' p)⟩
    have swap (v) (hv : dist v o = r) (hv' : dist v o' = r) : o + o' - v = a ∨ o + o' - v = y :=
      eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) oo ay (h a (by simp)) (h y (by simp))
        (by simpa [hv'] using dist_sub_left (o + o') v o') (h' a (by simp)) (h' y (by simp))
        (by simpa [hv] using dist_sub_left (o + o') v o)
    rcases swap a (h a (by simp)) (h' a (by simp)) with k | k
    · rcases swap y (h y (by simp)) (h' y (by simp)) with j | j
      · linear_combination (norm := module) -j
      · linear_combination (norm := module) -(2⁻¹ : ℝ) • (k + j)
    · linear_combination (norm := module) -k
  obtain rfl : b₄ = b₁ + b₃ - b₂ := by
    linear_combination (norm := module) link b₄ k₁ k₂ (by ext; simp [e]; tauto) +
      link b₂ k₃ k₄ (by ext; simp [e]; tauto) - link b₁ k₂ k₃ e -
      link b₃ k₄ k₁ (by ext; simp [e]; tauto)
  have σ : ∀ u ∈ Q, b₁ + b₃ - u ∈ Q ∧ b₁ + b₃ - u ≠ u := by
    simp at d
    simp [e, d, ne_comm]
  refine mem_filter.mpr ⟨hQ4, Q4 ▸ card_le_card_of_injOn
    (fun u => (Q.erase u, Q.erase (b₁ + b₃ - u))) (fun u hu => ?_)
    (fun x hx y hy h => erase_injOn Q hx hy (congrArg Prod.fst h))⟩
  obtain ⟨o, ho⟩ := (track _ ((erase_subset u Q).trans QX) (by rw [card_erase_of_mem hu, Q4]) _).mp rfl
  refine mem_filter.mpr ⟨by simp [erase_subset, card_erase_of_mem (mem_coe.1 hu), (σ u hu).1, Q4],
    fun h => (σ u hu).2 (erase_injOn Q (σ u hu).1 hu h), _, ⟨o, ho⟩, b₁ + b₃ - o, fun y hy => ?_⟩
  obtain ⟨n, hy⟩ := mem_erase.mp hy
  rw [← dist_sub_left (b₁ + b₃), sub_sub_cancel]
  exact ho _ (mem_erase.mpr ⟨fun h => n (by rw [← h, sub_sub_cancel]), (σ y hy).1⟩)

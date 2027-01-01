import OMAStatements.S_arxiv_2604_15288_c2
import Mathlib

namespace W2FD
open OMA.S_arxiv_2604_15288_c2

variable {U X Z Y : Type} [Fintype U] [Fintype X] [Fintype Z] [Fintype Y]

lemma suff (pU : U → ℝ) (pX : U → X → ℝ) (pZ : X → Z → ℝ) (pY : X → Z → U → Y → ℝ)
    (hX1 : ∀ u, ∑ x, pX u x = 1) (hZ1 : ∀ x, ∑ z, pZ x z = 1) (hY1 : ∀ x z u, ∑ y, pY x z u y = 1)
    (hc : ∀ x x' z u y, pY x z u y = pY x' z u y)
    (hpos : ∀ x z y, 0 < obs pU pX pZ pY x z y) (xs : X) (y : Y) :
    doEffect pU pZ pY xs y = frontDoor pU pX pZ pY xs y := by
  set w : X → ℝ := fun x => ∑ u, pU u * pX u x
  have hobs : ∀ x z t, obs pU pX pZ pY x z t = pZ x z * ∑ u, pU u * pX u x * pY xs z u t := by
    intro x z t
    simp only [obs, Finset.mul_sum, hc x xs]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hXZ : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * w x := by
    intro x z
    simp only [obsXZ, hobs, ← Finset.mul_sum, w]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, hY1, mul_one]
  have hXm : ∀ x, obsX pU pX pZ pY x = w x := by
    intro x
    simp only [obsX, hXZ, ← Finset.sum_mul, hZ1, one_mul]
  have hne : ∀ x z, pZ x z ≠ 0 ∧ w x ≠ 0 := by
    intro x z
    have h : obsXZ pU pX pZ pY x z ≠ 0 := by
      have : 0 < obsXZ pU pX pZ pY x z :=
        Finset.sum_pos (fun t _ => hpos x z t) ⟨y, Finset.mem_univ _⟩
      exact this.ne'
    rw [hXZ] at h
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  unfold frontDoor doEffect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e1 : obsXZ pU pX pZ pY xs z / obsX pU pX pZ pY xs = pZ xs z := by
    rw [hXZ, hXm]; field_simp [(hne xs z).2]
  have e2 : ∀ x, obs pU pX pZ pY x z y / obsXZ pU pX pZ pY x z * obsX pU pX pZ pY x
      = ∑ u, pU u * pX u x * pY xs z u y := by
    intro x
    obtain ⟨h3, h4⟩ := hne x z
    rw [hobs, hXZ, hXm]
    field_simp
  simp_rw [e1, e2]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show ∑ x, pU u * pX u x * pY xs z u y = pU u * pY xs z u y * ∑ x, pX u x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hX1]
  ring

end W2FD

open OMA.S_arxiv_2604_15288_c2 W2FD in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288_c2.main := by
  intro U X Z Y _ _ _ _ _ _ _ _ b
  constructor
  · intro hv
    by_contra hb
    have hb' : b = true := by simpa using hb
    classical
    obtain ⟨xs, xo, hxo⟩ := exists_pair_ne X
    obtain ⟨y1⟩ : Nonempty Y := inferInstance
    set k : ℝ := (Fintype.card U : ℝ) with hkdef
    set m : ℝ := (Fintype.card X : ℝ) with hmdef
    set l : ℝ := (Fintype.card Z : ℝ) with hldef
    set n : ℝ := (Fintype.card Y : ℝ) with hndef
    have hk : 0 < k := by simp [k, Fintype.card_pos]
    have hl : 0 < l := by simp [l, Fintype.card_pos]
    have hm : 2 ≤ m := by
      have := Fintype.one_lt_card (α := X); simp only [m]; exact_mod_cast this
    have hn : 2 ≤ n := by
      have := Fintype.one_lt_card (α := Y); simp only [n]; exact_mod_cast this
    let g : X → Y → ℝ := fun x t => if x = xs then (1 / n + if t = y1 then 1 else 0) / 2 else 1 / n
    have hg0 : ∀ x t, 0 < g x t := by
      intro x t; simp only [g]; split_ifs <;> positivity
    have hg1 : ∀ x, ∑ t, g x t = 1 := by
      intro x
      simp only [g]
      split_ifs
      · rw [← Finset.sum_div, Finset.sum_add_distrib]
        simp [Finset.sum_const, Finset.card_univ, n]
        try (field_simp; ring)
      · simp [Finset.sum_const, Finset.card_univ, n]
        try field_simp
    have key := hv (fun _ => 1 / k) (fun _ _ => 1 / m) (fun _ _ => 1 / l) (fun x _ _ t => g x t)
      (fun _ => by positivity) (by simp [Finset.sum_const, Finset.card_univ, k]; try field_simp)
      (fun _ _ => by positivity) (fun _ => by simp [Finset.sum_const, Finset.card_univ, m]; try field_simp [show m ≠ 0 by linarith])
      (fun _ _ => by positivity) (fun _ => by simp [Finset.sum_const, Finset.card_univ, l]; try field_simp)
      (fun _ _ _ t => (hg0 _ t).le) (fun x _ _ => hg1 x) (fun h => absurd (hb' ▸ h) (by simp))
      (fun x z t => by
        unfold obs
        exact Finset.sum_pos (fun _ _ => by have := hg0 x t; positivity) Finset.univ_nonempty)
      xs y1
    have hobs : ∀ x (z : Z) t, obs (fun _ : U => 1 / k) (fun _ _ => 1 / m) (fun _ _ => 1 / l)
        (fun x (_ : Z) (_ : U) t => g x t) x z t = g x t / (m * l) := by
      intro x z t
      simp [obs, Finset.sum_const, Finset.card_univ, k]
      try field_simp
    have hXZ : ∀ x (z : Z), obsXZ (fun _ : U => 1 / k) (fun _ _ => 1 / m) (fun _ _ => 1 / l)
        (fun x (_ : Z) (_ : U) t => g x t) x z = 1 / (m * l) := by
      intro x z
      simp only [obsXZ, hobs, ← Finset.sum_div, hg1]
    have hXm : ∀ x, obsX (fun _ : U => 1 / k) (fun _ _ => 1 / m) (fun _ _ => 1 / l)
        (fun x (_ : Z) (_ : U) t => g x t) (Z := Z) x = 1 / m := by
      intro x
      simp only [obsX, hXZ]
      simp [Finset.sum_const, Finset.card_univ, l]
      try field_simp
    have hm0 : m ≠ 0 := by linarith
    have hn0 : n ≠ 0 := by linarith
    simp only [frontDoor, doEffect, hobs, hXZ, hXm] at key
    have e1 : ∀ x, g x y1 / (m * l) / (1 / (m * l)) * (1 / m) = g x y1 / m := by
      intro x; field_simp
    simp only [e1] at key
    have hsum : ∑ x, g x y1 = g xs y1 + (m - 1) * (1 / n) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xs)]
      congr 1
      rw [Finset.sum_congr rfl (g := fun _ => 1 / n), Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ]
      · simp [m, nsmul_eq_mul]
        rw [Nat.cast_sub Fintype.card_pos]; simp
      · intro x hx
        simp [g, Finset.ne_of_mem_erase hx]
    rw [← Finset.sum_div, hsum] at key
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have gxs : g xs y1 = (1 / n + 1) / 2 := by simp [g]
    rw [gxs] at key
    have hz : (Fintype.card Z : ℝ) = l := rfl
    have hu : (Fintype.card U : ℝ) = k := rfl
    rw [hz, hu] at key
    field_simp at key
    nlinarith
  · rintro rfl pU pX pZ pY _ _ _ hX1 _ hZ1 _ hY1 hc hpos xs y
    exact suff pU pX pZ pY hX1 hZ1 hY1 (hc rfl) hpos xs y

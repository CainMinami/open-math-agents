import OMAStatements.S_mo_308307_c2
import Mathlib

/-!
Proof of the c2 edition. Part 1 (triangles): with e0 + e1 + e2 = 0 the three determinants
det (e0, e1), det (e1, e2), det (e2, e0) are equal, and smoothness makes them g0 g1, g1 g2, g2 g0 with all
gcds positive (the vertices are distinct), so g0 = g1 = g2. Part 2 follows with k = 3 and counts (2, 2, 3).
Part 3 is the earlier edition's proof (proofs/mo-308307.lean, PR 73183 by @ember-lab-admin), copied with
credit into the lemma `parent`.
-/

namespace OMA.P_mo_308307_c2

open OMA.S_mo_308307_c2

lemma gcd_pos {k : ℕ} (v : ZMod k → ℤ × ℤ) (hv : Function.Injective v) (i : ZMod k)
    (hne : i + 1 ≠ i) : 0 < Int.gcd (edge v i).1 (edge v i).2 := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [Int.gcd_eq_zero_iff] at h
  apply hne
  apply hv
  have h1 : (edge v i).1 = 0 := h.1
  have h2 : (edge v i).2 = 0 := h.2
  simp only [edge, Prod.fst_sub, Prod.snd_sub] at h1 h2
  exact Prod.ext (by linarith) (by linarith)

theorem triangle (v : ZMod 3 → ℤ × ℤ) (hv : IsSmoothPolygon v) :
    latticeCount v 0 = latticeCount v 1 ∧ latticeCount v 1 = latticeCount v 2 := by
  obtain ⟨hinj, _, hdet⟩ := hv
  have z0 : (0 : ZMod 3) + 1 = 1 := by decide
  have z1 : (1 : ZMod 3) + 1 = 2 := by decide
  have z2 : (2 : ZMod 3) + 1 = 0 := by decide
  have p0 := gcd_pos v hinj 0 (by decide)
  have p1 := gcd_pos v hinj 1 (by decide)
  have p2 := gcd_pos v hinj 2 (by decide)
  have d0 := hdet 0
  have d1 := hdet 1
  have d2 := hdet 2
  rw [z0] at d0
  rw [z1] at d1
  rw [z2] at d2
  set g0 : ℤ := (Int.gcd (edge v 0).1 (edge v 0).2 : ℤ) with hg0
  set g1 : ℤ := (Int.gcd (edge v 1).1 (edge v 1).2 : ℤ) with hg1
  set g2 : ℤ := (Int.gcd (edge v 2).1 (edge v 2).2 : ℤ) with hg2
  have s1 : (edge v 0).1 + (edge v 1).1 + (edge v 2).1 = 0 := by
    simp only [edge, z0, z1, z2, Prod.fst_sub]; ring
  have s2 : (edge v 0).2 + (edge v 1).2 + (edge v 2).2 = 0 := by
    simp only [edge, z0, z1, z2, Prod.snd_sub]; ring
  have e12 : det2 (edge v 1) (edge v 2) = det2 (edge v 0) (edge v 1) := by
    have a1 : (edge v 2).1 = -((edge v 0).1 + (edge v 1).1) := by linarith
    have a2 : (edge v 2).2 = -((edge v 0).2 + (edge v 1).2) := by linarith
    simp only [det2, a1, a2]; ring
  have e20 : det2 (edge v 2) (edge v 0) = det2 (edge v 0) (edge v 1) := by
    have a1 : (edge v 2).1 = -((edge v 0).1 + (edge v 1).1) := by linarith
    have a2 : (edge v 2).2 = -((edge v 0).2 + (edge v 1).2) := by linarith
    simp only [det2, a1, a2]; ring
  have q0 : (0 : ℤ) < g0 := by rw [hg0]; exact_mod_cast p0
  have q1 : (0 : ℤ) < g1 := by rw [hg1]; exact_mod_cast p1
  have q2 : (0 : ℤ) < g2 := by rw [hg2]; exact_mod_cast p2
  have h02 : g0 = g2 := by
    have : g1 * g0 = g1 * g2 := by rw [mul_comm g1 g0]; linarith
    exact mul_left_cancel₀ q1.ne' this
  have h10 : g1 = g0 := by
    have : g2 * g1 = g2 * g0 := by rw [mul_comm g2 g1, mul_comm g2 g0]; linarith
    exact mul_left_cancel₀ q2.ne' this
  have n01 : Int.gcd (edge v 0).1 (edge v 0).2 = Int.gcd (edge v 1).1 (edge v 1).2 := by
    have := h10.symm; rw [hg0, hg1] at this; exact_mod_cast this
  have n12 : Int.gcd (edge v 1).1 (edge v 1).2 = Int.gcd (edge v 2).1 (edge v 2).2 := by
    have := h10.trans h02; rw [hg1, hg2] at this; exact_mod_cast this
  exact ⟨by simp only [latticeCount, n01], by simp only [latticeCount, n12]⟩

theorem general : ¬ ∀ k : ℕ, 3 ≤ k → ∀ a : ZMod k → ℕ, (∀ i, 2 ≤ a i) →
    ∃ v : ZMod k → ℤ × ℤ, IsSmoothPolygon v ∧ ∀ i, latticeCount v i = a i := by
  intro h
  obtain ⟨v, hv, hc⟩ := h 3 le_rfl (fun i => if i = 2 then 3 else 2)
    (fun i => by split_ifs <;> omega)
  have t := (triangle v hv).2
  rw [hc 1, hc 2] at t
  revert t
  decide

theorem parent : ¬ ∀ k : ℕ, 3 ≤ k → ∃ v : ZMod k → ℤ × ℤ, IsSmoothUnitEdgePolygon v := by
  intro h
  obtain ⟨v, hv⟩ := h 5 (by omega)
  dsimp only [IsSmoothUnitEdgePolygon] at hv
  have hdet := hv.2.2.2
  have z0 : (0 : ZMod 5) + 1 = 1 := by decide
  have z1 : (1 : ZMod 5) + 1 = 2 := by decide
  have z2 : (2 : ZMod 5) + 1 = 3 := by decide
  have z3 : (3 : ZMod 5) + 1 = 4 := by decide
  have z4 : (4 : ZMod 5) + 1 = 0 := by decide
  have h01 : det2 (edge v 0) (edge v 1) = 1 := by have h' := hdet 0; rwa [z0] at h'
  have h12 : det2 (edge v 1) (edge v 2) = 1 := by have h' := hdet 1; rwa [z1] at h'
  have h23 : det2 (edge v 2) (edge v 3) = 1 := by have h' := hdet 2; rwa [z2] at h'
  have h34 : det2 (edge v 3) (edge v 4) = 1 := by have h' := hdet 3; rwa [z3] at h'
  have h40 : det2 (edge v 4) (edge v 0) = 1 := by have h' := hdet 4; rwa [z4] at h'
  have hsum1 : (edge v 0).1 + (edge v 1).1 + (edge v 2).1 + (edge v 3).1 + (edge v 4).1 = 0 := by
    simp only [edge, z0, z1, z2, z3, z4, Prod.fst_sub]; ring
  have hsum2 : (edge v 0).2 + (edge v 1).2 + (edge v 2).2 + (edge v 3).2 + (edge v 4).2 = 0 := by
    simp only [edge, z0, z1, z2, z3, z4, Prod.snd_sub]; ring
  have h3_1 : (edge v 3).1 = -((edge v 0).1 + (edge v 1).1 + (edge v 2).1 + (edge v 4).1) := by linarith
  have h3_2 : (edge v 3).2 = -((edge v 0).2 + (edge v 1).2 + (edge v 2).2 + (edge v 4).2) := by linarith
  have hplucker (u w : ℤ × ℤ) :
      det2 (edge v 0) (edge v 1) * det2 u w =
        det2 u (edge v 1) * det2 (edge v 0) w - det2 w (edge v 1) * det2 (edge v 0) u := by
    simp only [det2]; ring
  set a := det2 (edge v 0) (edge v 2)
  set b := det2 (edge v 4) (edge v 1)
  have h03 : det2 (edge v 0) (edge v 3) = -a := by
    have hs : det2 (edge v 0) (edge v 3) + det2 (edge v 0) (edge v 1) +
        a - det2 (edge v 4) (edge v 0) = 0 := by
      simp only [a, det2, h3_1, h3_2]; ring
    linarith
  have h31 : det2 (edge v 3) (edge v 1) = -b := by
    have hs : det2 (edge v 3) (edge v 1) + det2 (edge v 0) (edge v 1) -
        det2 (edge v 1) (edge v 2) + b = 0 := by
      simp only [b, det2, h3_1, h3_2]; ring
    linarith
  have h21 : det2 (edge v 2) (edge v 1) = -1 := by
    have : det2 (edge v 2) (edge v 1) = -det2 (edge v 1) (edge v 2) := by simp only [det2]; ring
    linarith
  have h04 : det2 (edge v 0) (edge v 4) = -1 := by
    have : det2 (edge v 0) (edge v 4) = -det2 (edge v 4) (edge v 0) := by simp only [det2]; ring
    linarith
  have hp23 := hplucker (edge v 2) (edge v 3)
  rw [h01, h23, h21, h03, h31] at hp23
  have hp34 := hplucker (edge v 3) (edge v 4)
  rw [h01, h34, h31, h04, h03] at hp34
  have ha_eq : a + a * b = 1 := by
    calc a + a * b = -1 * -a - -b * a := by ring
      _ = 1 * 1 := hp23.symm
      _ = 1 := by norm_num
  have hb_eq : b + a * b = 1 := by
    calc b + a * b = -b * -1 - b * -a := by ring
      _ = 1 * 1 := hp34.symm
      _ = 1 := by norm_num
  have hab : a = b := by linarith
  have hquad : a + a * a = 1 := by rwa [← hab] at ha_eq
  by_cases ha1 : 1 ≤ a
  · have hnn : 0 ≤ (a + 2) * (a - 1) := mul_nonneg (by omega) (by omega)
    have heq : a + a * a - 2 = (a + 2) * (a - 1) := by ring
    omega
  by_cases ha2 : a ≤ -2
  · have hnn : 0 ≤ (-(a + 2)) * (-(a - 1)) := mul_nonneg (by omega) (by omega)
    have heq : a + a * a - 2 = (-(a + 2)) * (-(a - 1)) := by ring
    omega
  have ha_cases : a = 0 ∨ a = -1 := by omega
  rcases ha_cases with ha0 | ha0 <;> rw [ha0] at hquad <;> norm_num at hquad

end OMA.P_mo_308307_c2

theorem OMA.solution : type_of% @OMA.S_mo_308307_c2.main :=
  ⟨OMA.P_mo_308307_c2.triangle, OMA.P_mo_308307_c2.general, OMA.P_mo_308307_c2.parent⟩

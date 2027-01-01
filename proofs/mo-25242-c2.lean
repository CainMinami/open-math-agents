import OMAStatements.S_mo_25242_c2
import Mathlib

open OMA.S_mo_25242_c2

namespace W6Mult

lemma uniq (r c : ℝ) (hc : c < 1) (H : ℂ × ℂ → ℂ × ℂ)
    (hL : ∀ z z' w : ℂ, ‖z‖ < r → ‖z'‖ < r → ‖w‖ < r → ‖(H (z, w)).1 - (H (z', w)).1‖ ≤ c * ‖z - z'‖)
    (p q : ℂ × ℂ) (hp : p ∈ zeros (fun p => (p.1, 0) + H p) r)
    (hq : q ∈ zeros (fun p => (p.1, 0) + H p) r) (hpq : p.2 = q.2) : p = q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at hpq; subst hpq
  obtain ⟨hp1, hp2, hp0⟩ := hp
  obtain ⟨hq1, -, hq0⟩ := hq
  have e1 : p1 + (H (p1, p2)).1 = 0 := by simpa using congrArg Prod.fst hp0
  have e2 : q1 + (H (q1, p2)).1 = 0 := by simpa using congrArg Prod.fst hq0
  have hb := hL p1 q1 p2 hp1 hq1 hp2
  have : (H (p1, p2)).1 - (H (q1, p2)).1 = -(p1 - q1) := by linear_combination e1 - e2
  rw [this, norm_neg] at hb
  have h0 : ‖p1 - q1‖ = 0 := by nlinarith [norm_nonneg (p1 - q1)]
  rw [norm_eq_zero, sub_eq_zero] at h0
  rw [h0]

end W6Mult

theorem OMA.solution : type_of% @OMA.S_mo_25242_c2.main := by
  intro r hr c hc H hL
  refine ⟨W6Mult.uniq r c hc H hL, fun m a ha hz => ?_, ?_⟩
  · by_contra hm
    push Not at hm
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, hm⟩
    have mem : ∀ i : Fin m, ((a i, 0) : ℂ × ℂ) ∈ zeros (fun p => (p.1, 0) + H p) r := fun i => by
      rw [hz]; exact Set.mem_iUnion.2 ⟨i, rfl, by simpa using hr⟩
    have := W6Mult.uniq r c hc H hL _ _ (mem i0) (mem i1) rfl
    have h01 : a i0 = a i1 := congrArg Prod.fst this
    have := a.injective h01
    simp [i0, i1, Fin.ext_iff] at this
  · ext ⟨z, w⟩
    simp only [zeros, slice, Set.mem_ofPred_eq, Prod.mk_eq_zero, and_true]
    constructor
    · rintro ⟨-, hw, rfl⟩; exact ⟨rfl, hw⟩
    · rintro ⟨rfl, hw⟩; exact ⟨by simpa using hr, hw, rfl⟩

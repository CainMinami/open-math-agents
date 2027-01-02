import OMAStatements.S_oeis_a385156_c2
import Mathlib

/-!
Complementation preserves uniform adjacency from outside a set and exchanges
the two parts of a split partition. On loopless relations it is involutive.
-/

open OMA.S_oeis_a385156_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a385156_c2.main := by
  intro V G loop symm
  have inv : OMA.S_oeis_a385156_c2.compl (OMA.S_oeis_a385156_c2.compl G) = G := by
    funext x y
    by_cases h : x = y
    · subst y
      simp [OMA.S_oeis_a385156_c2.compl, loop]
    · simp [OMA.S_oeis_a385156_c2.compl, h]
  have prime (R : V → V → Prop) (h : primeGraph R) : primeGraph (OMA.S_oeis_a385156_c2.compl R) := by
    intro S hS hx hu
    apply h S hS hx
    intro w hw u v hu' hv'
    have hwu : w ≠ u := fun e => hw (e.symm ▸ hu')
    have hwv : w ≠ v := fun e => hw (e.symm ▸ hv')
    have e := hu w hw u v hu' hv'
    exact not_iff_not.mp ⟨fun h => (e.mp ⟨hwu, h⟩).2, fun h => (e.mpr ⟨hwv, h⟩).2⟩
  have split (R : V → V → Prop) (h : splitGraph R) : splitGraph (OMA.S_oeis_a385156_c2.compl R) := by
    obtain ⟨S, hs⟩ := h
    refine ⟨fun x => ¬S x, ?_⟩
    intro x y hxy
    obtain ⟨a, b⟩ := hs x y hxy
    exact ⟨fun u v => ⟨hxy, b u v⟩,
      fun u v e => e.2 (a (not_not.mp u) (not_not.mp v))⟩
  refine ⟨fun x h => h.1 rfl, fun x y h => ⟨Ne.symm h.1, fun e => h.2 (symm y x e)⟩, ?_⟩
  unfold good
  rw [inv]
  constructor
  · rintro ⟨p, s, a, b⟩
    exact ⟨prime G p, fun t => s (inv ▸ split (OMA.S_oeis_a385156_c2.compl G) t), b, a⟩
  · rintro ⟨p, s, a, b⟩
    exact ⟨inv ▸ prime (OMA.S_oeis_a385156_c2.compl G) p, fun t => s (split G t), b, a⟩

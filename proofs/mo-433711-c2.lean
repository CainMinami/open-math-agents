import OMAStatements.S_mo_433711_c2

open OMA.S_mo_433711_c2

namespace FiveStrands

def P (i : Fin 5) : Bool := i.val % 2 == 0

def x : Gen P := ⟨⟨0, 2, by decide⟩, by unfold consecutive; decide⟩
def y : Gen P := ⟨⟨2, 4, by decide⟩, by unfold consecutive; decide⟩
def z : Gen P := ⟨⟨1, 3, by decide⟩, by unfold consecutive; decide⟩
def outer : Chord 5 := ⟨0, 4, by decide⟩

theorem triangle : band y.val * band x.val = band outer * band y.val := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := bandRels 5)
    (x := FreeGroup.of y.val * FreeGroup.of x.val)
    (y := FreeGroup.of outer * FreeGroup.of y.val)
    (Or.inr ⟨x.val, y.val, outer, rfl, rfl, rfl, Or.inl rfl⟩)
  rw [map_mul, map_mul] at h
  exact h

theorem nested : band outer * band z.val = band z.val * band outer := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := bandRels 5)
    (x := FreeGroup.of outer * FreeGroup.of z.val)
    (y := FreeGroup.of z.val * FreeGroup.of outer)
    (Or.inl ⟨outer, z.val, Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)), rfl⟩)
  rw [map_mul, map_mul] at h
  exact h

/-- The outer red band is a conjugate of the first red generator. -/
theorem extra :
    (twist y * twist x * (twist y)⁻¹) * twist z =
      twist z * (twist y * twist x * (twist y)⁻¹) := by
  apply Subtype.ext
  change (band y.val * band x.val * (band y.val)⁻¹) * band z.val =
    band z.val * (band y.val * band x.val * (band y.val)⁻¹)
  rw [triangle, mul_inv_cancel_right, nested]

theorem gap (a : Gen P) : a.val.hi.val = a.val.lo.val + 2 := by
  have h : ∀ i j : Fin 5, i < j → P i = P j →
      (∀ k, i < k → k < j → P k ≠ P i) → j.val = i.val + 2 := by decide
  exact h _ _ a.val.lt a.property.1 a.property.2

def red : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def blue : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def f (a : Gen P) : Equiv.Perm (Fin 3) := if P a.val.lo then red else blue

theorem respects : artin f := by
  constructor
  · intro a b hab
    have e : P a.val.lo = P b.val.lo := a.property.1.trans (congrArg P hab)
    simp only [f, e]
  · intro a b hab
    have ha := gap a
    have hb := gap b
    unfold separate at hab
    omega

end FiveStrands

open FiveStrands in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433711_c2.main) := by
  intro h
  obtain ⟨φ, hφ, _⟩ := (h 5 P (Equiv.Perm (Fin 3)) f).mp respects
  have e := congrArg φ extra
  simp only [map_mul, map_inv, hφ] at e
  change (red * red * red⁻¹) * blue = blue * (red * red * red⁻¹) at e
  rw [mul_inv_cancel_right] at e
  have bad := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) e
  exact (by decide : (red * blue) 0 ≠ (blue * red) 0) bad

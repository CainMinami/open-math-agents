import OMAStatements.S_mo_194963_c2

namespace OMA.S_mo_194963_c2

private def perm (f g : I → I) (h : ∀ i, g (f i) = i) (k : ∀ i, f (g i) = i) :
    Equiv.Perm I := ⟨f,g,h,k⟩

private def pts : I → V :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![0,1,1], ![1,1,1], ![1,0,1]]

set_option maxHeartbeats 2000000 in

private theorem structure_aut (p : I → V) (inj : Function.Injective p)
    (ran : ∀ x, x ∈ Set.range p ↔ x ≠ 0)
    (line : ∀ i j, p (steiner i j) = if i = j then p i else p i + p j)
    (σ : Equiv.Perm I) :
    (∀ i j, σ (steiner i j) = steiner (σ i) (σ j)) ↔
      ∃! A : V ≃ₗ[ZMod 2] V, ∀ i, A (p i) = p (σ i) := by
  classical
  constructor
  · intro h
    let f : V → V := fun x => if hx : x ∈ Set.range p then p (σ hx.choose) else 0
    have fz : f 0 = 0 := by simp [f, ran]
    have fp (i : I) : f (p i) = p (σ i) := by
      have hi : p i ∈ Set.range p := ⟨i,rfl⟩
      unfold f
      rw [dif_pos hi, inj hi.choose_spec]
    have add (x y : V) : f (x + y) = f x + f y := by
      by_cases hx : x = 0
      · simp [hx, fz]
      by_cases hy : y = 0
      · simp [hy, fz]
      obtain ⟨i,rfl⟩ := (ran x).mpr hx
      obtain ⟨j,rfl⟩ := (ran y).mpr hy
      by_cases e : i = j
      · subst j
        have twice (v : V) : v + v = 0 := by
          funext a
          change v a + v a = 0
          exact (by decide : ∀ z : ZMod 2, z + z = 0) _
        rw [twice, fz, twice]
      rw [← (line i j).trans (if_neg e), fp, h, line, if_neg (σ.injective.ne e), fp, fp]
    let L : V →ₗ[ZMod 2] V :=
      { toFun := f
        map_add' := add
        map_smul' := by
          intro a x
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;>
            simp [fz] }
    have sur : Function.Surjective L := by
      intro x
      by_cases hx : x = 0
      · exact ⟨0, fz.trans hx.symm⟩
      obtain ⟨i,rfl⟩ := (ran x).mpr hx
      exact ⟨p (σ.symm i), (fp _).trans (by simp)⟩
    refine ⟨LinearEquiv.ofBijective L (Finite.surjective_iff_bijective.mp sur), fp, ?_⟩
    intro B hb
    apply LinearEquiv.ext
    intro x
    change B x = f x
    by_cases hx : x = 0
    · simp [hx, fz]
    obtain ⟨i,rfl⟩ := (ran x).mpr hx
    exact (hb i).trans (fp i).symm
  · rintro ⟨A, ha, _⟩ i j
    apply inj
    rw [← ha, line, line]
    by_cases e : i = j
    · rw [if_pos e, if_pos (congrArg σ e), ha]
    · rw [if_neg e, if_neg (σ.injective.ne e), map_add, ha, ha]

end OMA.S_mo_194963_c2

open OMA.S_mo_194963_c2

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_194963_c2.main := by
  constructor
  · refine ⟨perm ![2,5,0,1,3,4,6] ![2,3,0,4,5,1,6] (by decide) (by decide),
      perm ![6,4,2,3,1,5,0] ![6,4,2,3,1,5,0] (by decide) (by decide),
      perm ![0,1,2,5,4,3,6] ![0,1,2,5,4,3,6] (by decide) (by decide), ?_⟩
    decide
  have inj : Function.Injective pts := by
    intro i j
    exact (by decide : ∀ a b : I, pts a = pts b → a = b) i j
  have ran : ∀ x, x ∈ Set.range pts ↔ x ≠ 0 := by
    intro x
    change (∃ i, pts i = x) ↔ x ≠ 0
    revert x
    decide
  have line : ∀ i j, pts (steiner i j) = if i = j then pts i else pts i + pts j := by
    decide
  exact ⟨pts, inj, ran, line, structure_aut pts inj ran line⟩

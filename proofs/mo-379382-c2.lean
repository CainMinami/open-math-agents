import OMAStatements.S_mo_379382_c2

open OMA.S_mo_379382_c2

namespace DoublePlanes

private def plane (t : ℂ) : Quad := ![1, t^2, 0, 0, t, 0, 0, 0, 0, 0]

private theorem nonzero (t : ℂ) : plane t ≠ 0 := by
  intro e
  have a : (1 : ℂ) = 0 := congrFun e 0
  exact one_ne_zero a

private theorem factorB (t : ℂ) (x y : V) :
    B (plane t) x y = (x 0 + t * x 1) * (y 0 + t * y 1) := by
  simp [B, plane]
  ring

private theorem common (t : ℂ) (l : LineFrame) : T l (plane t) = 0 := by
  unfold T
  rw [factorB, factorB, factorB]
  ring

private noncomputable def point (t : ℂ) := Projectivization.mk ℂ (plane t) (nonzero t)

private theorem injective : Function.Injective point := by
  intro s t e
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp e
  have h0 : c * 1 = (1 : ℂ) := congrFun hc 0
  have h4 : c * t = s := congrFun hc 4
  rw [mul_one] at h0
  rw [h0, one_mul] at h4
  exact h4.symm

private def dir : Quad := ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]

private theorem kernelDir (l : LineFrame) :
    T l (plane 0 + dir) - T l (plane 0) - T l dir = 0 := by
  simp [T, B, plane, dir]
  ring

theorem result (L : Fin 9 → LineFrame) :
    (intersection L).Infinite ∧ (intersection L).ncard ≠ 512 ∧ ¬ transverse L := by
  have inf : (intersection L).Infinite := by
    apply (Set.infinite_range_of_injective injective).mono
    rintro _ ⟨t, rfl⟩
    exact ⟨plane t, nonzero t, rfl, fun i => common t (L i)⟩
  refine ⟨inf, ?_, ?_⟩
  · rw [Set.Infinite.ncard inf]
    norm_num
  · intro tr
    obtain ⟨c, hc⟩ := tr (plane 0) (nonzero 0) (fun i => common 0 (L i))
      dir (fun i => kernelDir (L i))
    have e : (1 : ℂ) = c * 0 := congrFun hc 4
    simp at e

end DoublePlanes

theorem OMA.solution : type_of% @OMA.S_mo_379382_c2.main := DoublePlanes.result

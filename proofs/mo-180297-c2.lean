import OMAStatements.S_mo_180297_c2

open OMA.S_mo_180297_c2

private def trefoil (m : ZMod 3 → Bool) (k : ZMod 3) :
    Colored 3 (Quandle.Dihedral 3) where
  curl := m
  c i := i + k
  crossing := by
    intro i
    change (i + 1 + k : ZMod 3) = 2 * (i + k) - (i - 1 + k)
    ring

private def mark (i : ZMod 3) : Bool := decide (i = 0)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180297_c2.main) := by
  intro h
  let a := trefoil mark 0
  let b := trefoil (fun _ => false) 0
  let c := trefoil (fun _ => false) 1
  let d := trefoil mark 1
  have ab : R1 a b := by
    refine ⟨rfl, 0, by decide, ?_⟩
    intro i hi
    simp [a, b, trefoil, mark, hi]
  have bc : Planar b c := by
    refine ⟨1, fun _ => rfl, ?_⟩
    intro i
    change i + 1 = i + 1 + (0 : ZMod 3)
    simp
  have cd : R1 c d := by
    refine ⟨rfl, 0, by decide, ?_⟩
    intro i hi
    simp [c, d, trefoil, mark, hi]
  have path : Transport a d := by
    unfold Transport
    refine Relation.ReflTransGen.tail ?_ (Or.inl cd)
    refine Relation.ReflTransGen.tail ?_ (Or.inr bc)
    exact Relation.ReflTransGen.single (Or.inl ab)
  obtain ⟨k, hm, hc⟩ := h 3 (by decide) ⟨1, rfl⟩ (Quandle.Dihedral 3)
    a a d Relation.ReflTransGen.refl path rfl
  have hk := hm 0
  simp [a, d, trefoil, mark] at hk
  subst k
  have bad := hc 0
  change (0 + 1 : ZMod 3) = 0 + 0 + 0 at bad
  simp at bad

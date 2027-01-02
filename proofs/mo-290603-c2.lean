import OMAStatements.S_mo_290603_c2
open OMA.S_mo_290603_c2
private def a : D 4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

private def b4 : D 4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, by decide⟩

private theorem different : ¬ IsConj a.val b4.val := by
  intro h
  have ha : a.val * a.val = 1 := by ext i; fin_cases i <;> rfl
  have hn : b4.val * b4.val ≠ 1 := by
    intro he
    exact (by decide : (2 : Fin 4) ≠ 0) (congrArg (fun p : G 4 => p 0) he)
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  apply hn
  rw [← hg]
  calc
    _ = g * (a.val * a.val) * g⁻¹ := by group
    _ = 1 := by rw [ha]; group

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290603_c2.main) := by
  intro h
  obtain ⟨ι, κ, B, block, e, hb, _, hp⟩ := h 4
  let v : V 4 := fun _ => 1
  have hv : B.repr v ≠ 0 := by
    intro he
    have hz : v = 0 := B.repr.injective (by simpa using he)
    exact one_ne_zero (show (1 : ℂ) = 0 from congrFun hz a)
  obtain ⟨i, hi⟩ : ∃ i, B.repr v i ≠ 0 := by
    by_contra! hn
    exact hv (Finsupp.ext hn)
  obtain ⟨d, hd⟩ := (hb (block i)).2.2.1
  have hs := hd (B i) (Submodule.subset_span ⟨i, rfl, rfl⟩)
  have hc (x y : D 4) : B i x = B i y := by
    apply mul_left_cancel₀ hi
    change (B.repr v i • B i) x = (B.repr v i • B i) y
    rw [← hp]
    rfl
  have ht (x : D 4) : IsConj x.val d.val := by
    by_contra hn
    apply B.ne_zero i
    exact funext fun y => (hc y x).trans (hs x hn)
  exact different ((ht a).trans (ht b4).symm)

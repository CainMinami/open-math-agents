import OMAStatements.S_mo_445640_c2

open CategoryTheory TopologicalSpace Opposite
open OMA.S_mo_445640_c2

namespace FiniteOpenGluing

variable {X : Type} [TopologicalSpace X] (F : (Opens X)ᵒᵖ ⥤ Type)

private lemma restrict_twice {A B C : Opens X} (i : A ≤ B) (j : B ≤ C) (x : F.obj (op C)) :
    F.map (homOfLE i).op (F.map (homOfLE j).op x) =
      F.map (homOfLE (i.trans j)).op x :=
  (F.map_comp_apply (homOfLE j).op (homOfLE i).op x).symm

private lemma necessary (h : FiniteSheaf F) :
    (∃ x : F.obj (op ⊥), ∀ y, y = x) ∧ BinaryGluing F := by
  constructor
  · obtain ⟨x, _, uniq⟩ := h ⊥ 0 Fin.elim0 (fun i => i.elim0) bot_le
      (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨x, fun y => uniq y (fun i => i.elim0)⟩
  intro U V s t agree
  -- 将开集与截面配对，避免在两个不同的纤维间作类型转换。
  let P : Fin 2 → Σ W : Opens X, F.obj (op W) := ![⟨U, s⟩, ⟨V, t⟩]
  let A (i : Fin 2) := (P i).1
  have sub (i : Fin 2) : A i ≤ U ⊔ V := by
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  have cov : U ⊔ V ≤ iSup A :=
    sup_le (le_iSup A 0) (le_iSup A 1)
  have rev := congrArg (fun z => F.map (homOfLE (inf_comm V U).le).op z) agree.symm
  rw [restrict_twice, restrict_twice] at rev
  obtain ⟨u, hu, uniq⟩ := h (U ⊔ V) 2 A sub cov (fun i => (P i).2) (by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact agree
    · exact rev
    · rfl)
  refine ⟨u, ⟨hu 0, hu 1⟩, ?_⟩
  intro v hv
  apply uniq
  intro i
  fin_cases i
  · exact hv.1
  · exact hv.2

private lemma sufficient (empty : ∃ x : F.obj (op ⊥), ∀ y, y = x)
    (binary : BinaryGluing F) : FiniteSheaf F := by
  intro W n
  induction n generalizing W with
  | zero =>
    intro U _ cov s _
    have e : W = ⊥ := le_bot_iff.mp (cov.trans (iSup_le fun i => i.elim0))
    subst W
    obtain ⟨x, hx⟩ := empty
    exact ⟨x, fun i => i.elim0, fun y _ => hx y⟩
  | succ n ih =>
    intro U hU cov s compat
    let V := ⨆ i : Fin n, U i.succ
    have sub (i : Fin n) : U i.succ ≤ V := le_iSup (fun j : Fin n => U j.succ) i
    have e : W = U 0 ⊔ V := by
      refine le_antisymm (cov.trans (iSup_le ?_)) (sup_le (hU 0) (iSup_le fun i => hU i.succ))
      intro i
      cases i using Fin.cases with
      | zero => exact le_sup_left
      | succ i => exact (sub i).trans le_sup_right
    subst W
    obtain ⟨u, hu, uniq⟩ := ih V (fun i => U i.succ) sub le_rfl
      (fun i => s i.succ) (fun i j => compat i.succ j.succ)
    -- 在交集覆盖上，两侧的限制都粘合相同的局部截面。
    let D (i : Fin n) := U 0 ⊓ U i.succ
    have inc (i : Fin n) : D i ≤ U 0 ⊓ V := inf_le_inf_left _ (sub i)
    have coverD : U 0 ⊓ V ≤ iSup D := (inf_iSup_eq (U 0) (fun i : Fin n => U i.succ)).le
    let a := F.map (homOfLE (inf_le_left : U 0 ⊓ V ≤ U 0)).op (s 0)
    let b := F.map (homOfLE (inf_le_right : U 0 ⊓ V ≤ V)).op u
    have agree : a = b := by
      have glueD := ih (U 0 ⊓ V) D inc coverD
        (fun i => F.map (homOfLE (inc i)).op a) (by
          intro i j
          rw [restrict_twice F _ (inc i) a, restrict_twice F _ (inc j) a])
      refine glueD.unique (fun _ => rfl) ?_
      intro i
      dsimp only [a, b]
      rw [restrict_twice, restrict_twice]
      refine Eq.trans ?_ (compat 0 i.succ).symm
      rw [← hu i, restrict_twice]
    obtain ⟨x, hx, only⟩ := binary (U 0) V (s 0) u agree
    refine ⟨x, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx.1
      | succ i =>
        rw [← restrict_twice F (sub i) (le_sup_right : V ≤ U 0 ⊔ V), hx.2]
        exact hu i
    · intro y hy
      refine only y ⟨hy 0, uniq _ ?_⟩
      intro i
      rw [restrict_twice]
      exact hy i.succ

end FiniteOpenGluing

theorem OMA.solution : type_of% @OMA.S_mo_445640_c2.main := by
  intro X inst F
  exact ⟨FiniteOpenGluing.necessary F, fun h => FiniteOpenGluing.sufficient F h.1 h.2⟩

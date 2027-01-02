import OMAReductions.R_oeis_a084617_R1_H2_R1
import Mathlib

open OMA.S_oeis_a084617 Finset

theorem OMA.solution : OMA.R_oeis_a084617_R1_H2_R1.H1 := by
  intro L r N T big box sep
  obtain ⟨e⟩ : Nonempty (Fin (N+1) ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using big)
  let h := fun i => (e i).val.2
  let f := fun i => e (Tuple.sort h i)
  let u := fun i => (f i).val.1
  let y := fun i => (f i).val.2
  have mono : Monotone y := Tuple.monotone_sort h
  have mem (i) := (f i).property
  let v := fun i => if 2*u 0 ≤ L then u i else L-u i
  have vb (i) : 0 ≤ v i ∧ v i ≤ L := by
    have h : 0 ≤ u i ∧ u i ≤ L := ⟨(box _ (mem i)).1,(box _ (mem i)).2.1⟩
    unfold v
    split <;> omega
  obtain ⟨a,_,min⟩ := exists_min_image univ v ⟨0,mem_univ _⟩
  refine ⟨fun i => v i - v a,y,mono,?_,?_,?_,a,sub_self _⟩
  · intro i
    have := min i (mem_univ i)
    exact ⟨sub_nonneg.mpr this,sub_le_self _ (vb a).1 |>.trans (vb i).2,(box _ (mem i)).2.2⟩
  · intro i j lt
    have same : (v i-v a-(v j-v a))^2 = (u i-u j)^2 := by
      unfold v
      split <;> ring
    rw [same]
    exact sep _ (mem i) _ (mem j) (fun eq =>
      lt.ne ((Tuple.sort h).injective (e.injective (Subtype.ext eq))))
  change 2*(v 0-v a) ≤ L
  have := (vb a).1
  have h : 2*v 0 ≤ L := by unfold v; split <;> omega
  omega


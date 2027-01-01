import OMAReductions.R_oeis_a084617_R1_H2_R1
import Mathlib

open OMA.S_oeis_a084617 Finset

theorem OMA.solution : OMA.R_oeis_a084617_R1_H2_R1.H1 := by
  intro L r N T big box sep
  let flip := fun p : ℤ × ℤ => toLex (p.2,p.1)
  let S := T.image flip
  have inj : Function.Injective flip := by
    intro p q e
    change toLex (p.2,p.1) = toLex (q.2,q.1) at e
    have h := congrArg ofLex e
    simp only [ofLex_toLex, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  have sz : S.card = T.card := card_image_of_injective _ inj
  let idx := fun i : Fin (N+1) => i.castLE (show N+1 ≤ T.card from big)
  let f := fun i : Fin (N+1) => (S.orderEmbOfFin sz) (idx i)
  let u := fun i => (ofLex (f i)).2
  let y := fun i => (ofLex (f i)).1
  have mem (i : Fin (N+1)) : (u i, y i) ∈ T := by
    obtain ⟨p,hp,e⟩ := mem_image.mp (show f i ∈ S from orderEmbOfFin_mem S sz (idx i))
    unfold u y
    rw [← e]
    exact hp
  have mono : Monotone y := by
    intro i j h
    exact Prod.Lex.monotone_fst (f i) (f j) ((S.orderEmbOfFin sz).monotone
      (show idx i ≤ idx j from h))
  have dist (i j : Fin (N+1)) (lt : i < j) :
      r^2 ≤ (u i-u j)^2 + (y i-y j)^2 := by
    apply sep _ (mem i) _ (mem j)
    intro eq
    have neq : f i < f j := (S.orderEmbOfFin sz).strictMono (show idx i < idx j from lt)
    have z := Prod.mk.inj eq
    exact neq.ne (ofLex.injective (Prod.ext z.2 z.1))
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
    exact dist i j lt
  change 2*(v 0-v a) ≤ L
  have := (vb a).1
  have h : 2*v 0 ≤ L := by unfold v; split <;> omega
  omega


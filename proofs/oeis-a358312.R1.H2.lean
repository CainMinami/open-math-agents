import OMAReductions.R_oeis_a358312_R1

open SimpleGraph

theorem OMA.solution : OMA.R_oeis_a358312_R1.H2 := by
  intro V G n H hc f inj induced closed
  obtain ⟨r⟩ := hc.nonempty
  let C := G.connectedComponentMk (f r)
  let F : H →g G := ⟨f,fun {i j} h => (induced i j).mp h⟩
  have mem (i : Fin n) : f i ∈ C.supp :=
    (C.mem_supp_iff (f i)).mpr (ConnectedComponent.sound
      ((hc.preconnected i r).map F))
  have full (v : V) (h : G.Reachable (f r) v) : ∃ i, f i = v := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact ⟨r,rfl⟩
    | tail _ edge ih =>
      obtain ⟨j,hj⟩ := ih
      rw [← hj] at edge
      exact closed j _ edge
  let g : Fin n → C.supp := fun i => ⟨f i,mem i⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j hij
      exact inj (congrArg Subtype.val hij)
    · intro v
      obtain ⟨j,hj⟩ := full v.val (C.reachable_of_mem_supp (mem r) v.property)
      exact ⟨j,Subtype.ext hj⟩
  refine ⟨f r,⟨⟨Equiv.ofBijective g bij,?_⟩⟩⟩
  intro i j
  exact (C.toSimpleGraph_adj (mem i) (mem j)).trans (induced i j).symm


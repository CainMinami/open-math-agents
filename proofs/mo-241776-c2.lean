import OMAStatements.S_mo_241776_c2

open OMA.S_mo_241776_c2

namespace Constrained

private theorem exists_transversal {A : Type} [Finite A] (r : A → A → Prop)
    (hr : ∀ x, r x x) : ∃ l, transversal r l := by
  classical
  let := Fintype.ofFinite A
  have aux (s : List A) : ∃ l : List A, l.Pairwise (fun x y => ¬ r x y) ∧
      ∀ y ∈ s, ∃ x ∈ l, r x y := by
    induction s with
    | nil => exact ⟨[], by simp⟩
    | cons a s ih =>
      obtain ⟨l, hl, hc⟩ := ih
      by_cases h : ∃ x ∈ l, r x a
      · exact ⟨l, hl, by simpa using And.intro h hc⟩
      · refine ⟨l ++ [a], List.pairwise_append.mpr ⟨hl, by simp, ?_⟩, ?_⟩
        · intro x hx y hy
          obtain rfl := List.mem_singleton.mp hy
          exact fun hh => h ⟨x,hx,hh⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨y, by simp, hr y⟩
          · obtain ⟨x,hx,hxy⟩ := hc y hy
            exact ⟨x,List.mem_append_left _ hx,hxy⟩
  obtain ⟨l,hl,hc⟩ := aux Finset.univ.toList
  exact ⟨l,hl,fun y => hc y (by simp)⟩

variable {G X I : Type} [Group G] {color : X → I}
  {a d : Act G X} {p q : Equiv.Perm X}

private theorem value (a : Act G X) (p : Equiv.Perm X) (g : G) :
    twist a p g = p⁻¹ * a g * p := by
  simp [twist]

private theorem chain (a : Act G X) (p q : Equiv.Perm X) :
    twist (twist a p) q = twist a (p * q) := by
  apply MonoidHom.ext
  intro g
  simp [value, mul_assoc]

private theorem unit_twist (a : Act G X) : twist a 1 = a := by
  apply MonoidHom.ext
  intro g
  simp [value]

private theorem fixes : twist a p = a ↔ ∀ g, p * a g = a g * p := by
  constructor
  · intro h g
    calc
      p * a g = p * twist a p g := by rw [h]
      _ = a g * p := by rw [value]; group
  · intro h
    apply MonoidHom.ext
    intro g
    rw [value, mul_assoc, ← h g, inv_mul_cancel_left]

private theorem split_iff :
    doubleCoset color a p q ↔ same color (twist a p) (twist a q) := by
  constructor
  · rintro ⟨c,b,hc,hb,rfl⟩
    refine ⟨b,hb,?_⟩
    rw [← chain a (c * p) b, ← chain a c p, fixes.mpr hc]
  · rintro ⟨b,hb,h⟩
    refine ⟨q * (p * b)⁻¹,b,fixes.mp ?_,hb,by group⟩
    rw [← chain, ← h, chain, chain, ← mul_assoc, mul_inv_cancel, unit_twist]

private theorem across (h : same color (twist a p) (twist d q)) : conjugate a d := by
  obtain ⟨b,_,hb⟩ := h
  refine ⟨p * b * q⁻¹,?_⟩
  rw [← chain, ← chain, hb, chain, mul_inv_cancel, unit_twist]

private theorem invariant {ok : G → I → I → Bool}
    (h : same color a d) (hd : permitted color ok d) : permitted color ok a := by
  obtain ⟨b,hb,rfl⟩ := h
  intro g x
  have he : ∀ y, color (b⁻¹ y) = color y := by
    intro y
    simpa using (hb (b⁻¹ y)).symm
  have hx : b (b⁻¹ x) = x := by simp
  simpa only [value, Equiv.Perm.mul_apply, hx, he] using hd g (b⁻¹ x)

theorem solve : type_of% @OMA.S_mo_241776_c2.main := by
  intro G X I inst fg fx col ok
  constructor
  · classical
    let : Finite (Act G X) := Finite.of_injective
      (fun a : Act G X => (a : G → Equiv.Perm X))
      (fun _ _ h => MonoidHom.ext (congrFun h))
    obtain ⟨hs,hh⟩ := exists_transversal (conjugate (G := G) (X := X))
      (fun a => ⟨1,unit_twist a⟩)
    have hd (a : Act G X) := exists_transversal (doubleCoset col a)
      (fun p => ⟨1,1,by simp,by intro x; rfl,by simp⟩)
    choose ds hds using hd
    exact ⟨hs,ds,hh,fun a _ => hds a⟩
  · rintro hs ds ⟨⟨hp,hc⟩,hd⟩
    dsimp only [representatives]
    refine ⟨?_,List.Pairwise.filter _ (List.pairwise_flatMap.mpr ⟨?_,?_⟩),?_⟩
    · intro a ha
      unfold permitted
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    · intro a ha
      exact List.pairwise_map.mpr ((hd a ha).1.imp fun h e => h (split_iff.mpr e))
    · apply hp.imp
      intro a d h x hx y hy e
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
      exact h (across e)
    · intro d h
      obtain ⟨a,ha,q,rfl⟩ := hc d
      obtain ⟨p,hp',he⟩ := (hd a ha).2 q
      have hs' := split_iff.mp he
      exact ⟨twist a p,List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨p,hp',rfl⟩⟩,
         decide_eq_true (invariant hs' h)⟩,hs'⟩

end Constrained

theorem OMA.solution : type_of% @OMA.S_mo_241776_c2.main := @Constrained.solve

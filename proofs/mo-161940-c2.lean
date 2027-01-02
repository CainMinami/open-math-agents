import OMAStatements.S_mo_161940_c2
open FreeAbelianGroup SimpleGraph OMA.S_mo_161940_c2

variable {V : Type} {G : SimpleGraph V}

private theorem bound (f : V → ℤ)
    (hf : ∀ x y, G.Adj x y → f y ≤ f x + 1)
    {a b : FreeAbelianGroup V} (p : (cayley G).Walk a b) :
    lift f b ≤ lift f a + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a c b h p ih =>
    rw [Walk.length_cons]
    obtain ⟨x, y, hxy, e⟩ := h
    have eq := congrArg (lift f) e
    simp only [map_sub, lift_apply_of] at eq
    have := hf x y hxy
    omega

private theorem isoDist (G : SimpleGraph V) (u v : V) :
    (cayley G).edist (of u) (of v) = G.edist u v := by
  classical
  apply le_antisymm
  · let F : G →g cayley G := ⟨of, fun {x y} h => ⟨x, y, h, rfl⟩⟩
    rw [edist_eq_sInf (G := G)]
    apply le_sInf
    rintro _ ⟨p, rfl⟩
    have hp := (p.map F).edist_le
    rw [Walk.length_map] at hp
    exact hp
  · rw [edist_eq_sInf (G := cayley G)]
    apply le_sInf
    rintro _ ⟨p, rfl⟩
    by_cases hr : G.Reachable u v
    · have hb := bound (fun x => (G.dist u x : ℤ)) (G := G) (by
        intro x y h
        have ht := h.reachable.dist_triangle_right u
        rw [dist_eq_one_iff_adj.mpr h] at ht
        omega) p
      simp only [lift_apply_of, SimpleGraph.dist_self, Nat.cast_zero, zero_add] at hb
      rw [← hr.coe_dist_eq_edist]
      exact Nat.cast_le.mpr (show G.dist u v ≤ p.length by omega)
    · let f : V → ℤ := fun x => if G.Reachable u x then 0 else (p.length : ℤ) + 1
      have hb := bound f (G := G) (by
        intro x y h
        have iffR : G.Reachable u x ↔ G.Reachable u y :=
          ⟨fun r => r.trans h.reachable, fun r => r.trans h.symm.reachable⟩
        simp [f, iffR]) p
      simp [lift_apply_of, f, hr] at hb

private theorem generated {u v : V} (p : G.Walk u v) :
    of v - of u ∈ AddSubgroup.closure (steps G) := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have e : of b - of a ∈ AddSubgroup.closure (steps G) :=
      AddSubgroup.subset_closure ⟨a, b, h, rfl⟩
    rw [← sub_add_sub_cancel (of c) (of b) (of a)]
    exact AddSubgroup.add_mem _ ih e

theorem OMA.solution : type_of% @OMA.S_mo_161940_c2.main := by
  intro W H
  refine ⟨of_injective, ?_, isoDist H, ?_⟩
  · intro u v
    rw [← edist_eq_one_iff_adj, isoDist, edist_eq_one_iff_adj]
  · intro h u v
    obtain ⟨p⟩ := h u v
    exact generated p

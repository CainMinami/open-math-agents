import OMAStatements.S_mo_434958_c2

-- Problem: mo-434958-c2
-- Upstream: open-math-agents statements/mo-434958-c2.lean (declaration OMA.S_mo_434958_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Take `δ = 1 / 5`, `d = D + 2`, `u = (3/5, 4/5, 0, ..., 0)` and `v = (1, 0, ..., 0)`.
Since `c₂ < 1 / 5`, the event `c₂ ≤ u · z` says exactly that the second sign is `+1`.
Flipping the first sign preserves this event and negates `v · z`, so the sum over the event is `0`.
-/

open OMA.S_mo_434958_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_434958_c2.main := by
  refine ⟨1 / 5, by norm_num, fun c₁ c₂ _ _ _ _ D ⟨L, _, H⟩ => ?_⟩
  let u : Fin (D + 2) → ℝ := Fin.cons (3 / 5) (Fin.cons (4 / 5) 0)
  let v : Fin (D + 2) → ℝ := Fin.cons 1 0
  have hm : ∀ z, z ∈ event u c₂ ↔ z 1 = true := fun z => by
    cases h : z 0 <;> cases k : z 1 <;> simp [event, proj, dot, u, Fin.sum_univ_succ, h, k] <;> linarith
  have hS : ∑ z ∈ event u c₂, proj v z = 0 :=
    Finset.sum_involution (fun z _ => Function.update z 0 !z 0)
      (fun z _ => by cases h : z 0 <;> simp [proj, dot, v, Fin.sum_univ_succ, h])
      (fun z _ _ h => by simpa using congrFun h 0) (by simp [hm]) (by simp)
  have := H (D + 2) (by omega) u v (by simp [dot, u, Fin.sum_univ_succ]; norm_num)
    (by simp [dot, v, Fin.sum_univ_succ]) (by simp [dot, u, v, Fin.sum_univ_succ]; linarith)
    ⟨fun _ => true, by simp [hm]⟩
  rw [hS, zero_div] at this
  linarith

import OMAStatements.S_mo_309764_c2
-- Problem: mo-309764-c2
-- Upstream: open-math-agents statements/mo-309764-c2.lean (declaration OMA.S_mo_309764_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1: smooth Urysohn on the σ-compact manifold `EuclideanSpace ℝ (Fin n)` (`exists_contMDiffMap_zero_one_of_isClosed` with `𝓘(ℝ, E)`) gives a `C^∞` function `f` equal to `0` on `Z` and `1` on `A`; take `v = f * u` (`contMDiff_iff_contDiff`, `ContDiff.mul`). Part 2: `→` is immediate (`u = v = 0` on `A ∩ Z`). `←`: the function `u` on `A`, `0` off `A` agrees with `0` on `Z` (since `u = 0` on `A ∩ Z`), so it is continuous on the closed set `A ∪ Z` (`ContinuousOn.union_of_isClosed`). Tietze (`ContinuousMap.exists_restrict_eq`) extends it to a continuous `v` on the whole space.
-/

namespace OMA.P309
open Set Manifold ContDiff

theorem sol_aux : ∀ n : ℕ,
    (∀ (A Z : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsClosed A → IsClosed Z → Disjoint A Z → ContDiff ℝ ∞ u →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ v ∧ Set.EqOn v u A ∧ Set.EqOn v 0 Z) ∧
    (∀ (A Z : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsClosed A → IsClosed Z → Continuous u →
      ((∃ v : EuclideanSpace ℝ (Fin n) → ℝ, Continuous v ∧ Set.EqOn v u A ∧ Set.EqOn v 0 Z) ↔
        Set.EqOn u 0 (A ∩ Z))) := by
  intro n
  refine ⟨fun A Z u hA hZ hd hu => ?_, fun A Z u hA hZ hu => ?_⟩
  · obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (n := (⊤ : ℕ∞)) hZ hA hd.symm
    have hfc : ContDiff ℝ ∞ (f : EuclideanSpace ℝ (Fin n) → ℝ) :=
      contMDiff_iff_contDiff.1 f.contMDiff
    refine ⟨fun x => f x * u x, hfc.mul hu, fun x hx => ?_, fun x hx => ?_⟩
    · simp [hf1 hx]
    · simp [hf0 hx]
  · constructor
    · rintro ⟨v, -, hvA, hvZ⟩ x ⟨hxA, hxZ⟩
      rw [← hvA hxA]; exact hvZ hxZ
    · intro h0
      classical
      let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if x ∈ A then u x else 0
      have hhA : EqOn h u A := fun x hx => by simp [h, hx]
      have hhZ : EqOn h 0 Z := fun x hx => by
        by_cases hxA : x ∈ A
        · simp [h, hxA, h0 ⟨hxA, hx⟩]
        · simp [h, hxA]
      have hc : ContinuousOn h (A ∪ Z) :=
        (hu.continuousOn.congr hhA).union_of_isClosed
          (continuousOn_const.congr hhZ) hA hZ
      obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hA.union hZ)
        ⟨(A ∪ Z).domRestrict h, hc.domRestrict⟩
      have hgh : ∀ x ∈ A ∪ Z, g x = h x := fun x hx => by
        have := congrArg (fun F : C(↥(A ∪ Z), ℝ) => F ⟨x, hx⟩) hg
        exact this
      refine ⟨g, g.continuous, fun x hx => ?_, fun x hx => ?_⟩
      · rw [hgh x (Or.inl hx)]; exact hhA hx
      · rw [hgh x (Or.inr hx)]; exact hhZ hx

end OMA.P309

theorem OMA.solution : type_of% @OMA.S_mo_309764_c2.main := OMA.P309.sol_aux

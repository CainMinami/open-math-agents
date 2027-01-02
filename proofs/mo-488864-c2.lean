import OMAStatements.S_mo_488864_c2
-- Problem: mo-488864-c2
-- Upstream: open-math-agents statements/mo-488864-c2.lean (declaration OMA.S_mo_488864_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1: a section satisfies `X.map f (s a) = s b` for all `f`, so both faces send `s ⦋0⦌` to `s ⦋1⦌`. Part 2: every object receives a map from `⦋0⦌` (a constant map), so a section is determined by `s ⦋0⦌`. Part 3: any two maps `⦋0⦌ ⟶ b` pick vertices `i ≤ j`, and the monotone edge `h : ⦋1⦌ ⟶ b` (0 ↦ i, 1 ↦ j) satisfies `δ 1 ≫ h = const i`, `δ 0 ≫ h = const j`; hence the hypothesis on `x` makes `X.map f x` independent of `f : ⦋0⦌ ⟶ b`. Setting `s b = X.map (const b 0) x` therefore gives a section (compatibility by this independence) with `s ⦋0⦌ = X.map (𝟙) x = x`.
-/

namespace OMA.P4888
open CategoryTheory SimplexCategory Simplicial

lemma edge {b : SimplexCategory} (i j : Fin (b.len + 1)) (hij : i ≤ j) :
    ∃ h : ⦋1⦌ ⟶ b, δ (1 : Fin 2) ≫ h = ⦋0⦌.const b i ∧ δ (0 : Fin 2) ≫ h = ⦋0⦌.const b j := by
  obtain ⟨n, rfl⟩ : ∃ n, b = ⦋n⦌ := ⟨b.len, rfl⟩
  let g : Fin 2 →o Fin (n + 1) := ⟨fun k => if k = 0 then i else j, by
    intro a c hac
    fin_cases a <;> fin_cases c <;> simp_all⟩
  refine ⟨mkHom g, ?_, ?_⟩ <;> apply Hom.ext <;> ext k <;> fin_cases k <;> rfl

lemma indep (X : SimplexCategory ⥤ Type) (x : X.obj ⦋0⦌)
    (hx : X.map (δ (0 : Fin 2)) x = X.map (δ (1 : Fin 2)) x) {b : SimplexCategory}
    (f g : ⦋0⦌ ⟶ b) : X.map f x = X.map g x := by
  have key : ∀ i j : Fin (b.len + 1), i ≤ j → X.map (⦋0⦌.const b i) x = X.map (⦋0⦌.const b j) x := by
    intro i j hij
    obtain ⟨h, h1, h0⟩ := edge i j hij
    rw [← h1, ← h0, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply, hx]
  rw [eq_const_of_zero f, eq_const_of_zero g]
  rcases le_total (f.toOrderHom 0) (g.toOrderHom 0) with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

theorem sol_aux : ∀ X : SimplexCategory ⥤ Type,
    (∀ s ∈ X.sections, X.map (δ (0 : Fin 2)) (s ⦋0⦌) = X.map (δ (1 : Fin 2)) (s ⦋0⦌)) ∧
    (∀ s ∈ X.sections, ∀ t ∈ X.sections, s ⦋0⦌ = t ⦋0⦌ → s = t) ∧
    (∀ x : X.obj ⦋0⦌, X.map (δ (0 : Fin 2)) x = X.map (δ (1 : Fin 2)) x →
      ∃ s ∈ X.sections, s ⦋0⦌ = x) := by
  intro X
  refine ⟨fun s hs => by rw [hs, hs], fun s hs t ht h => ?_, fun x hx => ?_⟩
  · funext b
    rw [← hs (⦋0⦌.const b 0), ← ht (⦋0⦌.const b 0), h]
  · refine ⟨fun b => X.map (⦋0⦌.const b 0) x, fun {a b} φ => ?_, ?_⟩
    · show X.map φ (X.map (⦋0⦌.const a 0) x) = X.map (⦋0⦌.const b 0) x
      rw [← FunctorToTypes.map_comp_apply]
      exact indep X x hx _ _
    · show X.map (⦋0⦌.const ⦋0⦌ 0) x = x
      rw [indep X x hx _ (𝟙 _), FunctorToTypes.map_id_apply]

end OMA.P4888

theorem OMA.solution : type_of% @OMA.S_mo_488864_c2.main := OMA.P4888.sol_aux

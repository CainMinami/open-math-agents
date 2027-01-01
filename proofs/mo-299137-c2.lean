import OMAStatements.S_mo_299137_c2
import Mathlib

namespace P299137
open OMA.S_mo_299137_c2

lemma simplex_joined (p : ℕ) (s t : Simplex p) : Joined s t := by
  have h : IsPathConnected (stdSimplex ℝ (Fin (p + 1))) :=
    (convex_stdSimplex ℝ _).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩
  have := isPathConnected_iff_pathConnectedSpace.mp h
  exact PathConnectedSpace.joined s t

lemma joined_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {a b : X}
    (h : Joined a b) : Joined (f a) (f b) := h.map f.continuous

lemma part1 (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (a b : A) :
    Homologous A a b ↔ Joined a b := by
  constructor
  · rintro ⟨s, hs⟩
    have h := joined_map s (simplex_joined 1 (vertex 1 0) (vertex 1 1))
    have h2 := joined_map (⟨fun x => x - s (vertex 1 0) + b, by fun_prop⟩ : C(A, A)) h
    simp only [ContinuousMap.coe_mk, hs] at h2
    simpa using h2.symm
  · intro h
    obtain ⟨γ⟩ := h.symm
    refine ⟨⟨fun t => γ (stdSimplexHomeomorphUnitInterval t), by fun_prop⟩, ?_⟩
    have h0 : stdSimplexHomeomorphUnitInterval (vertex 1 0) = 0 := stdSimplexHomeomorphUnitInterval_zero
    have h1 : stdSimplexHomeomorphUnitInterval (vertex 1 1) = 1 := stdSimplexHomeomorphUnitInterval_one
    simp only [ContinuousMap.coe_mk, h0, h1, γ.source, γ.target]

lemma part2 (R X : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
      [Fintype X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X]
      (M : Type) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
      [ContinuousSMul R M] (f : C(X, M)) :
      ∃! F : (X → R) →L[R] M, ∀ x, F (unitMap R X x) = f x := by
  refine ⟨⟨Fintype.linearCombination R (fun x => f x), ?_⟩, ?_, ?_⟩
  · have : (⇑(Fintype.linearCombination R (fun x => f x)) : (X → R) → M)
        = fun g => ∑ x, g x • f x := by
      funext g; exact Fintype.linearCombination_apply R _ g
    change Continuous (⇑(Fintype.linearCombination R (fun x => f x)))
    rw [this]; fun_prop
  · intro x
    change Fintype.linearCombination R (fun x => f x) (Pi.single x 1) = f x
    simp [Fintype.linearCombination_apply, Pi.single_apply]
  · intro F hF
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext'
    intro x
    ext
    have := hF x
    change F (Pi.single x 1) = _ at this
    simp [this, Fintype.linearCombination_apply, Pi.single_apply]

lemma comparison_apply (R X : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace X] [DiscreteTopology X] [DecidableEq X] (p : ℕ)
    (c : C(Simplex p, X) →₀ R) (t : Simplex p) (x : X) :
    comparison R X p c t x = c.sum fun σ r => r * (Pi.single (σ t) 1 : X → R) x := by
  simp only [comparison, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [ContinuousMap.sum_apply, Finset.sum_apply]
  rfl

lemma map_const {X : Type} [TopologicalSpace X] [DiscreteTopology X] (p : ℕ)
    (σ : C(Simplex p, X)) : σ = ContinuousMap.const _ (σ (vertex p 0)) := by
  ext t
  obtain ⟨γ⟩ := joined_map σ (simplex_joined p t (vertex p 0))
  have h := IsPreconnected.constant (isPreconnected_univ (α := unitInterval))
    (f := γ) γ.continuous.continuousOn (Set.mem_univ 0) (Set.mem_univ 1)
  simpa using h

lemma part3 (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
      (∀ (X : Type) [Fintype X] [DecidableEq X] [TopologicalSpace X] [DiscreteTopology X] (p : ℕ),
        Function.Bijective (comparison R X p)) ↔
      ∀ a b : R, Joined a b → a = b := by
  constructor
  · intro H a b ⟨γ⟩
    obtain ⟨c, hc⟩ := (H Unit 1).2
      ⟨fun t _ => γ (stdSimplexHomeomorphUnitInterval t), by fun_prop⟩
    have h0 : stdSimplexHomeomorphUnitInterval (vertex 1 0) = 0 := stdSimplexHomeomorphUnitInterval_zero
    have h1 : stdSimplexHomeomorphUnitInterval (vertex 1 1) = 1 := stdSimplexHomeomorphUnitInterval_one
    have e0 := congrFun (DFunLike.congr_fun hc (vertex 1 0)) ()
    have e1 := congrFun (DFunLike.congr_fun hc (vertex 1 1)) ()
    rw [comparison_apply] at e0 e1
    simp only [ContinuousMap.coe_mk, h0, h1, γ.source, γ.target] at e0 e1
    rw [← e0, ← e1]
  · intro H X _ _ _ _ p
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      ext σ
      have h := congrFun (DFunLike.congr_fun hc (vertex p 0)) (σ (vertex p 0))
      rw [comparison_apply, Finsupp.sum_eq_single σ] at h
      · simpa using h
      · intro τ _ hτ
        rw [Pi.single_eq_of_ne, mul_zero]
        intro h
        apply hτ
        rw [map_const p τ, map_const p σ, h]
      · simp
    · intro f
      refine ⟨∑ x, Finsupp.single (ContinuousMap.const _ x) (f (vertex p 0) x), ?_⟩
      ext t x
      rw [map_sum, ContinuousMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single x]
      · rw [comparison_apply, Finsupp.sum_single_index (by simp)]
        simp only [ContinuousMap.const_apply, Pi.single_eq_same, mul_one]
        exact H _ _ ((joined_map f (simplex_joined p (vertex p 0) t)).map (continuous_apply x))
      · intro y _ hy
        rw [comparison_apply, Finsupp.sum_single_index (by simp)]
        simp [Pi.single_eq_of_ne hy.symm]
      · simp

end P299137

theorem OMA.solution : type_of% @OMA.S_mo_299137_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ a b
    exact P299137.part1 A a b
  · intro R X _ _ _ _ _ _ _ M _ _ _ _ _ f
    exact P299137.part2 R X M f
  · intro R _ _ _
    exact P299137.part3 R

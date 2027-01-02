import OMAReductions.R_mo_511945_R1
import Mathlib

/-!
Average over the finite orbit of the last-variable translates of the cocycle.
Two parameters that give the same translate remain equivalent after left
multiplication. Thus summing over representatives gives an invariant average.
-/

open Field Finset

namespace OrbitAverage

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem primitive (c : C(G × G × G, ℤ))
    (hc : ∀ g h k l : G, c (h,k,l) - c (g*h,k,l) + c (g,h*k,l) -
      c (g,h,k*l) + c (g,h,k) = 0) :
    ∃ B : C(G × G, ℚ), (Set.range B).Finite ∧ ∀ g h k : G,
      (c (g,h,k) : ℚ) = B (h,k) - B (g*h,k) + B (g,h*k) - B (g,h) := by
  classical
  let T (l : G) (p : G × G × G) := c (p.1,p.2.1,p.2.2*l)
  have ht : IsLocallyConstant T := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun l => ?_
    let D := fun z : G × (G × G × G) => T z.1 z.2 - T l z.2
    have hd : Continuous D := by unfold D T; fun_prop
    obtain ⟨U,V,ho,_,hl,hV,h⟩ := generalized_tube_lemma (isCompact_singleton (x := l))
      (isCompact_univ (X := G × G × G)) (hd.isOpen_preimage {0} (isOpen_discrete _))
      (by rintro ⟨a,p⟩ ⟨ha,_⟩; change a = l at ha; subst a; exact sub_self _)
    refine ⟨U, ho, hl rfl, fun a ha => funext fun p => sub_eq_zero.mp ?_⟩
    exact h (show (a,p) ∈ U ×ˢ V from ⟨ha, hV (Set.mem_univ _)⟩)
  let I := Set.range T
  let : Fintype I := ht.range_finite.fintype
  let : Nonempty I := ⟨⟨T 1, 1, rfl⟩⟩
  let r (i : I) := Classical.choose i.property
  have hr (i : I) : T (r i) = i.val := Classical.choose_spec i.property
  have shift (k a b : G) (h : T a = T b) : T (k*a) = T (k*b) := by
    funext p
    simpa only [T, mul_assoc] using congrFun h (p.1,p.2.1,p.2.2*k)
  let act (k : G) (i : I) : I := ⟨T (k*r i), k*r i, rfl⟩
  have inv (k : G) (i : I) : act k⁻¹ (act k i) = i := by
    apply Subtype.ext
    have hh : T (r (act k i)) = T (k*r i) := hr _
    exact (shift k⁻¹ _ _ hh).trans (by rw [inv_mul_cancel_left, hr])
  let A (p : G × G) := ∑ i : I, c (p.1,p.2,r i)
  have hA : Continuous A := by unfold A; fun_prop
  let f (z : ℤ) := -(z : ℚ) / Fintype.card I
  refine ⟨⟨fun p => f (A p), (continuous_of_discreteTopology (f := f)).comp hA⟩, ?_, ?_⟩
  · exact ((isCompact_range hA).finite_of_discrete.image f).subset
      (by rintro _ ⟨p,rfl⟩; exact ⟨A p, ⟨p,rfl⟩, rfl⟩)
  intro g h k
  let e : I ≃ I := ⟨act k, act k⁻¹, inv k, fun i => by simpa only [inv_inv] using inv k⁻¹ i⟩
  have key : ∑ i : I, c (g,h,k*r i) = A (g,h) := by
    refine Eq.trans ?_ (Equiv.sum_comp e (fun i => c (g,h,r i)))
    apply sum_congr rfl
    intro i _
    have hi : T (r (e i)) = T (k*r i) := hr _
    simpa only [T, one_mul] using congrFun hi.symm (g,h,1)
  have H := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => hc g h k (r i))
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, key,
    sum_const, card_univ, nsmul_eq_mul, sum_const_zero] at H
  change A (h,k) - A (g*h,k) + A (g,h*k) - A (g,h) + Fintype.card I * c (g,h,k) = 0 at H
  have H' := congrArg (fun z : ℤ => (z : ℚ)) H
  dsimp at H'
  push_cast at H'
  have hn : (Fintype.card I : ℚ) ≠ 0 := by positivity
  change _ = f (A (h,k)) - f (A (g*h,k)) + f (A (g,h*k)) - f (A (g,h))
  unfold f
  field_simp
  linarith

end OrbitAverage

theorem OMA.solution : OMA.R_mo_511945_R1.H2 := by
  intro K _ _ c hc
  let : CompactSpace (absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  exact OrbitAverage.primitive c hc


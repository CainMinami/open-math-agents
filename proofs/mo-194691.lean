import OMAStatements.S_mo_194691

noncomputable section

namespace OMA.P_mo_194691

open OMA.S_mo_194691 Function Set Topology ContinuousMap Set.Icc
open scoped unitInterval

universe u

variable {A B D E : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
  [TopologicalSpace E]

private def hm (K : Type u) [TopologicalSpace K] (f : C(A, B)) :
    Quot (@Homotopic K A _ _) → Quot (@Homotopic K B _ _) :=
  Quot.map f.comp fun _ _ => (Homotopic.refl f).comp

private theorem bij (K : Type u) [TopologicalSpace K] (e : A ≃ₕ B) : Bijective (hm K e.toFun) :=
  bijective_iff_has_inverse.mpr ⟨hm K e.invFun,
    Quot.ind fun v => Quot.sound (e.left_inv.comp (.refl v)),
    Quot.ind fun v => Quot.sound (e.right_inv.comp (.refl v))⟩

private theorem wiff (f : C(A, B)) : WeakEquiv f ↔ ∀ (K : Type u) [TopologicalSpace K],
    CWComplex (univ : Set K) → Bijective (hm K f) := by
  refine forall₃_congr fun K _ _ => ?_
  rw [Bijective, and_comm]
  simp only [Injective, Surjective, Quot.mk_surjective.forall, Quot.mk_surjective.exists, hm,
    Quot.map, Quot.eq, Homotopic.equivalence.eqvGen_iff]

private theorem weak_iff (d : B ≃ₕ D) (f : C(A, B)) (e : E ≃ₕ A) :
    WeakEquiv ((d.toFun.comp f).comp e.toFun) ↔ WeakEquiv f := by
  simp only [wiff]
  refine forall₃_congr fun K _ _ => ?_
  rw [show hm K ((d.toFun.comp f).comp e.toFun) = hm K d.toFun ∘ hm K f ∘ hm K e.toFun from
    funext (Quot.ind fun _ => rfl), (bij K d).of_comp_iff', Bijective.of_comp_iff _ (bij K e)]

private def pathEquiv (p : C(A, I)) (t : I) : PathPullback (const Unit t) p ≃ₕ A where
  toFun := ⟨fun w => w.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩
  invFun := ⟨fun x => ⟨((), x,
    (⟨fun w : A × I => convexComb (p w.1) t w.2, by fun_prop⟩ : C(_, I)).curry x),
    convexComb_zero _ _, convexComb_one _ _⟩, Continuous.subtype_mk (by fun_prop) _⟩
  left_inv := by
    have hv : Continuous fun w : PathPullback (const Unit t) p => w.1 := continuous_subtype_val
    refine ⟨⟨⟨fun z => ⟨((), z.2.1.2.1,
      (⟨fun w : (I × PathPullback (const Unit t) p) × I =>
        convexComb (convexComb (p w.1.2.1.2.1) t w.2) (w.1.2.1.2.2 w.2) w.1.1,
        by fun_prop⟩ : C(_, I)).curry z), by simp [z.2.2.1], by simp [z.2.2.2]⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, fun w => ?_, fun w => ?_⟩⟩
    · exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (ext fun v => convexComb_zero _ _)))
    · exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (ext fun v => convexComb_one _ _)))
  right_inv := .refl _

private def cylEquiv (f : C(A, B)) : Cylinder f ≃ₕ B where
  toFun := ⟨fun w => w.repr.elim (fun z => f z.1) id,
    continuous_coinduced_dom.mpr (continuous_sum_dom.mpr
      ⟨(f.continuous.comp continuous_fst).congr fun z => by
        by_cases h : z.2 = 1 <;> simp [cylinderQuotient, h], continuous_id⟩)⟩
  invFun := ⟨fun b => ⟨.inr b⟩, (continuous_coinduced_rng (f := cylinderQuotient f)).comp continuous_inr⟩
  left_inv := by
    have hq : IsQuotientMap (cylinderQuotient f) := ⟨⟨rfl⟩, fun ⟨w⟩ => by
      rcases w with z | b
      exacts [⟨.inl (z.1, z.2), by simp [cylinderQuotient, z.2.2]⟩, ⟨.inr b, rfl⟩]⟩
    refine ⟨⟨⟨fun z => cylinderQuotient f (z.2.repr.map (fun y => (y.1, convexComb 1 y.2.1 z.1)) id),
      hq.continuous_lift_prod_right ?_⟩, ?_, ?_⟩⟩
    · rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff']
      refine continuous_sum_dom.mpr ⟨?_, hq.continuous.comp (continuous_inr.comp continuous_snd)⟩
      refine (hq.continuous.comp (continuous_inl.comp (by fun_prop :
        Continuous fun p : I × A × I => (p.2.1, convexComb 1 p.2.2 p.1)))).congr fun ⟨s, a, r⟩ => ?_
      change _ = cylinderQuotient f ((cylinderQuotient f (.inl (a, r))).repr.map
        (fun y => (y.1, convexComb 1 y.2.1 s)) id)
      by_cases h : r = 1 <;> simp [cylinderQuotient, h]
    · rintro ⟨z | b⟩
      · simp [cylinderQuotient]
        rfl
      · rfl
    · rintro ⟨z | b⟩
      · simp [cylinderQuotient, z.2.2]
      · rfl
  right_inv := .refl _

private def leftFiber (f : C(A, B)) (t : I) (ht : t ≠ 1) : A ≃ₜ {w // height f w = t} where
  toFun a := ⟨⟨.inl (a, ⟨t, ht⟩)⟩, rfl⟩
  invFun
    | ⟨⟨.inl z⟩, _⟩ => z.1
    | ⟨⟨.inr _⟩, h⟩ => (ht h.symm).elim
  left_inv _ := rfl
  right_inv
    | ⟨⟨.inl _⟩, h⟩ => by subst h; rfl
    | ⟨⟨.inr _⟩, h⟩ => (ht h.symm).elim
  continuous_toFun := by
    refine ((continuous_coinduced_rng.comp (continuous_inl.comp
      (continuous_id.prodMk (continuous_const (y := t))))).congr fun a => ?_).subtype_mk _
    simp [cylinderQuotient, ht]
  continuous_invFun := continuous_def.mpr fun U hU => isOpen_induced_iff.mpr
    ⟨{w | w.repr.elim (fun y => y.1 ∈ U) fun _ => False},
      isOpen_coinduced.mpr (isOpen_sum_iff.mpr ⟨by
        convert hU.prod (isOpen_ne (x := (1 : I))) using 1
        ext ⟨a, s⟩
        by_cases h : s = 1 <;> simp [cylinderQuotient, h], isOpen_empty⟩), by
      ext ⟨⟨_ | _⟩, h⟩
      exacts [Iff.rfl, (ht h.symm).elim]⟩

private def topFiber (f : C(A, B)) : B ≃ₜ {w // height f w = 1} where
  toFun b := ⟨(cylEquiv f).invFun b, rfl⟩
  invFun w := (cylEquiv f).toFun w
  left_inv _ := rfl
  right_inv
    | ⟨⟨.inl z⟩, h⟩ => (z.2.2 h).elim
    | ⟨⟨.inr _⟩, _⟩ => rfl
  continuous_toFun := (cylEquiv f).invFun.continuous.subtype_mk _
  continuous_invFun := (cylEquiv f).toFun.continuous.comp continuous_subtype_val

private theorem fiber (f : C(A, B)) (t : I) (e : E ≃ₕ {w // height f w = t}) :
    WeakEquiv (fiberComparison (height f) t) ↔
      WeakEquiv (((cylEquiv f).toFun.comp ⟨_, continuous_subtype_val⟩).comp e.toFun) :=
  (weak_iff (pathEquiv _ _) _ (.refl _)).symm.trans (weak_iff (cylEquiv f) _ e).symm

end OMA.P_mo_194691

open OMA.S_mo_194691 OMA.P_mo_194691 in
theorem OMA.solution : type_of% @OMA.S_mo_194691.main := by
  intro Y X E B _ _ _ _ a e b p h
  refine ⟨fun hf t => ?_, fun hq => (fiber _ 0 (leftFiber _ 0 zero_ne_one).toHomotopyEquiv).mp (hq 0)⟩
  by_cases ht : t = 1
  · exact ht ▸ (fiber _ 1 (topFiber _).toHomotopyEquiv).mpr
      fun _ _ _ => ⟨fun h => ⟨h, .refl h⟩, fun _ _ h => h⟩
  · exact (fiber _ t (leftFiber _ t ht).toHomotopyEquiv).mpr hf

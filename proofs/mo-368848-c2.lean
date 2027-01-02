import OMAStatements.S_mo_368848_c2

open OMA.S_mo_368848_c2 Filter
namespace UniversalSetModels
variable {A B I : Type} {E : A → A → Prop} {D : B → B → Prop}

private theorem extensional (h : ZFC E) (x y : A)
    (he : ∀ z, E z x ↔ E z y) : x = y := by
  have t := h.2 _ ZFCAxiom.ext (fun i => if i = 0 then x else y)
  simp [impl, iffF, F.eval, Function.update] at t
  exact t (fun z => ⟨(he z).mp, (he z).mpr⟩)

private theorem infiniteDomain (h : ZFC E) : Infinite A := by
  classical
  obtain ⟨a⟩ := h.1
  have empty := h.2 _ ZFCAxiom.empty (fun _ => a)
  simp [someVar, F.eval, Function.update] at empty
  obtain ⟨e, he⟩ := empty
  have single : ∀ x : A, ∃ y, ∀ z, E z y ↔ z = x := by
    intro x
    have t := h.2 _ ZFCAxiom.pair (fun _ => x)
    simp [someVar, iffF, impl, either, F.eval, Function.update] at t
    obtain ⟨y, hy⟩ := t
    exact ⟨y, fun z => ⟨(hy z).1, (hy z).2⟩⟩
  choose f hf using single
  have inj : Function.Injective f := by
    intro x y hxy
    apply (hf y x).mp
    rw [← hxy]
    exact (hf x x).mpr rfl
  constructor
  intro fin
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj e
  apply he x
  rw [← hx]
  exact (hf x x).mpr rfl

private theorem los [Nonempty A] (U : Ultrafilter I) (E : A → A → Prop)
    (p : F) (v : ℕ → I → A) :
    p.eval (Germ.LiftRel (l := (U : Filter I)) E)
      (fun n => (v n : Germ (U : Filter I) A)) ↔
      ∀ᶠ i in U, p.eval E (fun n => v n i) := by
  induction p generalizing v with
  | mem => exact Germ.liftRel_coe
  | eqv => exact Germ.coe_eq
  | neg p ih => simp only [F.eval, ih, Ultrafilter.eventually_not]
  | conj p q ih jh => simp only [F.eval, ih, jh, eventually_and]
  | substVars r p ih => exact ih (v ∘ r)
  | all k p ih =>
    simp only [F.eval]
    have step (f : I → A) :
        p.eval (Germ.LiftRel (l := (U : Filter I)) E)
          (Function.update (fun n => (v n : Germ (U : Filter I) A)) k
            (f : Germ (U : Filter I) A)) ↔
        ∀ᶠ i in U, p.eval E (Function.update (fun n => v n i) k (f i)) := by
      have hv (i : I) : (fun n => Function.update v k f n i) =
          Function.update (fun n => v n i) k (f i) :=
        Function.comp_update (fun g : I → A => g i) v k f
      have hg : (fun n => (Function.update v k f n : Germ (U : Filter I) A)) =
          Function.update (fun n => (v n : Germ (U : Filter I) A)) k
            (f : Germ (U : Filter I) A) :=
        Function.comp_update (fun g : I → A => (g : Germ (U : Filter I) A)) v k f
      simpa only [hg, hv] using ih (Function.update v k f)
    constructor
    · intro h
      let bad := fun i x => ¬ p.eval E (Function.update (fun n => v n i) k x)
      have hh := (step (fun i => Classical.epsilon (bad i))).mp (h _)
      filter_upwards [hh] with i hi x
      by_contra hx
      exact (Classical.epsilon_spec (show ∃ y, bad i y from ⟨x, hx⟩)) hi
    · intro h g
      induction g using Germ.inductionOn with
      | _ f => exact (step f).mpr (h.mono (fun i hi => hi (f i)))

private theorem largeExtension (h : ZFC E) :
    ∃ (B : Type) (D : B → B → Prop) (j : A ↪ B),
      ZFC D ∧ Elementary E D j ∧ ¬ Nonempty (TransEmbedding D E) := by
  classical
  let : Nonempty A := h.1
  let : Infinite A := infiniteDomain h
  let J := Finset (Set A)
  let U : Ultrafilter J := Ultrafilter.of atTop
  let L : Filter J := U
  let P := Germ L A
  let R : P → P → Prop := Germ.LiftRel E
  let j : A ↪ P := ⟨fun a => ((fun _ : J => a) : Germ L A),
    fun _ _ he => (eventually_const.mp (Germ.coe_eq.mp he))⟩
  refine ⟨P, R, j, ⟨⟨j (Classical.arbitrary A)⟩, ?_⟩, ?_, ?_⟩
  · intro p hp v
    have rep (n : ℕ) : ∃ f : J → A, (f : Germ L A) = v n := by
      exact Germ.inductionOn (v n) (fun f => ⟨f, rfl⟩)
    choose w hw using rep
    rw [← funext hw]
    exact (los U E p w).mpr (Eventually.of_forall fun _ => h.2 p hp _)
  · intro p v
    exact (los U E p (fun n _ => v n)).trans eventually_const
  · rintro ⟨t⟩
    let code (s : Finset (Set A)) : (↥s) ↪ A :=
      (Fintype.equivFin (↥s)).toEmbedding.trans
        (Fin.valEmbedding.trans (Infinite.natEmbedding A))
    let f (x : Set A) (s : Finset (Set A)) : A :=
      if hx : x ∈ s then code s ⟨x, hx⟩ else Classical.arbitrary A
    apply Function.cantor_injective (fun x => t.map (f x : Germ L A))
    intro x y he
    have heq : ∀ᶠ s in L, f x s = f y s := Germ.coe_eq.mp (t.map.injective he)
    have big : ∀ᶠ s in L, ({x,y} : Finset (Set A)) ≤ s :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le atTop)
    obtain ⟨s, hs, eq⟩ := (big.and heq).exists
    have hx : x ∈ s := hs (by simp)
    have hy : y ∈ s := hs (by simp)
    simp only [f, dif_pos hx, dif_pos hy] at eq
    exact congrArg Subtype.val ((code s).injective eq)

private theorem rigid (h : ZFC E) (wf : WellFounded E)
    (i : TransEmbedding E D) (j : TransEmbedding D E) (x : A) :
    j.map (i.map x) = x := by
  induction x using wf.induction with
  | h x ih =>
    apply extensional h
    intro z
    constructor
    · intro hz
      obtain ⟨b, rfl⟩ := j.closed z _ hz
      have hb := (j.mem_iff _ _).mp hz
      obtain ⟨a, rfl⟩ := i.closed b _ hb
      have ha := (i.mem_iff _ _).mp hb
      rwa [ih a ha]
    · intro hz
      have ht := (j.mem_iff _ _).mpr ((i.mem_iff _ _).mpr hz)
      rwa [ih z hz] at ht

end UniversalSetModels

open UniversalSetModels
theorem OMA.solution : type_of% @OMA.S_mo_368848_c2.main := by
  intro A E h
  obtain ⟨C, R, k, hc, hk, hn⟩ := largeExtension h
  refine ⟨fun u => hn (u C R hc), ⟨C, R, k, hc, hk, hn⟩, ?_⟩
  intro wf u B D hd wd i b
  obtain ⟨j⟩ := u B D hd wd
  exact ⟨j.map b, j.map.injective (rigid h wf i j _)⟩

import OMAStatements.S_mo_394998_c2

open OMA.S_mo_394998_c2

namespace Principal
variable {I : Type} {S : I → I → Type} (P : PartialComp S)
  (U : Action P) {a b : I} (x : S a b)

lemma formula (t : Trans P U x) {c : I} (h : Ideal P x c)
    (f : S c a) (hf : P.mul f x = h.val) :
    t.val c h = U.act f (eval P U x t) := by
  have e : h = pre P x f ⟨x, P.unit a, P.left x⟩ := Subtype.ext hf.symm
  exact (congrArg (t.val c) e).trans (t.property f _)

lemma inj : Function.Injective (eval P U x) := by
  intro t s e
  apply Subtype.ext
  funext c h
  obtain ⟨f, hf⟩ := h.property
  exact (formula P U x t h f hf).trans
    ((congrArg (U.act f) e).trans (formula P U x s h f hf).symm)

lemma imageEq : Set.range (eval P U x) = {u | Compatible P U x u} := by
  ext u
  constructor
  · rintro ⟨t, rfl⟩ c f g e
    let h : Ideal P x c := ⟨P.mul g x, g, rfl⟩
    exact (formula P U x t h f e).symm.trans (formula P U x t h g rfl)
  · intro hu
    change Compatible P U x u at hu
    let t : ∀ c, Ideal P x c → U.obj c :=
      fun _ h => U.act (Classical.choose h.property) u
    have spec : ∀ c (h : Ideal P x c) (f : S c a), P.mul f x = h.val →
        t c h = U.act f u := by
      intro c h f hf
      exact hu c _ f ((Classical.choose_spec h.property).trans hf.symm)
    have nat : ∀ {c d} (k : S d c) (h : Ideal P x c),
        t d (pre P x k h) = U.act k (t c h) := by
      intro c d k h
      obtain ⟨f, hf⟩ := h.property
      rw [spec c h f hf, ← U.prod]
      exact spec d _ _ ((P.assoc k f x).trans (congrArg (P.mul k) hf))
    exact ⟨⟨t, nat⟩, (spec a ⟨x, P.unit a, P.left x⟩ (P.unit a)
      (P.left x)).trans (U.one a u)⟩

lemma covers : Set.range (U.act x) ⊆ Set.range (eval P U x) := by
  rw [imageEq]
  rintro _ ⟨v, rfl⟩ c f g e
  rw [← U.prod, ← U.prod, e]

end Principal

theorem OMA.solution : type_of% @OMA.S_mo_394998_c2.main := by
  intro I S P U a b x
  refine ⟨Principal.inj P U x, Principal.imageEq P U x, Principal.covers P U x,
    ?_, Principal.inj P U (P.unit a), ?_⟩
  · rintro ⟨y, hy, _⟩
    refine ⟨Principal.inj P U x, fun u => Principal.covers P U x
      (show u ∈ Set.range (U.act x) from ⟨U.act y u, ?_⟩)⟩
    rw [← U.prod, hy, U.one]
  · intro u
    exact Principal.covers P U (P.unit a)
      (show u ∈ Set.range (U.act (P.unit a)) from ⟨u, U.one a u⟩)

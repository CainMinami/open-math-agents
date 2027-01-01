import OMAStatements.S_mo_203703_c2

namespace OMA.S_mo_203703_c2

private theorem complete : CompletePos := by
  intro B
  let L := PartOrd.of { s : ∀ i, B.W i →o B.D i //
    ∀ i j (a : B.A i j) x, B.d a (s i x) = s j (B.w a x) }
  let p : Cone B L :=
    ⟨fun i => ⟨fun x => ⟨fun l => l.val i x, fun _ _ h => h i x⟩,
      fun _ _ h l => (l.val i).mono h⟩, fun i j a x l => l.property i j a x⟩
  refine ⟨L, p, ?_⟩
  intro T
  let forward : (T →o L) → Cone B T := fun f =>
    ⟨fun i => ⟨fun x => (p.val i x).comp f, fun _ _ h t => (p.val i).mono h (f t)⟩,
      fun i j a x t => p.property i j a x (f t)⟩
  let back : Cone B T → (T →o L) := fun s =>
    ⟨fun t => ⟨fun i => ⟨fun x => s.val i x t, fun _ _ h => (s.val i).mono h t⟩,
      fun i j a x => s.property i j a x t⟩, fun _ _ h i x => (s.val i x).mono h⟩
  refine ⟨{ toFun := forward, invFun := back
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := ?_ }, fun _ _ _ _ => rfl⟩
  exact ⟨fun h t i x => h i x t, fun h i x t => h t i x⟩

private theorem square_ext {X Y : Arrow} {f g : Square X Y}
    (hu : f.u = g.u) (hv : f.v = g.v) : f = g := by
  cases f
  cases g
  congr

private theorem products : Products := by
  intro X Y Z
  constructor
  · intro f g h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply square_ext
    · apply OrderHom.ext
      funext z
      exact Prod.ext (congrArg (fun k : Square Z X => k.u z) h₁)
        (congrArg (fun k : Square Z Y => k.u z) h₂)
    · apply OrderHom.ext
      funext z
      exact Prod.ext (congrArg (fun k : Square Z X => k.v z) h₁)
        (congrArg (fun k : Square Z Y => k.v z) h₂)
  · rintro ⟨f, g⟩
    exact ⟨⟨f.u.prod g.u, f.v.prod g.v, fun z => ⟨f.cell z, g.cell z⟩⟩, rfl⟩

private abbrev V := {s : Set Bool // s.Nonempty}

private def emptyTo (P : PartOrd.{0}) : Arrow :=
  ⟨PartOrd.of (Fin 0), P, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

private def diag (P : PartOrd.{0}) : Arrow := ⟨P, P, OrderHom.id⟩

private def point (E : Arrow) (a : E.dom) (b : E.cod) (h : E.map a ≤ b) :
    Square (diag (PartOrd.of Unit)) E :=
  ⟨OrderHom.const _ a, OrderHom.const _ b, fun _ => h⟩

private theorem obstruction : ¬ (∀ X Y : Arrow, HasExponential X Y) := by
  intro allExp
  let X := emptyTo (PartOrd.of Unit)
  let Y := emptyTo (PartOrd.of V)
  let Z := diag (PartOrd.of V)
  obtain ⟨E, ev, universal⟩ := allExp X Y
  let test : Square (tensor Z X) Y :=
    ⟨OrderHom.snd, OrderHom.fst, fun z => Fin.elim0 z.2⟩
  obtain ⟨f, hf⟩ := (universal Z).2 test
  let top : V := ⟨Set.univ, Set.univ_nonempty⟩
  have constant (s : V) : f.u s = f.u top := by
    have h : E.map (f.u s) ≤ f.v top := by
      exact (f.cell s).trans (f.v.mono (show s ≤ top from Set.subset_univ _))
    have eq := (universal (diag (PartOrd.of Unit))).1
      (a₁ := point E (f.u s) (f.v top) h)
      (a₂ := point E (f.u top) (f.v top) (f.cell top))
    refine congrArg (fun k : Square (diag (PartOrd.of Unit)) E => k.u ()) (eq ?_)
    apply square_ext
    · apply OrderHom.ext
      funext z
      exact Fin.elim0 z.2
    · rfl
  let low : V := ev.v (E.map (f.u top), ())
  have below (s : V) : low ≤ s := by
    have he : ev.v (f.v s, ()) = s :=
      congrArg (fun k : Square (tensor Z X) Y => k.v (s, ())) hf
    have hc : E.map (f.u top) ≤ f.v s := by
      rw [← constant s]
      exact f.cell s
    exact (ev.v.mono (show (E.map (f.u top), ()) ≤ (f.v s, ()) from
      ⟨hc, le_rfl⟩)).trans he.le
  obtain ⟨b, hb⟩ := low.property
  have single (c : Bool) : b = c :=
    Set.mem_singleton_iff.mp ((show low.val ⊆ {c} from below ⟨{c}, Set.singleton_nonempty c⟩) hb)
  exact Bool.false_ne_true ((single false).symm.trans (single true))

end OMA.S_mo_203703_c2

open OMA.S_mo_203703_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_203703_c2.main :=
  ⟨complete, fun _ _ _ => ⟨OrderHom.curry, fun _ _ _ => rfl⟩, products, obstruction⟩

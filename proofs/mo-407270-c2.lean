import OMAStatements.S_mo_407270_c2

namespace OMA.S_mo_407270_c2.DG
variable {C : DG} {X Y Z W : C.Obj}

private theorem exact_cls (f g : C.Edge X Y) :
    cls f = cls g ↔ Homotopic f g := by
  refine ⟨fun e => ?_, Quot.sound⟩
  let r : Setoid (C.Edge X Y) := {
    r := Homotopic
    iseqv := by
      constructor
      · intro a
        exact ⟨0, zero_mem _, by simp⟩
      · rintro a b ⟨h, hh, dh⟩
        exact ⟨-h, neg_mem hh, by rw [map_neg, dh, neg_sub]⟩
      · rintro a b c ⟨h, hh, dh⟩ ⟨k, hk, dk⟩
        exact ⟨h+k, add_mem hh hk, by rw [map_add, dh, dk, sub_add_sub_cancel]⟩ }
  exact @Quotient.exact _ r f g e

private theorem post (f f' : C.Edge X Y) (g : C.Edge Y Z) (e : Homotopic f f') :
    cls (join f g) = cls (join f' g) := by
  obtain ⟨h, hh, dh⟩ := e
  apply Quot.sound
  refine ⟨C.mul h g.val, C.graded hh g.property.1, ?_⟩
  rw [C.leibniz _ hh, dh, g.property.2, map_sub]
  simp [join]

private theorem pre (f : C.Edge X Y) (g g' : C.Edge Y Z) (e : Homotopic g g') :
    cls (join f g) = cls (join f g') := by
  obtain ⟨h, hh, dh⟩ := e
  apply Quot.sound
  refine ⟨C.mul f.val h, C.graded f.property.1 hh, ?_⟩
  rw [C.leibniz _ f.property.1, dh, f.property.2, map_sub]
  simp [join]

private def compose : C.H X Y → C.H Y Z → C.H X Z :=
  Quot.lift (fun f => Quot.lift (fun g => cls (join f g)) (pre f)) (by
    intro f f' e
    funext b
    exact Quot.inductionOn b fun g => post f f' g e)

private def ident (X : C.Obj) := cls (stationary (C := C) X)

private theorem ass (a : C.H X Y) (b : C.H Y Z) (c : C.H Z W) :
    compose (compose a b) c = compose a (compose b c) := by
  induction a using Quot.inductionOn with | _ f =>
    induction b using Quot.inductionOn with | _ g =>
      induction c using Quot.inductionOn with | _ h =>
        exact congrArg cls (show join (join f g) h = join f (join g h) from
          Subtype.ext (C.assoc f.val g.val h.val))

@[simp] private theorem lid (a : C.H X Y) : compose (ident X) a = a := by
  induction a using Quot.inductionOn with | _ f =>
    exact congrArg cls (show join (stationary X) f = f from Subtype.ext (C.left f.val))

@[simp] private theorem rid (a : C.H X Y) : compose a (ident Y) = a := by
  induction a using Quot.inductionOn with | _ f =>
    exact congrArg cls (show join f (stationary Y) = f from Subtype.ext (C.right f.val))

private def InvertibleH (a : C.H X Y) : Prop :=
  ∃ b : C.H Y X, compose a b = ident X ∧ compose b a = ident Y

private theorem invert_cls (f : C.Edge X Y) : InvertibleH (cls f) ↔ EquivalenceEdge f := by
  constructor
  · rintro ⟨b, hb⟩
    induction b using Quot.inductionOn with | _ g =>
      exact ⟨g, (exact_cls (join f g) (stationary X)).mp hb.1,
        (exact_cls (join g f) (stationary Y)).mp hb.2⟩
  · rintro ⟨g, h, k⟩
    exact ⟨cls g, (exact_cls _ _).mpr h, (exact_cls _ _).mpr k⟩

private theorem composite {a : C.H X Y} {b : C.H Y Z}
    (ha : InvertibleH a) (hb : InvertibleH b) : InvertibleH (compose a b) := by
  obtain ⟨u, au, ua⟩ := ha
  obtain ⟨v, bv, vb⟩ := hb
  exact ⟨compose v u, by rw [ass, ← ass b, bv, lid, au], by rw [ass, ← ass u, ua, lid, vb]⟩

private theorem invLoop (a : C.Loop X) : InvertibleH a.val := by
  obtain ⟨f, hf, e⟩ := a.property
  rw [← e]
  exact (invert_cls f).mpr hf

private def pack (a : C.H X X) (ha : InvertibleH a) : C.Loop X :=
  ⟨a, by
    induction a using Quot.inductionOn with | _ f =>
      exact ⟨f, (invert_cls f).mp ha, rfl⟩⟩

private theorem loopExt {a b : C.Loop X} : a.val = b.val → a = b := Subtype.ext

private noncomputable instance loopGroup (X : C.Obj) : Group (C.Loop X) where
  mul a b := pack (compose a.val b.val) (composite (invLoop a) (invLoop b))
  one := pack (ident X) ⟨ident X, lid _, lid _⟩
  inv a := pack (invLoop a).choose
    ⟨a.val, (invLoop a).choose_spec.2, (invLoop a).choose_spec.1⟩
  mul_assoc a b c := loopExt (ass a.val b.val c.val)
  one_mul a := loopExt (lid a.val)
  mul_one a := loopExt (rid a.val)
  inv_mul_cancel a := loopExt (invLoop a).choose_spec.2


private def transport (u : C.H X Y) (v : C.H Y X)
    (uv : compose u v = ident X) (vu : compose v u = ident Y) (a : C.Loop X) : C.Loop Y :=
  pack (compose v (compose a.val u))
    (composite ⟨u, vu, uv⟩ (composite (invLoop a) ⟨v, uv, vu⟩))

private theorem undo (u : C.H X Y) (v : C.H Y X)
    (uv : compose u v = ident X) (vu : compose v u = ident Y) (a : C.Loop X) :
    transport v u vu uv (transport u v uv vu a) = a := by
  apply loopExt
  change compose u (compose (compose v (compose a.val u)) v) = a.val
  rw [ass v, ass a.val, uv, rid, ← ass, uv, lid]

private def changePoint (u : C.H X Y) (v : C.H Y X)
    (uv : compose u v = ident X) (vu : compose v u = ident Y) : C.Loop X ≃* C.Loop Y where
  toFun := transport u v uv vu
  invFun := transport v u vu uv
  left_inv := undo u v uv vu
  right_inv := undo v u vu uv
  map_mul' a b := by
    apply loopExt
    change compose v (compose (compose a.val b.val) u) =
      compose (compose v (compose a.val u)) (compose v (compose b.val u))
    simp only [ass]
    rw [← ass u v, uv, lid]

private theorem square_iff (u : C.H X Y) (v : C.H Y X)
    (uv : compose u v = ident X) (vu : compose v u = ident Y) (a : C.Loop X) (b : C.Loop Y) :
    changePoint u v uv vu a = b ↔ compose a.val u = compose u b.val := by
  constructor
  · rintro rfl
    change compose a.val u = compose u (compose v (compose a.val u))
    rw [← ass, uv, lid]
  · intro h
    apply loopExt
    change compose v (compose a.val u) = b.val
    rw [h, ← ass, vu, lid]

end OMA.S_mo_407270_c2.DG

open OMA.S_mo_407270_c2 OMA.S_mo_407270_c2.DG

theorem OMA.solution : type_of% @OMA.S_mo_407270_c2.main := by
  intro C
  refine ⟨fun f g => exact_cls f g, loopGroup, ?_, ?_⟩
  · intro X f g k hf hg hk
    rw [show Triangle f g k ↔ cls (join f g) = cls k from (exact_cls _ _).symm]
    exact ⟨fun h => congrArg (fun a : C.Loop X => a.val) h, fun h => loopExt h⟩
  · intro X Y u hu
    obtain ⟨v, uv, vu⟩ := (invert_cls u).mpr hu
    refine ⟨changePoint (cls u) v uv vu, ?_⟩
    intro f g hf hg
    exact (square_iff _ _ uv vu (loop f hf) (loop g hg)).trans (exact_cls _ _)

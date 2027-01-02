import OMAStatements.S_mo_298447_c2

open OMA.S_mo_298447_c2

theorem OMA.solution : type_of% @OMA.S_mo_298447_c2.main := by
  intro k V _ _ _ A
  have dl (x y z : V) : br A x (A.L y z) =
      A.L (br A x y) z + A.L y (br A x z) := by
    simp only [br, map_sub, LinearMap.sub_apply, A.c, A.a, A.b]
    abel
  have dr (x y z : V) : br A x (A.R y z) =
      A.R (br A x y) z + A.R y (br A x z) := by
    simp only [br, map_sub, LinearMap.sub_apply, A.c, A.d, A.e]
    abel
  let g : V →ₗ[k] V →ₗ[k] V := A.R - A.L.flip
  let ad := g.codRestrict (Der A) (fun x => ⟨dl x, dr x⟩)
  have lb (x y z : V) : br A x (br A y z) =
      br A (br A x y) z + br A y (br A x z) := by
    change g x (A.R y z - A.L z y) = _
    rw [map_sub]
    change br A x (A.R y z) - br A x (A.L z y) = _
    rw [dr, dl]
    unfold br
    abel
  refine ⟨?_, ?_, lb, ad, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro f B
    constructor
    · rintro ⟨l,r⟩ t
      induction t with
      | leaf => rfl
      | left s t i j => simp only [eval, l, i, j]
      | right s t i j => simp only [eval, r, i, j]
    · intro h
      exact ⟨fun x y => h (.left (.leaf x) (.leaf y)),
        fun x y => h (.right (.leaf x) (.leaf y))⟩
  · intro f s hs
    constructor
    · rintro ⟨B,l,r⟩ x x' y y' hx hy
      simp only [l, r, hx, hy, and_self]
    · intro h
      let liftOp (m : V →ₗ[k] V →ₗ[k] V) :
          Der A →ₗ[k] Der A →ₗ[k] Der A :=
        { toFun := fun u => f.comp ((m (s u)).comp s)
          map_add' := by
            intro u v
            apply LinearMap.ext
            intro w
            simp
          map_smul' := by
            intro c u
            apply LinearMap.ext
            intro w
            simp }
      let L := liftOp A.L
      let R := liftOp A.R
      have l (x y) : L (f x) (f y) = f (A.L x y) :=
        (h _ _ _ _ (hs x) (hs y)).1
      have r (x y) : R (f x) (f y) = f (A.R x y) :=
        (h _ _ _ _ (hs x) (hs y)).2
      have outer (x y : V) := h _ _ _ _ (hs x) (show f y = f y from rfl)
      have inner (x y : V) := h _ _ _ _ (show f x = f x from rfl) (hs y)
      refine ⟨⟨L,R,?_,?_,?_,?_,?_⟩, fun x y => (l x y).symm, fun x y => (r x y).symm⟩
      all_goals
        intro x y z
        simp only [L, R, liftOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          fun a b => (outer a b).1, fun a b => (outer a b).2,
          fun a b => (inner a b).1, fun a b => (inner a b).2,
          A.a, A.b, A.c, A.d, A.e]
  · intro x y
    apply LinearMap.ext
    intro z
    exact eq_sub_of_add_eq (lb x y z).symm
  · rintro ⟨x,y,h⟩ he
    apply h
    apply sub_eq_zero.mp
    change (ad x).val y = 0
    rw [he]
    rfl
  · rintro ⟨e,he⟩ ⟨x,y,h⟩ B hp
    have hz : ad e = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      exact sub_eq_zero.mpr ((he z).1.trans (he z).2.symm)
    apply h
    apply sub_eq_zero.mp
    have hx := hp.2 e x
    rw [(he x).1, hz, map_zero, LinearMap.zero_apply] at hx
    change (ad x).val y = 0
    rw [hx]
    rfl

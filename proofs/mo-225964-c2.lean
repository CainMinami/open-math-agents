import OMAStatements.S_mo_225964_c2

open OMA.S_mo_225964_c2

private theorem realize {G : Type} [Group G] (K : Subgroup G) :
    ∃ f g : G →* Equiv.Perm (G × Bool),
      Function.Injective f ∧ Function.Injective g ∧ f.eqLocus g = K := by
  classical
  let f : G →* Equiv.Perm (G × Bool) := MonoidHom.mk'
    (fun a => (Equiv.mulLeft a).prodCongr (Equiv.refl Bool)) (by
      intro a b
      apply Equiv.Perm.ext
      rintro ⟨x,t⟩
      exact Prod.ext (mul_assoc a b x) rfl)
  have hf : Function.Injective f := by
    intro a b h
    have e : a * 1 = b * 1 := congrArg (fun p : Equiv.Perm (G × Bool) =>
      (p (1,false)).1) h
    simpa using e
  let flip : G × Bool → G × Bool := fun p =>
    (p.1, if p.1 ∈ K then !p.2 else p.2)
  have hi : Function.Involutive flip := by
    rintro ⟨x,t⟩
    by_cases hx : x ∈ K <;> simp [flip,hx]
  let s : Equiv.Perm (G × Bool) := ⟨flip,flip,hi,hi⟩
  let g := (MulAut.conj s).toMonoidHom.comp f
  refine ⟨f,g,hf,(MulAut.conj s).injective.comp hf,?_⟩
  ext a
  change f a = s * f a * s⁻¹ ↔ a ∈ K
  rw [eq_mul_inv_iff_mul_eq]
  constructor
  · intro h
    have e := DFunLike.congr_fun h (1,false)
    change (a * 1, if (1 : G) ∈ K then !false else false) =
      (a * 1, if a * 1 ∈ K then !false else false) at e
    by_contra ha
    simp [ha] at e
  · intro ha
    apply Equiv.Perm.ext
    rintro ⟨x,t⟩
    change (a * x, if x ∈ K then !t else t) =
      (a * x, if a * x ∈ K then !t else t)
    rw [K.mul_mem_cancel_left ha]

theorem OMA.solution : type_of% @OMA.S_mo_225964_c2.main := by
  classical
  intro G inst
  refine ⟨?_, realize⟩
  intro H instH f g
  let d := ontoDefect f g
  have sur : Function.Surjective d := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let K := f.eqLocus g
  have fibers (x y : G) : (x : G ⧸ K) = (y : G ⧸ K) ↔ d x = d y := by
    rw [QuotientGroup.eq, Subtype.ext_iff]
    change f (x⁻¹ * y) = g (x⁻¹ * y) ↔ f x * (g x)⁻¹ = f y * (g y)⁻¹
    rw [map_mul,map_mul,map_inv,map_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,
      eq_mul_inv_iff_mul_eq,eq_comm]
  constructor
  · intro hn
    let _ : K.Normal := hn
    let q := QuotientGroup.mk' K
    let u := q ∘ Function.surjInv sur
    have ud (x : G) : u (d x) = q x :=
      (fibers _ _).mpr (Function.surjInv_eq sur _)
    have bij : Function.Bijective u := by
      constructor
      · intro a b
        obtain ⟨x,rfl⟩ := sur a
        obtain ⟨y,rfl⟩ := sur b
        rw [ud,ud]
        exact (fibers x y).mp
      · intro a
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K a
        exact ⟨d x,ud x⟩
    let e := Equiv.ofBijective u bij
    let m := e.group
    have hm (x y : G) : d (x*y) = d x * d y := by
      apply e.injective
      change u (d (x*y)) = e (e.symm (u (d x) * u (d y)))
      rw [Equiv.apply_symm_apply,ud,ud,ud,map_mul]
    refine ⟨m,hm,?_⟩
    intro n hn'
    apply Group.ext
    funext a b
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    exact (hn' x y).symm.trans (hm x y)
  · rintro ⟨m,hm,_⟩
    let _ := m
    let p := MonoidHom.mk' d hm
    have he : f.eqLocus g = p.ker := by
      ext x
      change f x = g x ↔ p x = 1
      rw [← map_one p, Subtype.ext_iff]
      change f x = g x ↔ f x * (g x)⁻¹ = f 1 * (g 1)⁻¹
      simp [mul_inv_eq_one]
    rw [he]
    infer_instance

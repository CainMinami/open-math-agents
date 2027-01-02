import OMAStatements.S_mo_202757_c2

open LinearMap Module
namespace OMA.S_mo_202757_c2

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private lemma injZero {f : V →ₗ[K] W} (h : ∀ x, f x = 0 → x = 0) :
    Function.Injective f := by
  intro x y he
  exact sub_eq_zero.mp (h _ (by rw [map_sub, he, sub_self]))

private lemma splitOff [FiniteDimensional K V] (S R : Submodule K V) :
    ∃ L : Submodule K V, L ≤ S ∧ Disjoint R L ∧ (S ⊓ R) ⊔ L = S ∧
      finrank K L = finrank K S - finrank K (S ⊓ R : Submodule K V) := by
  obtain ⟨L, h, e⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : S ⊓ R ≤ S)
  have hl : L ≤ S := le_sup_right.trans_eq e
  refine ⟨L, hl, Submodule.disjoint_def.mpr (fun x hx hy =>
    Submodule.disjoint_def.mp h x ⟨hl hy, hx⟩ hy), e, ?_⟩
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ R) L
  rw [e, h.eq_bot, finrank_bot, add_zero] at ht
  omega

private lemma glue (R L : Submodule K V) (hd : Disjoint R L)
    (a : V →ₗ[K] W) (b : L →ₗ[K] W) :
    ∃ g : V →ₗ[K] W, (∀ x ∈ R, g x = a x) ∧ ∀ x : L, g x = b x := by
  let j := R.subtype.coprod L.subtype
  have hj : Function.Injective j := by
    apply injZero
    rintro ⟨x,y⟩ h
    change (x : V) + (y : V) = 0 at h
    have hx := Submodule.disjoint_def.mp hd x x.property
      (show (x : V) ∈ L by rw [eq_neg_of_add_eq_zero_left h]; exact L.neg_mem y.property)
    rw [hx, zero_add] at h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext h)
  obtain ⟨t, ht⟩ := j.exists_leftInverse_of_injective (ker_eq_bot.mpr hj)
  have ht' (x : R × L) : t (j x) = x := LinearMap.congr_fun ht x
  let u := (a.comp R.subtype).coprod b
  refine ⟨u.comp t, ?_, ?_⟩
  · intro x hx
    simpa [j, u] using congrArg u (ht' (⟨x,hx⟩, 0))
  · intro y
    simpa [j, u] using congrArg u (ht' (0, y))

variable [FiniteDimensional K V] [FiniteDimensional K W]

/- Lift a prescribed map on the image of d, retaining injectivity on the
part of the kernel fixed by r. The two choices of r are handled separately. -/
private lemma liftPart (d r : Module.End K V) (d' r' : Module.End K W)
    (a : V →ₗ[K] W)
    (hi : ∀ x ∈ range d, a x = 0 → x = 0)
    (hm : ∀ x ∈ range d, a x ∈ range d')
    (hd : ∀ x ∈ range d, d' (a x) = a (d x))
    (hr : ∀ x ∈ range d, r' (a x) = a (r x))
    (he : isolated d r = isolated d' r') :
    ∃ g : V →ₗ[K] W, (∀ x ∈ range d, g x = a x) ∧
      (∀ x, d' (g x) = a (d x)) ∧
      ∀ x, d x = 0 → r x = x → r' (g x) = g x ∧ (g x = 0 → x = 0) := by
  let S := ker d ⊓ ker (1 - r)
  let T := ker d' ⊓ ker (1 - r')
  obtain ⟨L, hl, dl, sl, el⟩ := splitOff S (range d)
  obtain ⟨M, ht, dt, _, et⟩ := splitOff T (range d')
  let b := LinearEquiv.ofFinrankEq L M (el.trans (he.trans et.symm))
  obtain ⟨u, hu, hb⟩ := glue _ _ dl a (M.subtype.comp b.toLinearMap)
  have aux (y : L) : u y ∈ M := by rw [hb]; exact (b y).property
  let c := a.comp d - d'.comp u
  have hc (x) : c x ∈ range d' :=
    (range d').sub_mem (hm _ (mem_range_self d x)) (mem_range_self d' _)
  obtain ⟨t, ht'⟩ := d'.rangeRestrict.exists_rightInverse_of_surjective d'.range_rangeRestrict
  let g := u + t.comp (c.codRestrict _ hc)
  have hg (x) (h : d' (u x) = a (d x)) : g x = u x := by
    have hz : c.codRestrict _ hc x = 0 := Subtype.ext (sub_eq_zero.mpr h.symm)
    simp only [g, LinearMap.add_apply, comp_apply, hz, map_zero, add_zero]
  have gr (x) (hx : x ∈ range d) : g x = a x := by
    rw [hg x (by rw [hu x hx, hd x hx]), hu x hx]
  refine ⟨g, gr, ?_, ?_⟩
  · intro x
    have eq : d' (t (c.codRestrict _ hc x)) = c x :=
      congrArg Subtype.val (LinearMap.congr_fun ht' (c.codRestrict _ hc x))
    change d' (u x + t (c.codRestrict _ hc x)) = _
    rw [map_add, eq]
    simp only [c, LinearMap.sub_apply, comp_apply]
    abel
  · intro x hx rx
    have hs : x ∈ S := ⟨hx, sub_eq_zero.mpr rx.symm⟩
    rw [← sl] at hs
    obtain ⟨v, ⟨hv, hvr⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hs
    have rv : r v = v := (sub_eq_zero.mp (show v - r v = 0 from hv.2)).symm
    have dw : d w = 0 := (hl hw).1
    have uw := aux ⟨w,hw⟩
    have tw : u w ∈ T := ht uw
    have gw : g w = u w := hg w (by rw [dw, map_zero]; exact tw.1)
    have rw' : r' (u w) = u w := (sub_eq_zero.mp (show u w - r' (u w) = 0 from tw.2)).symm
    rw [map_add, gr v hvr, gw]
    constructor
    · rw [map_add, hr v hvr, rv, rw']
    · intro h
      have av := Submodule.disjoint_def.mp dt (a v) (hm v hvr)
        (show a v ∈ M by rw [eq_neg_of_add_eq_zero_left h]; exact M.neg_mem uw)
      rw [av, zero_add] at h
      have bw : b ⟨w,hw⟩ = 0 := Subtype.ext ((hb ⟨w,hw⟩).symm.trans h)
      have wz : w = 0 := congrArg Subtype.val (b.injective (bw.trans (map_zero b).symm))
      rw [hi v hvr av, wz, add_zero]


variable {X Y : Pair K}

private lemma finishIso (g : X.V →ₗ[K] Y.V) (h : finrank K X.V = finrank K Y.V)
    (hi : Function.Injective g) (hp : ∀ x, g (X.p x) = Y.p (g x))
    (hq : ∀ x, g (X.q x) = Y.q (g x)) : simultaneous X Y :=
  ⟨LinearEquiv.ofBijective g ⟨hi,
    (injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩, hp, hq⟩

private lemma dp (X : Pair K) (x : X.V) :
    X.diff (X.p x) = X.diff x - X.q (X.diff x) := by
  simp only [Pair.diff, LinearMap.sub_apply, map_sub, X.hp, X.hq]
  abel

private lemma liftCut (h : layer X Y) (s : simultaneous X.cut Y.cut) :
    simultaneous X Y := by
  obtain ⟨_, _, dim, e₁, e₂⟩ := h
  obtain ⟨e, ep, eq⟩ := s
  let f : range X.diff →ₗ[K] range Y.diff := e.toLinearMap
  obtain ⟨a, ha⟩ := ((range Y.diff).subtype.comp f).exists_extend
  have ae (x : range X.diff) : a x = (f x : Y.V) := LinearMap.congr_fun ha x
  have hi (x) (hx : x ∈ range X.diff) (hz : a x = 0) : x = 0 := by
    have hf : f ⟨x,hx⟩ = 0 := Subtype.ext ((ae ⟨x,hx⟩).symm.trans hz)
    exact congrArg (fun z : range X.diff => (z : X.V))
      (show (⟨x,hx⟩ : range X.diff) = 0 from e.injective (hf.trans (map_zero e).symm))
  have hm (x) (hx : x ∈ range X.diff) : a x ∈ range Y.diff :=
    (ae ⟨x,hx⟩).symm ▸ (f ⟨x,hx⟩).property
  have ap (x) (hx : x ∈ range X.diff) : Y.p (a x) = a (X.p x) := by
    let z : range X.diff := ⟨x,hx⟩
    exact (congrArg Y.p (ae z)).trans
      ((congrArg (fun t : range Y.diff => (t : Y.V)) (ep z).symm).trans (ae (X.cut.p z)).symm)
  have aq (x) (hx : x ∈ range X.diff) : Y.q (a x) = a (X.q x) := by
    let z : range X.diff := ⟨x,hx⟩
    exact (congrArg Y.q (ae z)).trans
      ((congrArg (fun t : range Y.diff => (t : Y.V)) (eq z).symm).trans (ae (X.cut.q z)).symm)
  have ad (x) (hx : x ∈ range X.diff) : Y.diff (a x) = a (X.diff x) := by
    simp only [Pair.diff, LinearMap.sub_apply, map_sub, ap x hx, aq x hx]
  obtain ⟨u, gu, du, iu⟩ := liftPart _ _ _ _ a hi hm ad ap e₁
  obtain ⟨v, gv, dv, iv⟩ := liftPart _ (1 - X.p) _ (1 - Y.p) a hi hm ad
    (fun x hx => by simp [ap x hx]) e₂
  let g := (Y.p.comp (u.comp X.p)) + (1 - Y.p).comp (v.comp (1 - X.p))
  have gp (x) : g (X.p x) = Y.p (g x) := by
    simp [g, X.hp, Y.hp]
  have gd (x) : Y.diff (g x) = a (X.diff x) := by
    have pd (z) : Y.diff (Y.p (u z)) = a (X.diff (X.p z)) := by
      rw [dp, du, aq _ (mem_range_self _ _), dp, map_sub]
    have pd' (z) : Y.diff (Y.p (v z)) = a (X.diff (X.p z)) := by
      rw [dp, dv, aq _ (mem_range_self _ _), dp, map_sub]
    simp only [g, LinearMap.add_apply, comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_add, map_sub,
      pd, pd', dv, X.hp, sub_self, sub_zero]
    abel
  have ga (x) (hx : x ∈ range X.diff) : g x = a x := by
    have px : X.p x ∈ range X.diff := (X.cut.p ⟨x,hx⟩).property
    -- Both lifts agree with a on the image.
    simp only [g, LinearMap.add_apply, comp_apply, LinearMap.sub_apply, Module.End.one_apply,
      gu _ px, gv _ hx, gv _ px, ap _ px, map_sub, X.hp, ap x hx]
    abel
  refine finishIso g dim ?_ gp ?_
  · apply injZero
    intro x hx
    have dx := hi _ (mem_range_self X.diff x) (by rw [← gd, hx, map_zero])
    have dpx : X.diff (X.p x) = 0 := by rw [dp, dx, map_zero, sub_zero]
    obtain ⟨eu, zu⟩ := iu _ dpx (X.hp x)
    obtain ⟨ev, zv⟩ := iv (x - X.p x) (by rw [map_sub, dx, dpx, sub_zero])
      (by simp [X.hp])
    have ux : u (X.p x) = 0 := by
      have hpx := (gp x).trans (by rw [hx, map_zero])
      simpa [g, X.hp, eu] using hpx
    have vx : v (x - X.p x) = 0 := by
      rw [← ev]
      simpa only [g, LinearMap.add_apply, comp_apply, LinearMap.sub_apply, Module.End.one_apply, ux, map_zero, zero_add] using hx
    exact (sub_eq_zero.mp (zv vx)).trans (zu ux)
  · intro x
    have H : Y.diff (g x) = g (X.diff x) := (gd x).trans (ga _ (mem_range_self _ _)).symm
    simp only [Pair.diff, LinearMap.sub_apply, map_sub, gp] at H
    exact (sub_right_inj.mp H).symm

/- In the regular case the two coordinates P x and P Q x separate points. -/
private lemma coord (h : regular X) (x : X.V) (hp : X.p x = 0)
    (hpq : X.p (X.q x) = 0) : x = 0 := by
  have qz : X.q x = 0 := h.2 (by
    change X.p (X.q x) - (X.q x - X.q (X.q x)) = X.p 0 - (0 - X.q 0)
    simp [hpq, X.hq])
  exact h.1 (by simp [Pair.diff, hp, qz])

private lemma qOnP (h : regular X) (x : X.V) (hp : X.p x = x)
    (hz : X.p (X.q x) = 0) : x = 0 := by
  have qz : X.q x = 0 := h.2 (by
    change X.p (X.q x) - (X.q x - X.q (X.q x)) = X.p 0 - (0 - X.q 0)
    simp [hz, X.hq])
  apply h.2
  change X.p x - (x - X.q x) = X.p 0 - (0 - X.q 0)
  simp [hp, qz]

private lemma regularIso (h : regular X) (e : X.V ≃ₗ[K] Y.V)
    (he : ∀ x, e (X.p (X.q (X.p x))) = Y.p (Y.q (Y.p (e x)))) :
    simultaneous X Y := by
  let a := Y.p.comp e.toLinearMap
  have pa (x) : Y.p (a x) = a x := Y.hp _
  have pqa (x) : Y.p (Y.q (a x)) = a (X.p (X.q (X.p x))) := by
    change Y.p (Y.q (Y.p (e x))) = Y.p (e (X.p (X.q (X.p x))))
    rw [he, Y.hp]
  have ia (x) (px : X.p x = x) (ax : a x = 0) : x = 0 := by
    apply qOnP h x px
    apply e.injective
    change Y.p (e x) = 0 at ax
    have hx := he x
    rw [px, ax, map_zero, map_zero] at hx
    exact hx.trans (map_zero e).symm
  let t := X.p.comp X.q
  let g := a.comp (t.comp (X.p.comp (1 - X.q))) +
    Y.q.comp (a.comp (t.comp (1 - X.p)))
  have ge (x) : g x = a (X.p (X.q (X.p (x - X.q x)))) +
      Y.q (a (X.p (X.q (x - X.p x)))) := rfl
  have gp (x) : g (X.p x) = Y.p (g x) := by
    simp only [ge, map_sub, map_add, pa, pqa, X.hp]
    abel
  have gq (x) : g (X.q x) = Y.q (g x) := by
    simp only [ge, map_sub, map_add, Y.hq, X.hq]
    abel
  have first (x) (hx : g x = 0) : X.p x = 0 := by
    have gz := (gp x).trans (by rw [hx, map_zero])
    rw [ge, X.hp, sub_self, map_zero, map_zero, map_zero, map_zero, add_zero] at gz
    have hz := ia _ (X.hp _) gz
    have hz' := qOnP h _ (X.hp _) hz
    rw [map_sub, X.hp] at hz'
    have fx : X.p x = X.q (X.p x) := h.1 (by
      change X.p (X.p x) - X.q (X.p x) = X.p (X.q (X.p x)) - X.q (X.q (X.p x))
      rw [X.hp, X.hq, ← sub_eq_zero.mp hz'])
    apply h.1
    rw [map_zero]
    exact sub_eq_zero.mpr ((X.hp x).trans fx)
  refine finishIso g e.finrank_eq (injZero ?_) gp gq
  intro x hx
  exact coord h x (first x hx) (first _ ((gq x).trans (by rw [hx, map_zero])))

omit [FiniteDimensional K V] [FiniteDimensional K W] in
private lemma mapEq (e : V ≃ₗ[K] W) (R : Submodule K V) (S : Submodule K W)
    (h : ∀ x, x ∈ R ↔ e x ∈ S) : R.map e.toLinearMap = S := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨u, hu, he⟩
    exact (h x).mp (e.injective he ▸ hu)
  · exact fun hx => ⟨x, (h x).mpr hx, rfl⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
private lemma rangeIff (d : Module.End K V) (d' : Module.End K W)
    (e : V ≃ₗ[K] W) (he : ∀ x, e (d x) = d' (e x)) (x) :
    x ∈ range d ↔ e x ∈ range d' := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨e u, (he u).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨u, rfl⟩ := e.surjective y
    exact ⟨u, e.injective ((he u).trans hy)⟩

private lemma isoCount (d r : Module.End K V) (d' r' : Module.End K W)
    (e : V ≃ₗ[K] W) (hd : ∀ x, e (d x) = d' (e x)) (hr : ∀ x, e (r x) = r' (e x)) :
    isolated d r = isolated d' r' := by
  let S := ker d ⊓ ker (1-r)
  let T := ker d' ⊓ ker (1-r')
  have st (x) : x ∈ S ↔ e x ∈ T := by
    simp only [S, T, Submodule.mem_inf, mem_ker, LinearMap.sub_apply,
      Module.End.one_apply, ← hd, ← hr, ← map_sub, map_eq_zero_iff e e.injective]
  have st' (x) : x ∈ S ⊓ range d ↔ e x ∈ T ⊓ range d' :=
    and_congr (st x) (rangeIff d d' e hd x)
  exact congrArg₂ Nat.sub (e.ofSubmodules _ _ (mapEq e S T st)).finrank_eq
    (e.ofSubmodules _ _ (mapEq e _ _ st')).finrank_eq

private lemma flipIso : simultaneous X Y ↔ simultaneous X.flip Y.flip := by
  constructor
  · rintro ⟨e, hp, hq⟩
    refine ⟨e, hp, ?_⟩
    change ∀ x : X.V, e (x - X.q x) = e x - Y.q (e x)
    intro x
    rw [map_sub, hq]
  · rintro ⟨e, hp, hq⟩
    let u : X.V ≃ₗ[K] Y.V := e
    change ∀ x : X.V, u (x - X.q x) = u x - Y.q (u x) at hq
    refine ⟨u, hp, ?_⟩
    intro x
    have hx := hq x
    rw [map_sub] at hx
    exact sub_right_inj.mp hx

private lemma diffInj (s : simultaneous X Y) :
    Function.Injective X.diff ↔ Function.Injective Y.diff := by
  obtain ⟨e, hp, hq⟩ := s
  have hd (x) : e (X.diff x) = Y.diff (e x) := by simp [Pair.diff, hp, hq]
  constructor
  · intro hi y z h
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [← hd, ← hd] at h
    exact congrArg e (hi (e.injective h))
  · intro hi x w h
    exact e.injective (hi (by rw [← hd, ← hd, h]))

private lemma descend (s : simultaneous X Y) (h : ¬ Function.Injective X.diff) :
    layer X Y ∧ simultaneous X.cut Y.cut ∧ finrank K X.cut.V < finrank K X.V := by
  have hn := mt (diffInj s).mpr h
  obtain ⟨e, hp, hq⟩ := s
  have hd (x) : e (X.diff x) = Y.diff (e x) := by simp [Pair.diff, hp, hq]
  refine ⟨⟨h, hn, e.finrank_eq, isoCount _ _ _ _ e hd hp,
    isoCount _ (1-X.p) _ (1-Y.p) e hd (by intro x; simp [hp])⟩, ?_, ?_⟩
  · let t := e.ofSubmodules _ _ (mapEq e _ _ (rangeIff _ _ e hd))
    exact ⟨t, fun x : range X.diff => Subtype.ext (hp x),
      fun x : range X.diff => Subtype.ext (hq x)⟩
  · change finrank K (range X.diff) < finrank K X.V
    have ht := X.diff.finrank_range_add_finrank_ker
    have hz : finrank K (ker X.diff) ≠ 0 :=
      fun eq => h (ker_eq_bot.mp (Submodule.finrank_eq_zero.mp eq))
    omega

private lemma forward (n : ℕ) (s : simultaneous X Y) (hn : finrank K X.V < n) :
    compareData n X Y := by
  induction n generalizing X Y with
  | zero => omega
  | succ n ih =>
    rw [compareData]
    by_cases hx : Function.Injective X.diff
    · have hy := (diffInj s).mp hx
      have sf := flipIso.mp s
      by_cases hf : Function.Injective X.flip.diff
      · have hyf := (diffInj sf).mp hf
        obtain ⟨e,hp,hq⟩ := s
        exact Or.inl ⟨⟨hx,hf⟩, ⟨hy,hyf⟩, e, fun x => by rw [hp, hq, hp]⟩
      · obtain ⟨hl, sc, hc⟩ := descend sf hf
        change finrank K X.flip.cut.V < finrank K X.V at hc
        exact Or.inr (Or.inr ⟨hx, hy, hl, ih sc (by omega)⟩)
    · obtain ⟨hl, sc, hc⟩ := descend s hx
      exact Or.inr (Or.inl ⟨hl, ih sc (by omega)⟩)

private lemma backward (n : ℕ) (h : compareData n X Y) : simultaneous X Y := by
  induction n generalizing X Y with
  | zero => simp [compareData] at h
  | succ n ih =>
    rw [compareData] at h
    rcases h with ⟨hx, _, e, he⟩ | ⟨hl, hc⟩ | ⟨_, _, hl, hc⟩
    · exact regularIso hx e he
    · exact liftCut hl (ih hc)
    · exact flipIso.mpr (liftCut hl (ih hc))

end OMA.S_mo_202757_c2

open OMA.S_mo_202757_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_202757_c2.main := by
  intro K _ X Y
  exact ⟨fun s => forward _ s (Nat.lt_succ_self _), backward _⟩

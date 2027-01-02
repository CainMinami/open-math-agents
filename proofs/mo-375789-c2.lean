import OMAStatements.S_mo_375789_c2

open OMA.S_mo_375789_c2

namespace MacdonaldIndex

variable {G W I : Type} [Group G] [Group W] {M : CoxeterMatrix I}
  {cs : CoxeterSystem M W} {B : Subgroup G} {rep : W → G}

omit [Group W] in
private theorem translate {w : W} {x y : G ⧸ B}
    (h : position B rep w x y) (a : G) : position B rep w (a • x) (a • y) := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨a * g, (mul_smul _ _ _).symm, (mul_smul _ _ _).symm⟩

private theorem step (D : IwahoriData B cs rep) (i : I) (w : W)
    (hlt : cs.length w < cs.length (cs.simple i * w)) :
    q B rep (cs.simple i * w) = q B rep (cs.simple i) * q B rep w := by
  let s := cs.simple i
  let o : G ⧸ B := ↑(1 : G)
  have trans : ∀ x : G ⧸ B, ∃ g : G, g • o = x := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g, ?_⟩
    change (↑(g * 1) : G ⧸ B) = ↑g
    rw [mul_one]
  choose a ha using trans
  have next (x : cells B rep s) (y : cells B rep w) :
      position B rep w x.val (a x.val • y.val) := by
    have h : position B rep w (a x.val • o) (a x.val • y.val) :=
      translate y.property (a x.val)
    rwa [ha] at h
  let f : cells B rep s × cells B rep w → cells B rep (s * w) :=
    fun p => ⟨a p.1.val • p.2.val, (D.product i w hlt o _).mpr
      ⟨p.1.val, p.1.property, next p.1 p.2⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ he
    have e : a x.val • y.val = a x'.val • y'.val := congrArg Subtype.val he
    -- 若两个中间室不同，则从第一个经第二个到终点给出 sw，与原来的 w 冲突。
    have same : x = x' := by
      rcases D.panel i x.property x'.property with h | h
      · exact Subtype.ext h
      · have hw := next x y
        rw [e] at hw
        have hsw := (D.product i w hlt x.val _).mpr ⟨x'.val, h, next x' y'⟩
        exact absurd (congrArg cs.length (D.separate hw hsw)) (ne_of_lt hlt)
    subst x'
    have ey : y = y' := Subtype.ext (by
      simpa using congrArg (fun z : G ⧸ B => (a x.val)⁻¹ • z) e)
    rw [ey]
  have surj : Function.Surjective f := by
    intro z
    obtain ⟨x, hx, hz⟩ := (D.product i w hlt o z.val).mp z.property
    have hy := translate hz (a x)⁻¹
    have ho : (a x)⁻¹ • x = o := by
      simpa using (congrArg (fun t : G ⧸ B => (a x)⁻¹ • t) (ha x)).symm
    rw [ho] at hy
    refine ⟨(⟨x, hx⟩, ⟨(a x)⁻¹ • z.val, hy⟩), Subtype.ext ?_⟩
    exact smul_inv_smul (a x) z.val
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)).symm.trans (Nat.card_prod _ _)

private theorem base (D : IwahoriData B cs rep) : q B rep 1 = 1 := by
  let o : G ⧸ B := ↑(1 : G)
  have h : position B rep 1 o o := by
    refine ⟨1, (one_smul G o).symm, ?_⟩
    rw [D.unit_rep, one_smul]
  let e : cells B rep 1 := ⟨o, h⟩
  have uniq : ∀ x : cells B rep 1, x = e := by
    intro x
    obtain ⟨g, hg, hx⟩ := x.property
    rw [D.unit_rep] at hx
    exact Subtype.ext (hx.trans hg.symm)
  let : Unique (cells B rep 1) := ⟨⟨e⟩, uniq⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end MacdonaldIndex

theorem OMA.solution : type_of% @OMA.S_mo_375789_c2.main := by
  intro G W I _ _ M cs B rep D
  refine ⟨MacdonaldIndex.step D, ?_⟩
  intro L
  induction L with
  | nil =>
    intro _
    simpa using MacdonaldIndex.base D
  | cons i L ih =>
    intro h
    have ht : cs.IsReduced L := h.drop 1
    have hl := h.eq
    rw [cs.wordProd_cons, List.length_cons, ← ht.eq] at hl
    have inc : cs.length (cs.wordProd L) < cs.length (cs.simple i * cs.wordProd L) := by
      rw [hl]
      exact Nat.lt_succ_self _
    rw [cs.wordProd_cons, MacdonaldIndex.step D i _ inc, ih ht, List.map_cons, List.prod_cons]

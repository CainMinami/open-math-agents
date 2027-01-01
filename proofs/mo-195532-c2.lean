import OMAStatements.S_mo_195532_c2

/-!
取 C₂ 的非单位元 g。把五边形用于 (g,g,g)，再用两条单位相容式，
得到平方同构 q 必须满足 q(Tx) = T(q(x))。此条件可沿自然同构搬回。

群论例子参见 https://mathoverflow.net/questions/145865 及
https://web.math.ku.dk/~jg/students/johansen.bs.2012.pdf 第 4.6 节。
这里直接在单对象群胚上验证自然性与三次作用的相容性冲突。
-/

open CategoryTheory OMA.S_mo_195532_c2

namespace DihedralObstruction

private theorem square {R : Type} [CommMonoid R] {M : Type} [Groupoid.{0} M]
    {F : R → M ⥤ M} (L : CoherentLift F) (g : R) (hg : g * g = 1) :
    ∃ q : (L.act g ⋙ L.act g) ≅ 𝟭 M, ∀ x : M,
      q.hom.app ((L.act g).obj x) = (L.act g).map (q.hom.app x) := by
  refine ⟨L.mult g g 1 hg ≪≫ L.unit, ?_⟩
  intro x
  have e := L.pentagon g g g 1 1 g hg hg (one_mul g) (mul_one g) x
  rw [L.left_unit, L.right_unit] at e
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp] using e

private theorem transportSquare {M : Type} [Groupoid.{0} M] {T S : M ⥤ M}
    (e : T ≅ S) (q : (S ⋙ S) ≅ 𝟭 M)
    (hq : ∀ x : M, q.hom.app (S.obj x) = S.map (q.hom.app x)) :
    ∃ p : (T ⋙ T) ≅ 𝟭 M, ∀ x : M,
      p.hom.app (T.obj x) = T.map (p.hom.app x) := by
  let p := Functor.isoWhiskerLeft T e ≪≫ Functor.isoWhiskerRight e S ≪≫ q
  refine ⟨p, ?_⟩
  intro x
  apply (cancel_mono (e.hom.app x)).mp
  refine Eq.trans ?_ (e.hom.naturality (p.hom.app x)).symm
  have hn := q.hom.naturality (e.hom.app x)
  change S.map (S.map (e.hom.app x)) ≫ q.hom.app (S.obj x) =
    q.hom.app (T.obj x) ≫ e.hom.app x at hn
  change (e.hom.app (T.obj (T.obj x)) ≫ S.map (e.hom.app (T.obj x)) ≫
    q.hom.app (T.obj x)) ≫ e.hom.app x =
    e.hom.app (T.obj (T.obj x)) ≫ S.map (e.hom.app (T.obj x) ≫
      S.map (e.hom.app x) ≫ q.hom.app x)
  rw [Category.assoc, Category.assoc, ← hn, hq, S.map_comp, S.map_comp]

open DihedralGroup

private abbrev D := DihedralGroup 8

/-- 以 r 为旋转生成元、s 为反射，令 r ↦ r⁵，s ↦ sr。 -/
private def twist : D →* D where
  toFun
    | r i => r (5 * i)
    | sr i => sr (5 * i + 1)
  map_one' := by decide
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, r.injEq, sr.injEq] <;> ring

private abbrev B := SingleObj D
private abbrev T : B ⥤ B := twist.toFunctor

private theorem twice (a : D) :
    r 3 * twist (twist a) = a * r 3 := by
  rcases a with i | i <;> revert i <;> decide

private def squareIso : (T ⋙ T) ≅ 𝟭 B :=
  NatIso.ofComponents (fun _ => ⟨r 3, r 5, by rfl, by rfl⟩) (fun a => twice a)

/-- 在反射 s 处的自然性已经排除了所有被 twist 固定的分量。 -/
private theorem obstruction (d : D)
    (hn : d * twist (twist (sr 0)) = sr 0 * d) (hf : d = twist d) : False := by
  rcases d with i | i <;> revert i <;> decide

private abbrev C := Multiplicative (ZMod 2)
private def g : C := Multiplicative.ofAdd 1
private def action (a : C) : B ⥤ B := if a = 1 then 𝟭 B else T

private theorem associative (a b : C) :
    Nonempty ((action b ⋙ action a) ≅ action (a * b)) := by
  have casesC : ∀ x : C, x = 1 ∨ x = g := by decide
  rcases casesC a with rfl | rfl <;> rcases casesC b with rfl | rfl
  · exact ⟨Iso.refl (𝟭 B)⟩
  · exact ⟨Iso.refl T⟩
  · exact ⟨Iso.refl T⟩
  · exact ⟨squareIso⟩

private theorem impossible (L : CoherentLift action) : False := by
  obtain ⟨q, hq⟩ := square L g (by decide)
  obtain ⟨p, hp⟩ := transportSquare (L.comparison g) q hq
  let x := SingleObj.star D
  exact obstruction (p.hom.app x)
    (p.hom.naturality (show x ⟶ x from sr 0)) (hp x)

end DihedralObstruction

open DihedralObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195532_c2.main) := by
  intro h
  obtain ⟨L⟩ := h C B action ⟨Iso.refl (𝟭 B)⟩ associative
  exact impossible L

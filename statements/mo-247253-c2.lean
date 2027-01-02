-- corrects: mo-247253
import Mathlib

/-!
# 域扩张、满态射与叠上的 2-同构
原题 https://mathoverflow.net/questions/247253

按 2-Yoneda，来自概形 S 的映射及其 2-同构用纤维 M(S) 中的对象与同构表示。
区分两个消去性质。预合成对 2-态射忠实，但在映射的同构类上未必单射。
下降方块采用 HeinrichD 回答中的条件，对重叠上的所有测试概形表述。
此处只用到 fpqc 预叠条件，即态射满足层公理，无需假设任意对象的下降有效。

反例采用分类叠 Bμ₂ 的仿射扭子定义。最后一问使用同构空间的局部有限型
概形覆盖这一几何条件，只需底域代数闭，且结论是存在同构。
-/

namespace OMA.S_mo_247253_c2

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

abbrev Family := Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}

abbrev restrict (M : Family) {T S : Scheme.{0}} (p : T ⟶ S) :=
  (M.map p.op.toLoc).toFunctor

/-- 两次拉回到重叠之后，给定同构须与两个对象各自的典范过渡同构相容。 -/
def Compatible (M : Family) {T S : Scheme.{0}} (p : T ⟶ S)
    (X Y : M.obj (.mk (op S))) (e : (restrict M p).obj X ≅ (restrict M p).obj Y) : Prop :=
  let D := M.toDescentData (fun _ : Unit => p)
  ∀ (W : Scheme.{0}) (q : W ⟶ S) (a b : W ⟶ T) (ha : a ≫ p = q) (hb : b ≫ p = q),
    (restrict M a).map e.hom ≫ (D.obj Y).hom q (i₁ := ()) (i₂ := ()) a b ha hb =
      (D.obj X).hom q (i₁ := ()) (i₂ := ()) a b ha hb ≫ (restrict M b).map e.hom

/-- 同构层有局部有限型概形 U 参数化，且每个测试点在提升后来自 U。
在群胚纤维中，Hom 层就是 Isom 层。允许 U 到该层的映射不单射。 -/
def HasIsoCover (M : Family) {S : Scheme.{0}} (X Y : M.obj (.mk (op S))) : Prop :=
  ∃ U : Over S, LocallyOfFiniteType U.hom ∧
    ∃ c : yoneda.obj U ⟶ M.presheafHom X Y,
      ∀ (T : Over S) (e : (M.presheafHom X Y).obj (op T)) (t : T.left),
        ∃ (V : Over S) (g : V ⟶ T) (v : V.left) (u : V ⟶ U),
          g.left v = t ∧ c.app (op V) u = (M.presheafHom X Y).map g.op e

/-- Bμ₂(Spec R) 的对象。泛点表示性给出仿射概形，忠实平坦性给出 fpqc 覆盖。
μ₂(A) 以满足 u² = 1 的元素表示，其作用在任意测试代数上自然且单传递。 -/
structure MuTorsor (R : CommRingCat.{0}) where
  points : Under R ⥤ Type
  affine : ∃ B : Under R, B.hom.hom.FaithfullyFlat ∧ ∃ z : points.obj B,
    ∀ A : Under R, Function.Bijective (fun f : B ⟶ A => points.map f z)
  act (A : Under R) (u : A.right) (hu : u ^ 2 = 1) : points.obj A → points.obj A
  one (A : Under R) (x : points.obj A) : act A 1 (one_pow _) x = x
  mul (A : Under R) (u v : A.right) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (x : points.obj A) :
    act A (u * v) (by rw [mul_pow, hu, hv, one_mul]) x = act A u hu (act A v hv x)
  natural {A B : Under R} (f : A ⟶ B) (u : A.right) (hu : u ^ 2 = 1) (x : points.obj A) :
    points.map f (act A u hu x) =
      act B (f.right.hom u) (by rw [← map_pow, hu, map_one]) (points.map f x)
  principal (A : Under R) (x y : points.obj A) :
    ∃! u : {u : A.right // u ^ 2 = 1}, act A u.val u.property x = y

/-- 沿 Spec S → Spec R 拉回后，2-同构是所有 S-代数上的等变自然同构。 -/
structure MuIsoOver {R S : CommRingCat.{0}} (i : R ⟶ S) (P Q : MuTorsor R) where
  iso : Under.map i ⋙ P.points ≅ Under.map i ⋙ Q.points
  equivariant (A : Under S) (u : A.right) (hu : u ^ 2 = 1)
      (x : P.points.obj ((Under.map i).obj A)) :
    iso.hom.app A (P.act _ u hu x) = Q.act _ u hu (iso.hom.app A x)

theorem main :
    (∀ (K L : Type) [Field K] [Field L] (i : K →+* L),
      let p := Spec.map (CommRingCat.ofHom i)
      EffectiveEpi p ∧ Epi p ∧
      (∀ (M : Family) [M.IsPrestack Scheme.fpqcTopology],
        (restrict M p).Faithful ∧
        ∀ (X Y : M.obj (.mk (op (Spec (.of K)))))
          (e : (restrict M p).obj X ≅ (restrict M p).obj Y),
          (∃! d : X ≅ Y, (restrict M p).mapIso d = e) ↔ Compatible M p X Y e) ∧
      (∀ [IsAlgClosed K] (M : Family) [M.IsStack Scheme.fppfTopology]
        (_ : ∀ (T : Scheme.{0}) (A B : M.obj (.mk (op T))) (f : A ⟶ B), IsIso f)
        (X Y : M.obj (.mk (op (Spec (.of K))))), HasIsoCover M X Y →
          Nonempty ((restrict M p).obj X ≅ (restrict M p).obj Y) → Nonempty (X ≅ Y))) ∧
    (let i := CommRingCat.ofHom (algebraMap ℝ ℂ)
     EffectiveEpi (Spec.map i) ∧
       ∃ P Q : MuTorsor (.of ℝ), Nonempty (MuIsoOver i P Q) ∧
         ¬ Nonempty (MuIsoOver (𝟙 (.of ℝ)) P Q)) := by sorry

end
end OMA.S_mo_247253_c2

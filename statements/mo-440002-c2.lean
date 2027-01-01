-- corrects: mo-440002
import Mathlib

namespace OMA.S_mo_440002_c2

open CategoryTheory Simplicial

/-!
采用拓扑群的分类空间模型 diag N Sing L。一个 n 单形由一族连续的
Δⁿ → L 给出，边标号满足神经的三角形关系。离散群的情形就是通常的群神经。
使用标准的 Eilenberg–Mac Lane 纤维化
C¹(Δⁿ; G) → Z²(Δⁿ; G)，即正规化上链的余边界。
其全空间可缩，纤维 Z¹(Δⁿ; G) 就是 BG，故沿 f 的拉回计算 f 的同伦纤维。
-/

abbrev Dim := SimplexCategoryᵒᵖ
abbrev V (n : Dim) := Fin (n.unop.len + 1)
abbrev D (n : Dim) := stdSimplex ℝ (V n)

structure Bar (L : Type) [Group L] [TopologicalSpace L] (n : Dim) where
  edge : ∀ a b : V n, a ≤ b → D n → L
  cont : ∀ a b h, Continuous (edge a b h)
  unit : ∀ a z, edge a a le_rfl z = 1
  chain : ∀ a b c h k z, edge a b h z * edge b c k z = edge a c (h.trans k) z

variable {L M : Type} [Group L] [Group M] [TopologicalSpace L] [TopologicalSpace M]
  {n m : Dim}

noncomputable def Bar.res (r : n ⟶ m) (x : Bar L n) : Bar L m :=
  let v := r.unop.toOrderHom
  { edge := fun a b h z => x.edge (v a) (v b) (v.monotone h) (stdSimplex.map v z)
    cont := fun _ _ _ => (x.cont _ _ _).comp (stdSimplex.continuous_map v)
    unit := fun _ _ => x.unit _ _
    chain := fun _ _ _ _ _ _ => x.chain _ _ _ _ _ _ }

noncomputable def B (L : Type) [Group L] [TopologicalSpace L] : SSet.{0} where
  obj n := Bar L n
  map r := ↾(Bar.res r)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    change Bar.res (𝟙 n) x = x
    unfold Bar.res
    change Bar.mk (fun a b h z => x.edge a b h (stdSimplex.map id z)) _ _ _ = x
    simp only [stdSimplex.map_id_apply]
  map_comp r s := by
    apply ConcreteCategory.hom_ext
    intro x
    change Bar.res (r ≫ s) x = Bar.res s (Bar.res r x)
    unfold Bar.res
    simp only [stdSimplex.map_comp_apply]
    rfl

def Bar.push (p : L →* M) (hp : Continuous p) (x : Bar L n) : Bar M n where
  edge a b h z := p (x.edge a b h z)
  cont _ _ _ := hp.comp (x.cont _ _ _)
  unit a z := by rw [x.unit, map_one]
  chain a b c h k z := by rw [← map_mul, x.chain]

noncomputable def Bmap (p : L →* M) (hp : Continuous p) : B L ⟶ B M where
  app _ := ↾(Bar.push p hp)
  naturality _ _ _ := rfl

structure Cochain (G : Type) [Group G] (n : Dim) where
  val : ∀ a b : V n, a ≤ b → G
  unit : ∀ a, val a a le_rfl = 1

structure Cocycle (G : Type) [Group G] (n : Dim) where
  val : ∀ a b c : V n, a ≤ b → b ≤ c → G
  left : ∀ a b h, val a a b le_rfl h = 1
  right : ∀ a b h, val a b b h le_rfl = 1
  tetra : ∀ a b c d h k l,
    val a b c h k * val a c d (h.trans k) l =
      val a b d h (k.trans l) * val b c d k l

def E (G : Type) [Group G] : SSet.{0} where
  obj n := Cochain G n
  map r := ↾fun x =>
    let v := r.unop.toOrderHom
    { val := fun a b h => x.val (v a) (v b) (v.monotone h)
      unit := fun _ => x.unit _ }
  map_id _ := rfl
  map_comp _ _ := rfl

def K2 (G : Type) [Group G] : SSet.{0} where
  obj n := Cocycle G n
  map r := ↾fun x =>
    let v := r.unop.toOrderHom
    { val := fun a b c h k => x.val (v a) (v b) (v c) (v.monotone h) (v.monotone k)
      left := fun _ _ _ => x.left _ _ _
      right := fun _ _ _ => x.right _ _ _
      tetra := fun _ _ _ _ _ _ _ => x.tetra _ _ _ _ _ _ _ }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G : Type} [Group G]

def cob (comm : ∀ x y : G, x * y = y * x) (u : Cochain G n) : Cocycle G n where
  val a b c h k := u.val a b h * u.val b c k * (u.val a c (h.trans k))⁻¹
  left a b h := by simp [u.unit]
  right a b h := by simp [u.unit]
  tetra a b c d h k l := by
    have alg (A B C D F J : G) :
        A * B * C⁻¹ * (C * D * F⁻¹) = A * J * F⁻¹ * (B * D * J⁻¹) := by
      rw [comm (A * J * F⁻¹), mul_assoc (B * D) J⁻¹, mul_assoc A J,
        comm A (J * F⁻¹), ← mul_assoc J⁻¹, ← mul_assoc J⁻¹, inv_mul_cancel,
        one_mul, comm (B * D), comm F⁻¹ A]
      group
      rw [mul_assoc A B D, mul_assoc A (B * D), comm (B * D), ← mul_assoc, ← mul_assoc]
    exact alg _ _ _ _ _ _

def δ (comm : ∀ x y : G, x * y = y * x) : E G ⟶ K2 G where
  app _ := ↾(cob comm)
  naturality _ _ _ := rfl

noncomputable def readEdges (t : L → G) (ht : t 1 = 1) : B L ⟶ E G where
  app _ := ↾fun (x : Bar L _) =>
    { val := fun a b h => t (x.edge a b h (stdSimplex.vertex a))
      unit := fun a => by rw [x.unit, ht] }
  naturality n m r := by
    have extC (u v : Cochain G m) (h : ∀ a b e, u.val a b e = v.val a b e) : u = v := by
      cases u
      cases v
      congr 1
      exact funext fun a => funext fun b => funext (h a b)
    apply ConcreteCategory.hom_ext
    intro x
    apply extC
    intro a b h
    let v := r.unop.toOrderHom
    change t (Bar.edge x (v a) (v b) (v.monotone h) (stdSimplex.map v (stdSimplex.vertex a))) =
      t (Bar.edge x (v a) (v b) (v.monotone h) (stdSimplex.vertex (v a)))
    rw [stdSimplex.map_vertex]

open CategoryTheory.Limits

/-- 在 BK 上把 BH 与 f 的同伦纤维进行比较。比较映射在给定的 BG 上是
标准纤维识别，并有双边单纯同伦逆。K(G,2) 的系数须为交换群。 -/
def Principal [TopologicalSpace G] [DiscreteTopology G] (i : G →* L) (p : L →* M)
    (hp : Continuous p) : Prop :=
  ∃ (comm : ∀ x y : G, x * y = y * x) (f : B M ⟶ K2 G)
    (e : B L ⟶ pullback (δ comm) f),
    e ≫ pullback.snd _ _ = Bmap p hp ∧
    Bmap i continuous_of_discreteTopology ≫ (e ≫ pullback.fst _ _) =
      readEdges (id : G → G) rfl ∧
    ∃ r : pullback (δ comm) f ⟶ B L,
      Nonempty (SSet.Homotopy (e ≫ r) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (r ≫ e) (𝟙 _))

/-- 对拓扑群短正合列，核带子空间拓扑，商带商拓扑。主纤维化等价于中心扩张。
三个群都取离散拓扑即得通常的群短正合列版本。 -/
theorem main :
    ∀ (G H K : Type) [Group G] [Group H] [Group K]
      [TopologicalSpace G] [DiscreteTopology G] [Finite G]
      [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace K] [IsTopologicalGroup K]
      (i : G →* H) (p : H →* K), Function.Injective i →
      (∀ h, p h = 1 ↔ ∃ g, i g = h) → IsDiscrete (p.ker : Set H) →
      ∀ hp : Topology.IsQuotientMap p,
      Principal i p hp.continuous ↔ ∀ g h, i g * h = h * i g := by sorry

end OMA.S_mo_440002_c2

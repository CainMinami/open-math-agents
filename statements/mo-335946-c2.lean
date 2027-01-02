-- corrects: mo-335946
import Mathlib

/-!
MathOverflow 335946  https://mathoverflow.net/questions/335946

用所有仿射测试 Spec R → S 上相容的数据描述任意概形 S 上的族。对闭子概形取
饱和齐次理想，换基后重新饱和。仿射开覆盖上的这些数据可以粘合，且任何
仿射测试上的取值都由拉回决定。这里取射影空间参数化直线的约定。

题中已知 Grassmann 标准开覆盖及线性空间的 Hilbert 分类。下面把这两个
前提分别写成坐标直和的开性和覆盖性、以及线性方程给出的双向存在性。
要找的 Hilbert 开图直接由族的齐次方程定义，在每个域值点上避开坐标子空间。
-/

noncomputable section
namespace OMA.S_mo_335946_c2
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial

abbrev Coord (n : ℕ) := Fin (n + 1)
abbrev Index (n k : ℕ) := {I : Finset (Coord n) // I.card = n - k}
abbrev Poly (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Coord n) R

/-- 各仿射测试上的子模，其商有限投射且各茎秩为 n-k。 -/
structure Grass (n k : ℕ) (S : Scheme.{0}) where
  space : ∀ (R : CommRingCat.{0}), (Spec R ⟶ S) →
    Module.Grassmannian R (Coord n → R) (n - k)
  change : ∀ {R A : CommRingCat.{0}} (g : R ⟶ A) (s : Spec R ⟶ S),
    (space A (Spec.map g ≫ s)).toSubmodule =
      Submodule.span A ((fun v : Coord n → R => fun i => g (v i)) ''
        ((space R s).toSubmodule : Set (Coord n → R)))

/-- 相对于无关理想的饱和中的成员条件。 -/
def Saturates {n : ℕ} {R : Type} [CommRing R] (J : Ideal (Poly n R)) (p : Poly n R) : Prop :=
  ∀ i : Coord n, ∃ d : ℕ, X i ^ d * p ∈ J

/-- 在每个标准仿射图 Xᵢ = 1 上检验平坦性。 -/
def FlatCharts {n : ℕ} {R : Type} [CommRing R] (J : Ideal (Poly n R)) : Prop :=
  ∀ i : Coord n, Module.Flat R (Poly n R ⧸ (J ⊔ Ideal.span {X i - 1}))

/-- 纤维的齐次坐标环在充分大的次数 m 上维数等于 P(m)。 -/
def HasPolynomial {n : ℕ} (k : ℕ) {K : Type} [Field K] (J : Ideal (Poly n K)) : Prop :=
  ∃ b : ℕ, ∀ m ≥ b, Module.finrank K
    (LinearMap.range ((Ideal.Quotient.mkₐ K J).toLinearMap.domRestrict
      (homogeneousSubmodule (Coord n) K m))) = (m + k).choose k

/-- 平坦闭子概形 Z ⊆ S × ℙⁿ，带有指定的纤维 Hilbert 多项式。 -/
structure Hilbert (n k : ℕ) (S : Scheme.{0}) where
  ideal : ∀ (R : CommRingCat.{0}), (Spec R ⟶ S) → Ideal (Poly n R)
  homogeneous : ∀ R s p, p ∈ ideal R s → ∀ d, homogeneousComponent d p ∈ ideal R s
  saturated : ∀ R s p, p ∈ ideal R s ↔ Saturates (ideal R s) p
  change : ∀ {R A : CommRingCat.{0}} (g : R ⟶ A) (s : Spec R ⟶ S) (p : Poly n A),
    p ∈ ideal A (Spec.map g ≫ s) ↔ Saturates ((ideal R s).map (MvPolynomial.map g.hom)) p
  flat : ∀ R s, FlatCharts (ideal R s)
  polynomial : ∀ (K : Type) [Field K] (s : Spec (.of K) ⟶ S),
    HasPolynomial k (ideal (.of K) s)

variable {n k : ℕ} {S T : Scheme.{0}}

def Grass.pull (f : T ⟶ S) (U : Grass n k S) : Grass n k T where
  space R s := U.space R (s ≫ f)
  change g s := by rw [Category.assoc]; exact U.change g (s ≫ f)

def Hilbert.pull (f : T ⟶ S) (Z : Hilbert n k S) : Hilbert n k T where
  ideal R s := Z.ideal R (s ≫ f)
  homogeneous R s := Z.homogeneous R (s ≫ f)
  saturated R s := Z.saturated R (s ≫ f)
  change g s p := by rw [Category.assoc]; exact Z.change g (s ≫ f) p
  flat R s := Z.flat R (s ≫ f)
  polynomial K _ s := Z.polynomial K (s ≫ f)

def grassFunctor (n k : ℕ) : Scheme.{0}ᵒᵖ ⥤ Type 1 where
  obj S := Grass n k S.unop
  map f := TypeCat.ofHom (Grass.pull f.unop)
  map_id S := by
    ext U
    change Grass.pull (𝟙 _) U = U
    simp [Grass.pull]
  map_comp f g := by
    ext U
    change Grass.pull (g.unop ≫ f.unop) U = Grass.pull g.unop (Grass.pull f.unop U)
    simp [Grass.pull]

def hilbertFunctor (n k : ℕ) : Scheme.{0}ᵒᵖ ⥤ Type 1 where
  obj S := Hilbert n k S.unop
  map f := TypeCat.ofHom (Hilbert.pull f.unop)
  map_id S := by
    ext Z
    change Hilbert.pull (𝟙 _) Z = Z
    simp [Hilbert.pull]
  map_comp f g := by
    ext Z
    change Hilbert.pull (g.unop ≫ f.unop) Z = Hilbert.pull g.unop (Hilbert.pull f.unop Z)
    simp [Hilbert.pull]

def Complementary (I : Index n k) (U : Grass n k S) (R : CommRingCat.{0})
    (s : Spec R ⟶ S) : Prop :=
  IsCompl (U.space R s).toSubmodule (Pi.spanSubset R (I.val : Set (Coord n)))

def grassChart (I : Index n k) : Subfunctor (grassFunctor n k) where
  obj _ := {U | ∀ R s, Complementary I U R s}
  map f _ h R s := h R (s ≫ f.unop)

/-- 题设的标准 Grassmann 开覆盖，开子概形的表示性质在所有仿射测试上表述。 -/
def StandardCover (n k : ℕ) : Prop :=
  ∀ (S : Scheme.{0}) (U : Grass n k S), ∃ W : Index n k → S.Opens,
    (∀ x : S, ∃ I, x ∈ W I) ∧ ∀ I R (s : Spec R ⟶ S),
      Complementary I U R s ↔ ∀ t, s t ∈ W I

/-- 由在子模上为零的一次型生成的齐次理想。 -/
def linearIdeal {R : Type} [CommRing R] (V : Submodule R (Coord n → R)) :
    Ideal (Poly n R) :=
  Ideal.span ((fun l : Module.Dual R (Coord n → R) =>
    ∑ i, X i * C (l (Pi.basisFun R (Coord n) i))) '' (V.dualAnnihilator : Set _))

def Projectivizes (U : Grass n k S) (Z : Hilbert n k S) : Prop :=
  ∀ R s, Z.ideal R s = linearIdeal (U.space R s).toSubmodule

/-- 已知的 Grassmann–Hilbert 对应只用到存在性，不涉及任何开图。 -/
def PlaneClassification (n k : ℕ) : Prop :=
  ∀ S : Scheme.{0}, (∀ U : Grass n k S, ∃ Z, Projectivizes U Z) ∧
    (∀ Z : Hilbert n k S, ∃ U, Projectivizes U Z)

/-- 无非零的、支撑在 I 内的齐次坐标向量满足全部方程。 -/
def Avoids {K : Type} [Field K] (I : Index n k) (J : Ideal (Poly n K)) : Prop :=
  ∀ v : Coord n → K, (∀ j, j ∉ I.val → v j = 0) → (∀ p ∈ J, eval v p = 0) → v = 0

/-- h_P^I(S) 的内在判据为 Z ∩ ℙ(𝒪_S^I) = ∅，用所有域值点检验。 -/
def hilbertChart (I : Index n k) : Subfunctor (hilbertFunctor n k) where
  obj _ := {Z | ∀ (K : Type) [Field K] (s : Spec (.of K) ⟶ _),
    Avoids I (Hilbert.ideal Z (.of K) s)}
  map f _ h K _ s := h K (s ≫ f.unop)

/-- 表示每个开图在给定族上的拉回的点集，直接在各剩余域上计算。 -/
def locus (I : Index n k) (Z : Hilbert n k S) : Set S :=
  {x | Avoids I (Z.ideal (S.residueField x) (S.fromSpecResidueField x))}

theorem main : ∀ n k : ℕ, k ≤ n → StandardCover n k → PlaneClassification n k →
    (∀ (S : Scheme.{0}) (Z : Hilbert n k S),
      (∀ I, IsOpen (locus I Z)) ∧ (∀ x : S, ∃ I, x ∈ locus I Z) ∧
      ∀ I (T : Scheme.{0}) (f : T ⟶ S),
        Hilbert.pull f Z ∈ (hilbertChart I).obj (op T) ↔ ∀ t, f t ∈ locus I Z) ∧
    (∀ (S : Scheme.{0}) (U : Grass n k S) (Z : Hilbert n k S), Projectivizes U Z →
      ∀ I, Z ∈ (hilbertChart I).obj (op S) ↔ U ∈ (grassChart I).obj (op S)) ∧
    ∀ I : Index n k, ∃ e : (grassChart I).toFunctor ≅ (hilbertChart I).toFunctor,
      ∀ (S : Scheme.{0}) (U : (grassChart I).toFunctor.obj (op S)),
        Projectivizes U.val (e.hom.app (op S) U).val := by sorry

end OMA.S_mo_335946_c2

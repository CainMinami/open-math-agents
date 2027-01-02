-- corrects: mo-195431
import Mathlib

/-!
取域上任意使加法和乘法连续的拓扑。任意域均可取离散拓扑，实数取通常拓扑。
仿射零点集用子空间拓扑，射影零点集用去掉原点的锥的商拓扑。
使用全部连续奇异单形，从而也允许实圆上的非常值道路。
此构造给出生成元与边界公式，不主张存在有限计算算法。
-/
namespace OMA.S_mo_195431_c2
open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial
noncomputable section

variable (K : Type) [Field K]

abbrev Aff {m r : ℕ} (F : Fin r → MvPolynomial (Fin m) K) :=
  {x : Fin m → K // ∀ i, MvPolynomial.eval x (F i) = 0}

abbrev Cone {m r : ℕ} (F : Fin r → MvPolynomial (Fin (m+1)) K) :=
  {x : Fin (m+1) → K // x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (F i) = 0}

abbrev Proj {m r : ℕ} (F : Fin r → MvPolynomial (Fin (m+1)) K) :=
  Quot (fun x y : Cone K F => ∃ c : Kˣ, y.val = c.val • x.val)

abbrev Z := AddCommGrpCat.of ℤ
abbrev chains := (singularChainComplexFunctor.{0} AddCommGrpCat.{0}).obj Z

/-- 余积的泛性质表示每一阶是以奇异单形为基的自由阿贝尔群。 -/
def Geometry (X : TopCat.{0}) : Prop :=
  (∀ n : ℕ, Nonempty (IsColimit ((TopCat.toSSet.obj X).chainComplexXCofan Z n))) ∧
  (∀ (n : ℕ) (x : (TopCat.toSSet.obj X) _⦋n + 1⦌),
    (TopCat.toSSet.obj X).ιChainComplex x ≫ (chains.obj X).d (n+1) n =
      ∑ i : Fin (n+2), (-1)^i.val •
        (TopCat.toSSet.obj X).ιChainComplex ((TopCat.toSSet.obj X).δ i x)) ∧
  Nonempty ((chains.obj X).homology 0 ≅ ∐ (fun _ : ZerothHomotopy X => Z))

/-- 同一个奇异链函子作用于所有映射，逐个生成元按后复合推前。 -/
def Induces {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (φ : X → Y) : Prop :=
  ∃ h : Continuous φ,
    let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨φ, h⟩
    ∀ (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌),
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex x ≫ (chains.map f).f n =
        (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex ((TopCat.toSSet.map f).app _ x)

variable [TopologicalSpace K] [IsTopologicalRing K]

theorem main : (∀ X : TopCat.{0}, Geometry X) ∧
    (∀ {m n r l : ℕ} (F : Fin r → MvPolynomial (Fin m) K)
      (G : Fin l → MvPolynomial (Fin n) K) (φ : Aff K F → Aff K G)
      (p : Fin n → MvPolynomial (Fin m) K),
      (∀ x j, (φ x).val j = MvPolynomial.eval x.val (p j)) → Induces φ) ∧
    (∀ {m n r l : ℕ} (F : Fin r → MvPolynomial (Fin (m+1)) K)
      (G : Fin l → MvPolynomial (Fin (n+1)) K),
      (∀ i, ∃ d, (F i).IsHomogeneous d) → (∀ i, ∃ d, (G i).IsHomogeneous d) →
      ∀ (φ : Proj K F → Proj K G) (p : Fin (n+1) → MvPolynomial (Fin (m+1)) K),
      (∃ d, ∀ j, (p j).IsHomogeneous d) →
      (∀ x : Cone K F, ∃ y : Cone K G, φ (Quot.mk _ x) = Quot.mk _ y ∧
        ∀ j, y.val j = MvPolynomial.eval x.val (p j)) → Induces φ) := by sorry

end
end OMA.S_mo_195431_c2

-- corrects: mo-424671
import Mathlib

/-!
原题 https://mathoverflow.net/questions/424671

使用左作用的万有主丛模型。取 BH = EG/H，使用剩余的 M = G/H 作用，
取 BG = (EM × BH)/M = (EG × EM)/G。由此 BH → BG → BM 是伴随纤维丛。
假设通常的局部平凡性，明确列出所用的方形提升性质和拉回平凡化数据。

在交换群的对偶范畴中做奇异链构造，余积即原范畴中的积，故反向读出的是
以 R 的加法群为系数的奇异上链复形。下文用对偶范畴写上同调的右作用，
因而环路正向运输 T 对应于 T*。判据要求每个 g 在 EG 上的平移降到 BH
后在第 n 次上同调上诱导恒等映射。由于 g·(a·x) = (gag⁻¹)·(g·x)，
该下降映射正是 H 上共轭自同构的分类空间映射。还给出限制满射的充分条件。
-/

namespace OMA.S_mo_424671_c2
open CategoryTheory AlgebraicTopology
open scoped unitInterval
noncomputable section

def cohom (R : Type) [Ring R] (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0}ᵒᵖ :=
  (singularHomologyFunctor AddCommGrpCat.{0}ᵒᵖ n).obj
    (Opposite.op (AddCommGrpCat.of R))

variable {K E B : Type} [Group K] [TopologicalSpace K] [TopologicalSpace E]
  [TopologicalSpace B]

/-- 具有可缩总空间的局部平凡主丛。用连续除法和局部截面表达平凡性。 -/
structure Universal (act : K → E → E) (p : C(E, B)) : Prop where
  contractible : ContractibleSpace E
  continuous : Continuous (Function.uncurry act)
  invariant : ∀ k x, p (act k x) = p x
  division : ∃ d : C({z : E × E // p z.1 = p z.2}, K),
    (∀ z, act (d z) z.val.2 = z.val.1) ∧
    ∀ k x, d ⟨(act k x, x), invariant k x⟩ = k
  sections : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ s : C(U, E), ∀ u, p (s u) = u.val

variable {H G M EG EM BH BG BM : Type}
  [Group H] [Group G] [Group M]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup M]
  [TopologicalSpace EG] [TopologicalSpace EM] [TopologicalSpace BH]
  [TopologicalSpace BG] [TopologicalSpace BM]
  [MulAction G EG] [ContinuousSMul G EG] [MulAction M EM] [ContinuousSMul M EM]
  [MulAction M BH] [ContinuousSMul M BH]

structure Model (H G M EG EM BH BG BM : Type)
    [Group H] [Group G] [Group M]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M]
    [TopologicalSpace EG] [TopologicalSpace EM] [TopologicalSpace BH]
    [TopologicalSpace BG] [TopologicalSpace BM]
    [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup M]
    [MulAction G EG] [ContinuousSMul G EG] [MulAction M EM] [ContinuousSMul M EM]
    [MulAction M BH] [ContinuousSMul M BH] where
  inc : H →* G
  q : G →* M
  embedding : Topology.IsEmbedding inc
  quotientMap : Topology.IsQuotientMap q
  exactness : inc.range = q.ker
  h : C(EG, BH)
  u : C(EM, BM)
  e : EM
  j : C(EM × BH, BG)
  p : C(BG, BM)
  universalH : Universal (fun a x => inc a • x) h
  universalM : Universal (fun (m : M) x => m • x) u
  universalG : Universal (fun g (z : EG × EM) => (g • z.1, q g • z.2))
    (⟨fun z => j (z.2, h z.1), by fun_prop⟩ : C(EG × EM, BG))
  residual : ∀ g x, h (g • x) = q g • h x
  diagonal : ∀ (m : M) y z, j (m • y, m • z) = j (y, z)
  projection : ∀ y z, p (j (y, z)) = u y
  coord : C({w : EM × BG // p w.2 = u w.1}, BH)
  left_inv : ∀ y z, coord ⟨(y, j (y,z)), projection y z⟩ = z
  right_inv : ∀ w : {w : EM × BG // p w.2 = u w.1}, j (w.val.1, coord w) = w.val.2
  liftSquare : ∀ F : C(I × I, BM), (∀ s, F (s,0) = u e) →
    ∃ L : C(I × I, EM), (∀ s, L (s,0) = e) ∧ ∀ w, u (L w) = F w

variable (D : Model H G M EG EM BH BG BM)

def fiber : C(BH, BG) := ⟨fun z => D.j (D.e, z), by fun_prop⟩

def translate (X : Type) [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X]
    (m : M) : C(X, X) := ⟨fun z => m • z, continuous_const_smul m⟩

/-- 沿环路连续运输整个纤维，记录末端映射。 -/
def Transport (γ : Path (D.u D.e) (D.u D.e)) (T : C(BH, BH)) : Prop :=
  ∃ A : C(I × BH, BG), (∀ z, A (0,z) = fiber D z) ∧
    (∀ z, A (1,z) = fiber D (T z)) ∧ ∀ w, D.p (A w) = γ w.1

abbrev ActionType (R : Type) [Ring R] (n : ℕ) :=
  FundamentalGroup BM (D.u D.e) →* CategoryTheory.End ((cohom R n).obj (TopCat.of BH))

def Monodromy (R : Type) [Ring R] (n : ℕ) (ρ : ActionType D R n) : Prop :=
  ∀ γ T, Transport D γ T →
    ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (cohom R n).map (TopCat.ofHom T)

variable (R : Type) [Ring R] (n : ℕ)

theorem main :
    (∀ γ, ∃ T, Transport D γ T) ∧
    ∃ ρ : ActionType D R n, Monodromy D R n ρ ∧
      ((∀ a, ρ a = 1) ↔
        ∀ g : G, ∃ T : C(BH, BH), (∀ x, T (D.h x) = D.h (g • x)) ∧
          (cohom R n).map (TopCat.ofHom T) = 𝟙 _) ∧
      (Function.Surjective ((cohom R n).map (TopCat.ofHom (fiber D))).unop →
        ∀ a, ρ a = 1) := by
  sorry

end
end OMA.S_mo_424671_c2

-- corrects: mo-181931
import Mathlib

namespace OMA.S_mo_181931_c2

/-!
MathOverflow 181931. 采用 Zariski 局部标架给出有限秩局部自由层的 Čech 表示。
每个点选取一个平凡化邻域。任意两套标架可在逐点缩小的公共覆盖上比较。
短正合列局部分裂，选取适配子丛和商丛的标架后，转移矩阵恰为分块上三角形。
因此同构关系与下述扩张关系给出 K⁰ 的生成元与关系。Pic 同理用标量转移
函数和张量积表示。秩按点记录，允许不连通的概形。
-/

open AlgebraicGeometry CategoryTheory
noncomputable section

structure Charts (X : Scheme.{0}) where
  u : X → X.Opens
  mem : ∀ i, i ∈ u i

variable {X : Scheme.{0}}

abbrev Sec (X : Scheme.{0}) (U : X.Opens) := ↥Γ(X, U)

def res {U V : X.Opens} (h : V ≤ U) : Sec X U →+* Sec X V :=
  (X.presheaf.map (homOfLE h).op).hom

abbrev Mat (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R

/-- 非空交集上两个秩相等。在空集上截面环只有一个元素。 -/
def localDet {R : Type} [CommRing R] {m n : ℕ} (A : Mat m n R) : R :=
  if h : m = n then Matrix.det (h ▸ A : Mat n n R) else 0

structure Bundle (U : Charts X) (r : X → ℕ) where
  constRank : ∀ i j, j ∈ U.u i → r j = r i
  g : ∀ i j, Mat (r i) (r j) (Sec X (U.u i ⊓ U.u j))
  diag : ∀ i, g i i = 1
  cocycle : ∀ i j k (V : X.Opens) (hi : V ≤ U.u i) (hj : V ≤ U.u j) (hk : V ≤ U.u k),
    (g i j).map (res (le_inf hi hj)) * (g j k).map (res (le_inf hj hk)) =
      (g i k).map (res (le_inf hi hk))

structure Line (U : Charts X) where
  g : ∀ i j : X, Sec X (U.u i ⊓ U.u j)
  diag : ∀ i, g i i = 1
  cocycle : ∀ i j k (V : X.Opens) (hi : V ≤ U.u i) (hj : V ≤ U.u j) (hk : V ≤ U.u k),
    res (le_inf hi hj) (g i j) * res (le_inf hj hk) (g j k) =
      res (le_inf hi hk) (g i k)

abbrev VGen (X : Scheme.{0}) := Σ U : Charts X, Σ r : X → ℕ, Bundle U r
abbrev LGen (X : Scheme.{0}) := Σ U : Charts X, Line U

def vec {U : Charts X} {r : X → ℕ} (E : Bundle U r) : FreeAbelianGroup (VGen X) :=
  FreeAbelianGroup.of ⟨U, r, E⟩

def lin {U : Charts X} (L : Line U) : FreeAbelianGroup (LGen X) :=
  FreeAbelianGroup.of ⟨U, L⟩

/-- 在公共覆盖 W 上换基，或在适配的标架中写出短正合列。 -/
inductive KRel (X : Scheme.{0}) : FreeAbelianGroup (VGen X) → Prop
  | iso {U T : Charts X} {r : X → ℕ} (E : Bundle U r) (F : Bundle T r)
      (W : Charts X) (u : ∀ i, W.u i ≤ U.u i) (t : ∀ i, W.u i ≤ T.u i)
      (a : ∀ i, Mat (r i) (r i) (Sec X (W.u i))) (ha : ∀ i, IsUnit (a i))
      (comm : ∀ i j,
        (res (show W.u i ⊓ W.u j ≤ W.u i from inf_le_left)).mapMatrix (a i) *
          (E.g i j).map (res (inf_le_inf (u i) (u j))) =
        (F.g i j).map (res (inf_le_inf (t i) (t j))) *
          (res (show W.u i ⊓ W.u j ≤ W.u j from inf_le_right)).mapMatrix (a j)) :
      KRel X (vec E - vec F)
  | ext {U : Charts X} {r s : X → ℕ}
      (A : Bundle U r) (B : Bundle U s) (E : Bundle U (r + s))
      (block : ∀ i j, ∃ b : Mat (r i) (s j) (Sec X (U.u i ⊓ U.u j)),
        E.g i j = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (A.g i j) b 0 (B.g i j))) :
      KRel X (vec E - (vec A + vec B))

inductive PicRel (X : Scheme.{0}) : FreeAbelianGroup (LGen X) → Prop
  | iso {U T : Charts X} (L : Line U) (M : Line T)
      (W : Charts X) (u : ∀ i, W.u i ≤ U.u i) (t : ∀ i, W.u i ≤ T.u i)
      (a : ∀ i, Sec X (W.u i)) (ha : ∀ i, IsUnit (a i))
      (comm : ∀ i j,
        res (show W.u i ⊓ W.u j ≤ W.u i from inf_le_left) (a i) *
          res (inf_le_inf (u i) (u j)) (L.g i j) =
        res (inf_le_inf (t i) (t j)) (M.g i j) *
          res (show W.u i ⊓ W.u j ≤ W.u j from inf_le_right) (a j)) :
      PicRel X (lin L - lin M)
  | tensor {U : Charts X} (L M N : Line U) (h : ∀ i j, N.g i j = L.g i j * M.g i j) :
      PicRel X (lin N - (lin L + lin M))

def kRelations (X : Scheme.{0}) := AddSubgroup.closure {z | KRel X z}
def picRelations (X : Scheme.{0}) := AddSubgroup.closure {z | PicRel X z}
abbrev K0 (X : Scheme.{0}) := FreeAbelianGroup (VGen X) ⧸ kRelations X
abbrev Pic (X : Scheme.{0}) := FreeAbelianGroup (LGen X) ⧸ picRelations X

def kClass {U : Charts X} {r : X → ℕ} (E : Bundle U r) : K0 X :=
  QuotientAddGroup.mk' (kRelations X) (vec E)

def picClass {U : Charts X} (L : Line U) : Pic X :=
  QuotientAddGroup.mk' (picRelations X) (lin L)

/-- 同时构造秩与行列式同态，并证明同次数行列式的替换性质。
结论对所有概形成立，特别适用于特征零完备离散赋值环上的光滑射影曲线。
向量丛的次数是行列式的次数。对 Pic 上任意整数值函数证明结论，因而
涵盖通常的次数映射，无需对基域或次数映射附加条件。 -/
theorem main : ∀ X : Scheme.{0},
    ∃ rd : K0 X →+ (X → ℤ) × Pic X,
      (∀ (U : Charts X) (r : X → ℕ) (E : Bundle U r),
        ∃ L : Line U, (∀ i j, L.g i j = localDet (E.g i j)) ∧
          rd (kClass E) = (fun x => (r x : ℤ), picClass L)) ∧
      ∀ (degree : Pic X → ℤ) (v : K0 X) (L L' : Pic X),
        (rd v).2 = L → degree L' = degree L →
        ∃ v' : K0 X, (rd v').1 = (rd v).1 ∧ degree (rd v').2 = degree (rd v).2 ∧
          (rd v').2 = L' := by sorry

end
end OMA.S_mo_181931_c2

-- corrects: mo-410392
import Mathlib

/-!
# 在任意有序顶点多边形中放置分离的点

原题 https://mathoverflow.net/questions/410392/inserting-points-into-a-polygon

采用闭多边形，允许点在边界上。按顺序连边并从最后一个顶点回到第一个。
用水平向右射线的奇偶规则填充，纵坐标区间下闭上开，单独包括边界。
这也给自交输入指定了含义。只约束点的位置，无需把半径为 d/2 的圆放进多边形。

计算模型允许精确实数算术、比较和列出一元多项式的所有不同实根。
对每个 m、n，搜索方案必须在看到顶点和 d 之前固定。初始系数是输入的整系数
多项式，每步从根、0、1 以及这些值两两的中点中采样。叶子只允许输出此前坐标和输入的多项式值。
将产生的有限候选集按几何条件过滤，即得一组可供选择的解，空集表示无解。
-/

namespace OMA.S_mo_410392_c2

open Polynomial
noncomputable section

abbrev Pt (R : Type) := Bool → R

def turn (a b p : Pt ℝ) : ℝ :=
  (b false - a false) * (p true - a true) - (b true - a true) * (p false - a false)

def onEdge (a b p : Pt ℝ) : Prop :=
  turn a b p = 0 ∧ ∀ k, (p k - a k) * (p k - b k) ≤ 0

def crosses (a b p : Pt ℝ) : Prop :=
  (a true ≤ p true ∧ p true < b true ∧ 0 < turn a b p) ∨
  (b true ≤ p true ∧ p true < a true ∧ turn a b p < 0)

open Classical in
def inPolygon {m : ℕ} (v : Fin m → Pt ℝ) (p : Pt ℝ) : Prop :=
  (∃ i, onEdge (v i) (v (finRotate m i)) p) ∨
    Odd (Finset.univ.filter fun i => crosses (v i) (v (finRotate m i)) p).card

def packing {m n : ℕ} (v : Fin m → Pt ℝ) (d : ℝ) (p : Fin n → Pt ℝ) : Prop :=
  (∀ i, inPolygon v (p i)) ∧
  ∀ i j, i ≠ j → d ≤ Real.sqrt ((p i false - p j false)^2 + (p i true - p j true)^2)

variable {R : Type} [CommRing R]

def cuts (F : Finset R[X]) (a : R →+* ℝ) : Finset ℝ :=
  insert 0 (insert 1 (F.biUnion fun q => (q.map a).roots.toFinset))

def samples (F : Finset R[X]) (a : R →+* ℝ) : Finset ℝ :=
  let C := cuts F a
  C ∪ ((C ×ˢ C).image fun z => (z.1 + z.2) / 2)

def specialize (a : R →+* ℝ) (t : ℝ) : R[X] →+* ℝ :=
  (evalRingHom t).comp (mapRingHom a)

/-- 有限搜索的构造规则。零多项式不贡献切分点。 -/
inductive Search (n : ℕ) : {S : Type} → [CommRing S] →
    ((S →+* ℝ) → Finset (Fin n → Pt ℝ)) → Prop
  | output {S : Type} [CommRing S] (w : Fin n → Pt S) :
      Search n (S := S) (fun a => {fun i k => a (w i k)})
  | branch {S : Type} [CommRing S] (F : Finset S[X])
      {next : (S[X] →+* ℝ) → Finset (Fin n → Pt ℝ)} (h : Search n next) :
      Search n (S := S) (fun a => (samples F a).biUnion fun t => next (specialize a t))

abbrev Inputs (m : ℕ) := MvPolynomial (Option (Fin m × Bool)) ℤ

def readInput {m : ℕ} (v : Fin m → Pt ℝ) (d : ℝ) : Inputs m →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun z => z.elim d (fun i => v i.1 i.2))

open Classical in
def solutions {m n : ℕ} (candidates : (Inputs m →+* ℝ) → Finset (Fin n → Pt ℝ))
    (v : Fin m → Pt ℝ) (d : ℝ) : Finset (Fin n → Pt ℝ) :=
  (candidates (readInput v d)).filter (packing v d)

/-- 任取返回集中的一个布局即可。返回集为空当且仅当无法放置所要求的点。 -/
theorem main :
    ∀ m n : ℕ, ∃ candidates : (Inputs m →+* ℝ) → Finset (Fin n → Pt ℝ),
      Search n candidates ∧ ∀ (v : Fin m → Pt ℝ) (d : ℝ), 0 < d →
        (∀ p ∈ solutions candidates v d, packing v d p) ∧
        (solutions candidates v d = ∅ ↔ ¬ ∃ p : Fin n → Pt ℝ, packing v d p) := by sorry

end
end OMA.S_mo_410392_c2

-- corrects: mo-388570
import Mathlib

/-!
# 两条内部顶点不交的路径
原题 https://mathoverflow.net/questions/388570

沿用题中两个已知结果，给出显式的多项式归约。第一问调用一次
Suurballe 的有向边不交 min-sum 算法，拆点后解码。第二问从题中
已知 NP-hard 的无时延 min-max 阈值问题归约，参见 Li, McCormick
和 Simchi-Levi, Discrete Applied Mathematics 26 (1990), 105–115。
Lean 验证归约的正确性与顶点数，沿用上述算法的多项式时间界和源问题的 NP 困难性。

设内部顶点数为 n。拆点图有 2n 个内部顶点，每项查询至多读取一个原矩阵项，
解码只需扫描两条路径各一次。故得到一般无向图上的多项式时间 2 近似。
加入时延上限后，仅判定可行性就能判定原阈值问题。即使保证可行，
增加两个顶点和成本为 2k(n+1)+1 的边，也能在两个目标上制造超过 k 倍的差距。
构造只复制原权值并写入上述整数、零和一。因此除非 P = NP，严格遵守
每条路径时延上限的 min-sum 与 min-max 都没有多项式时间常数因子近似。

矩阵的行是 s 和内部顶点，列是 t 和内部顶点，故 none 行表示 s，
none 列表示 t。简单路径用内部顶点列表表示，空表表示直达边。
无向边的两个方向共用同一组数据。只需记录可能出现在简单路径上的方向。
-/

namespace OMA.S_mo_388570_c2

variable {V W A : Type}

abbrev Table (V A : Type) := Option V → Option V → A
abbrev Routes (V : Type) := List V × List V

structure Net (V W : Type) where
  link : Table V Bool
  cost : Table V W
  delay : Table V ℕ

def SymmetricTable (f : Table V A) : Prop :=
  ∀ x y : V, f (some x) (some y) = f (some y) (some x)

def Undirected (G : Net V W) : Prop :=
  SymmetricTable G.link ∧ SymmetricTable G.cost ∧ SymmetricTable G.delay

def Walks (f : Table V Bool) (a : Option V) : List V → Prop
  | [] => f a none = true
  | v :: vs => f a (some v) = true ∧ Walks f (some v) vs

def weight [Add W] (f : Table V W) (a : Option V) : List V → W
  | [] => f a none
  | v :: vs => f a (some v) + weight f (some v) vs

def arcs (a : Option V) : List V → List (Option V × Option V)
  | [] => [(a, none)]
  | v :: vs => (a, some v) :: arcs (some v) vs

def SimplePair (G : Net V W) (r : Routes V) : Prop :=
  Walks G.link none r.1 ∧ Walks G.link none r.2 ∧ r.1.Nodup ∧ r.2.Nodup

def NodePair (G : Net V W) (r : Routes V) : Prop :=
  SimplePair G r ∧ List.Disjoint r.1 r.2 ∧ (r.1 ≠ [] ∨ r.2 ≠ [])

def ArcPair (G : Net V W) (r : Routes V) : Prop :=
  SimplePair G r ∧ List.Disjoint (arcs none r.1) (arcs none r.2)

def total [Add W] (G : Net V W) (r : Routes V) : W :=
  weight G.cost none r.1 + weight G.cost none r.2

def peak [Add W] [Max W] (G : Net V W) (r : Routes V) : W :=
  max (weight G.cost none r.1) (weight G.cost none r.2)

/-- 无解时返回 none，有解时与每个可行解比较。 -/
def Solves [LE W] (valid : Routes V → Prop) (obj : Routes V → W)
    (bound : W → W) : Option (Routes V) → Prop
  | none => ¬ ∃ r, valid r
  | some r => valid r ∧ ∀ q, valid q → obj r ≤ bound (obj q)

/- 每个内部顶点分为入口和出口。原边从出口指向入口，
   入口只能沿唯一的零成本弧到达自己的出口。 -/
def splitTable (f : Table V A) (off : A) (bridge : V → V → A) :
    Table (V ⊕ V) A
  | none, none => f none none
  | none, some (.inl y) => f none (some y)
  | some (.inr x), none => f (some x) none
  | some (.inr x), some (.inl y) => f (some x) (some y)
  | some (.inl x), some (.inr y) => bridge x y
  | _, _ => off

def splitNet [DecidableEq V] [Zero W] (G : Net V W) : Net (V ⊕ V) W where
  link := splitTable G.link false (fun x y => decide (x = y))
  cost := splitTable G.cost 0 (fun _ _ => 0)
  delay := splitTable G.delay 0 (fun _ _ => 0)

def decode (l : List (V ⊕ V)) : List V :=
  l.filterMap (fun x => match x with | .inl v => some v | .inr _ => none)

def approx [DecidableEq V] [Zero W]
    (suurballe : Net (V ⊕ V) W → Option (Routes (V ⊕ V))) (G : Net V W) :
    Option (Routes V) :=
  (suurballe (splitNet G)).map (fun p => (decode p.1, decode p.2))

def Limited (G : Net V ℕ) (T : ℕ) (r : Routes V) : Prop :=
  NodePair G r ∧ weight G.delay none r.1 ≤ T ∧ weight G.delay none r.2 ≤ T

def Threshold (G : Net V ℕ) (T : ℕ) : Prop :=
  ∃ r, NodePair G r ∧ peak G r ≤ T

/-- 只需将成本复制到时延栏，就能把原阈值判定变成可行性判定。 -/
def asDelay (G : Net V ℕ) : Net V ℕ :=
  { G with delay := G.cost }

/-- 原图每条简单路径至多有 n+1 条边。 -/
def budget (V : Type) [Fintype V] : ℕ := 2 * (Fintype.card V + 1)

/- 加入两个新顶点，使每个实例都可行。所有涉及新顶点的边均昂贵且无时延。
   其余边保留邻接性，以原成本为时延，成本改为一。
   每个输出矩阵项至多读取一个原矩阵项。 -/
def old : Option (V ⊕ Bool) → Option (Option V)
  | none => some none
  | some (.inl v) => some (some v)
  | some (.inr _) => none

def extendTable (f : Table V A) (extra : A) : Table (V ⊕ Bool) A :=
  fun x y => match old x, old y with
  | some a, some b => f a b
  | _, _ => extra

def gapNet [Fintype V] (G : Net V ℕ) (k : ℕ) : Net (V ⊕ Bool) ℕ where
  link := extendTable G.link true
  cost := extendTable (fun _ _ => 1) (k * budget V + 1)
  delay := extendTable G.cost 0

inductive Objective where
  | sum
  | bottleneck

def value (o : Objective) (G : Net V ℕ) : Routes V → ℕ :=
  match o with
  | .sum => total G
  | .bottleneck => peak G

/-- 从严格满足时延的近似解判定原 min-max 阈值问题。 -/
def decideThreshold [Fintype V] (o : Objective) (k : ℕ)
    (alg : Net (V ⊕ Bool) ℕ → ℕ → Routes (V ⊕ Bool))
    (G : Net V ℕ) (T : ℕ) : Bool :=
  let H := gapNet G k
  decide (value o H (alg H T) ≤ k * budget V)

/- 第一项适用于非负实数等有序非负权值。第二项给出不依赖近似因子的
   可行性归约。第三项同时给出两个目标的
   精确判定归约与任意整数因子 k ≥ 1 的间隙归约。即使只要求算法在
   有解时工作，仍可一次调用判定原问题。 -/
theorem main :
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [AddCommMonoid W]
      [LinearOrder W] [IsOrderedAddMonoid W] [CanonicallyOrderedAdd W],
      ∀ (suurballe : Net (V ⊕ V) W → Option (Routes (V ⊕ V))),
      (∀ H, Solves (ArcPair H) (total H) id (suurballe H)) →
      ∀ G : Net V W, Undirected G →
        Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
        Solves (NodePair G) (peak G) (fun b => b + b) (approx suurballe G)) ∧
    (∀ (V : Type) [Fintype V] (G : Net V ℕ), Undirected G →
      Undirected (asDelay G) ∧
      ∀ T : ℕ, (Threshold G T ↔ ∃ r, Limited (asDelay G) T r) ∧
        ∀ (o : Objective) (bound : ℕ → ℕ) (out : Option (Routes V)),
          Solves (Limited (asDelay G) T) (value o (asDelay G)) bound out →
          (out.isSome = true ↔ Threshold G T)) ∧
    (∀ (V : Type) [Fintype V] (G : Net V ℕ), Undirected G →
      ∀ (T k : ℕ), 1 ≤ k →
        Fintype.card (V ⊕ Bool) = Fintype.card V + 2 ∧
        Undirected (gapNet G k) ∧
        (∃ r, Limited (gapNet G k) T r) ∧
        ∀ o : Objective,
          (Threshold G T ↔ ∃ r, Limited (gapNet G k) T r ∧
            value o (gapNet G k) r ≤ budget V) ∧
          (Threshold G T ↔ ∃ r, Limited (gapNet G k) T r ∧
            value o (gapNet G k) r ≤ k * budget V) ∧
          ∀ alg : Net (V ⊕ Bool) ℕ → ℕ → Routes (V ⊕ Bool),
            (∀ H D, Undirected H → (∃ r, Limited H D r) →
              Solves (Limited H D) (value o H) (fun b => k * b) (some (alg H D))) →
            (decideThreshold o k alg G T = true ↔ Threshold G T)) := by sorry

end OMA.S_mo_388570_c2
